module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketNarrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet

/-!
# Global high wave operation; demultiplexing

See Ch2, Ch7–8, Ci6 and Ck. We collect properties of the operations of `GreenOps`
and `Filters`.

* The global inverse works on high frequencies: both inverse identities,
  and comparison with retarded wave solutions.
* It has a decomposition (`green_split`), letting us separately see
  potential amplification and substantial frequency loss.
* There's also a restriction to a high elliptic band, exhibiting strong
  locality.
* The operators respect symbol classes, and weak regularity along paths
  (jointly with the background).
* A beam mask `scopeMask` is of narrow resolution both in position
  and frequency. It doesn't have to be a projection.

All statements are local to a time zone or better. See also
`WaveAPI` (`RouteLiftAPI`) for realizing formulas from packet tests of
the local retarded inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.ShowStd

open Param Ultra
open scoped ContDiff

lemma packetFee_std : Std YY packetFee := by show_std []

variable [Clock]

/-! ## Windows -/

section
variable [Scale]

/-- Smooth symbol bounds in the chamber near a given time. -/
def WindowCh (t d : Hy ℝ) (f : Hy CFld) : Prop :=
  ∀ x : Hy (V 4), InCh x → NearTime t (x 0) →
    Typed 1 d f x ∧ Ev (ContDiffAt ℝ ∞ f x)

/-- Some symbol bound (wave operators will be controlled at any standard cost). -/
def WaveWindow (t : Hy ℝ) (f : Hy CFld) : Prop :=
  ∃ d : Hy ℝ, Std YY d ∧ WindowCh t d f

variable {t t' d σ : Hy ℝ} {x : Hy (V 4)} {f : Hy CFld}

lemma Ch.windowCh (h : Ch 1 d f) : WindowCh t d f :=
  fun _ hx _ => ⟨h.2 hh _ hx, h.1.mono (fun hf => hf.contDiffAt)⟩

lemma WindowCh.waveWindow (h : WindowCh t d f) (sd : Std YY d) :
    WaveWindow t f :=
  ⟨_, sd, h⟩

lemma Ch.waveWindow (h : Ch 1 d f) (sd : Std YY d) :
    WaveWindow t f :=
  h.windowCh.waveWindow sd

lemma WindowCh.near (h : WindowCh t d f) (ht : NearTime t t') :
    WindowCh t' d f :=
  fun _ hx hu => h _ hx (ht.trans hu)

lemma WaveWindow.near (h : WaveWindow t f) (ht : NearTime t t') :
    WaveWindow t' f := by
  obtain ⟨_, sd, h⟩ := h
  exact ⟨_, sd, h.near ht⟩

lemma WindowCh.mic [ClockOK] (h : WindowCh (x 0) d f) (hx : InCh x)
    {y : Hy (V 4)} (hy : Mic σ x y) :
    Typed 1 d f y ∧ Ev (ContDiffAt ℝ ∞ f y) :=
  h _ (hx.mic hy) (NearTime.of_mic hx.ok hy.time)

lemma WaveWindow.micTyped [ClockOK] (h : WaveWindow (x 0) f) (hx : InCh x) :
    MicTyped σ 1 f x := by
  obtain ⟨_, sd, h⟩ := h
  exact ⟨_, sd, fun _ hy => (h.mic hx hy).1⟩

variable {e : Hy ℝ} {g : Hy CFld} {c : Hy ℂ}

lemma WindowCh.mono (h : WindowCh t d f) (he : Ev (e ≤ d)) :
    WindowCh t e f := by
  intro x hx hu
  have := hx.ok.fact
  exact ⟨(h x hx hu).1.mono_cost he, (h x hx hu).2⟩

lemma WindowCh.add (h : WindowCh t d f) (j : WindowCh t d g) :
    WindowCh t d (f + g) := by
  intro x hx hu
  have := hx.ok.fact
  specialize h x hx hu
  specialize j x hx hu
  exact ⟨h.1.add j.1, (h.2.and j.2).mono fun δ => δ.1.add δ.2⟩

lemma WindowCh.neg (h : WindowCh t d f) :
    WindowCh t d (-f) := by
  intro x hx hu
  have := hx.ok.fact
  specialize h x hx hu
  exact ⟨h.1.neg, h.2.mono fun δ => δ.neg⟩

protected lemma WindowCh.sub (h : WindowCh t d f) (j : WindowCh t d g) :
    WindowCh t d (f - g) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

lemma WindowCh.smul (h : WindowCh t d f) (hc : ‖c‖ ≲[sub] hh ^ e) :
    WindowCh t (e + d) (c • f) := by
  intro x hx hu
  have := hx.ok.fact
  specialize h x hx hu
  exact ⟨(Typed.const hc).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h.1,
    h.2.mono fun δ => δ.const_smul c⟩

lemma WaveWindow.add (h : WaveWindow t f) (j : WaveWindow t g) :
    WaveWindow t (f + g) := by
  obtain ⟨_, sd, h⟩ := h
  obtain ⟨_, se, j⟩ := j
  exact ⟨_, sd.map₂ se min,
    (h.mono (.of_forall (min_le_left ..))).add
      (j.mono (.of_forall (min_le_right ..)))⟩

lemma WaveWindow.neg (h : WaveWindow t f) :
    WaveWindow t (-f) := by
  obtain ⟨_, sd, h⟩ := h
  exact ⟨_, sd, h.neg⟩

protected lemma WaveWindow.sub (h : WaveWindow t f) (j : WaveWindow t g) :
    WaveWindow t (f - g) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

lemma WaveWindow.smul (h : WaveWindow t f) (se : Std YY e)
    (hc : ‖c‖ ≲[sub] hh ^ e) :
    WaveWindow t (c • f) := by
  obtain ⟨_, sd, h⟩ := h
  exact ⟨_, se.map₂ sd (· + ·), h.smul hc⟩

end

/-! ## Narrow masks -/

section
variable [Drum] [Filters]

/-- A mask at narrow resolution. See especially the microlocal plateaus
`narrow` and `narrow_compl`. -/
class MaskAPI : Prop where
  smooth : Ev (∀ p f, ContDiff ℝ ∞ (scopeMask p f))
  add_mask : Ev (∀ (p q : Beam → Prop), (∀ b, p b → ¬ q b) →
    scopeMask (fun b => p b ∨ q b) = scopeMask p + scopeMask q)
  conj : Ev (∀ p f, star (scopeMask p f) = scopeMask (fun b => p b.neg) (star f))

  /-- Exact locality in both selector and input. -/
  congr [Scale] {x : Hy (V 4)} {p q : Hy (Beam → Prop)} {f g : Hy CFld} :
    InCh x →
    (∀ b : Hy Beam, Mic (1/3) x b.x → Ev (p b ↔ q b)) →
    (∀ y : Hy (V 4), Mic (1/3) x y → Ev (f y = g y)) →
    Ev (scopeMask p f x = scopeMask q g x)

  point [Scale] {p : Hy (Beam → Prop)} {f : Hy CFld} {d : Hy ℝ} {x : Hy (V 4)} :
    InCh x → MicTyped (1/3) 1 f x → Std YY d →
    (∀ y : Hy (V 4), Mic (1/3) x y → ‖f y‖ ≲[sub] hh ^ d) →
    Typed 1 (d - packetFee) (scopeMask p f) x

  regular [Scale] {p : Hy (Beam → Prop)} {f : Hy (ℝ → CFld)} {d : Hy ℝ} {x : Hy (V 4)} :
    InCh x → Std YY d →
    (∀ t : Hy ℝ, Lim t → ∀ y : Hy (V 4), Mic (1/3) x y → Typed 1 d (f t) y) →
    (∀ y : Hy (V 4), Mic (1/3) x y → Regular (fun t => f t y)) →
    Regular (fun t => scopeMask p (f t) x)

  narrow [Scale] {p : Hy (Beam → Prop)} {f : Hy CFld} {b : Hy Beam} {d : Hy ℝ} :
    InCh b.x → MicTyped (1/3) 1 f b.x → Std YY d →
    Narrow (scopeMask p f) b d →
    Narrow f b (d + packetFee) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (p c)
  narrow_compl [Scale] {p : Hy (Beam → Prop)} {f : Hy CFld} {b : Hy Beam} {d : Hy ℝ} :
    InCh b.x → MicTyped (1/3) 1 f b.x → Std YY d →
    Narrow (f - scopeMask p f) b d →
    Narrow f b (d + packetFee) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (¬ p c)
  narrow_diff [Scale] {p q : Hy (Beam → Prop)} {f : Hy CFld} {b : Hy Beam} {d : Hy ℝ} :
    InCh b.x → MicTyped (1/3) 1 f b.x → Std YY d →
    Narrow (scopeMask p f - scopeMask q f) b d →
    Narrow f b (d + packetFee) ∧ ∃ c : Hy Beam, BeamClose b c ∧ Ev (p c ≠ q c)

variable [MaskAPI] {p : Hy (Beam → Prop)} {d : Hy ℝ}

namespace MaskAPI

lemma smooth_at {f : Hy CFld} (x : Hy (V 4)) :
    Ev (ContDiffAt ℝ ∞ (scopeMask p f) x) :=
  smooth.mono fun h => (h p f).contDiffAt

lemma typed [Scale] {f : Hy CFld} {x : Hy (V 4)}
    (hx : InCh x) (sd : Std YY d)
    (hf : ∀ y : Hy (V 4), Mic (1/3) x y → Typed 1 d f y) :
    Typed 1 (d - packetFee) (scopeMask p f) x :=
  point hx ⟨_, sd, hf⟩ sd (fun _ hy => (hf _ hy).val)

variable [ClockOK]

lemma window [Scale] {f : Hy CFld} {c : Hy ℝ}
    (sd : Std YY d) (h : WindowCh c d f) :
    WindowCh c (d - packetFee) (scopeMask p f) :=
  fun x hx hu =>
    ⟨typed hx sd (fun _ hy => ((h.near hu).mic hx hy).1), smooth_at x⟩

lemma waveWindow [Scale] {f : Hy CFld} {c : Hy ℝ} (h : WaveWindow c f) :
    WaveWindow c (scopeMask p f) := by
  obtain ⟨_, sd, h⟩ := h
  exact ⟨_, sd.map₂ packetFee_std (· - ·), window sd h⟩

lemma ch {f : Hy CFld} (sd : Std YY d) (h : Ch 1 d f) :
    Ch 1 (d - packetFee) (scopeMask p f) := by
  refine ⟨smooth.mono (fun h => h p f), ?_⟩
  intro s x hx
  let : Scale := ⟨s⟩
  exact (window sd h.windowCh x hx (.refl _)).1

lemma path [Scale] {c : Hy ℝ} {f : Hy (ℝ → CFld)}
    (sd : Std YY d) (h : ∀ t : Hy ℝ, Lim t → Ch 1 d (f t))
    (r : ChPath c f) :
    ChPath c (fun t => scopeMask p (f t)) := by
  intro x hx hz
  refine regular hx sd (fun t ht y hy => (h t ht).2 hh _ (hx.mic hy)) ?_
  exact fun y hy => r y (hx.mic hy) (hz.mic hx.ok hy.time)

end MaskAPI
end

/-! ## Green operations -/

/-- Common properties with a coarse loss ceiling. -/
structure GreenLaw (G : Hy (Fld → CFld →ₗ[ℂ] CFld)) (fee : Hy ℝ) : Prop where
  fee_std : Std YY fee
  smooth : Ev (∀ n f, ContDiff ℝ ∞ (G n f))
  conj : Ev (∀ n f, star (G n f) = G n (star f))
  window [Scale] {c d : Hy ℝ} {n : Hy Fld} {f : Hy CFld} :
    ValidN n → Std YY d → WindowCh c d f → WindowCh c (d - fee) (G n f)
  path [Scale] {c d : Hy ℝ} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → CFld)} :
    Alive c → Std YY d →
    (∀ t : Hy ℝ, Lim t → ValidN (n t) ∧ Ch 1 d (f t)) →
    ChPath c n → ChPath c f → ChPath c (fun t => G (n t) (f t))

namespace GreenLaw
variable {G : Hy (Fld → CFld →ₗ[ℂ] CFld)} {fee : Hy ℝ}
variable (h : GreenLaw G fee) {n : Hy Fld} {f : Hy CFld}
include h

lemma smooth_at (x : Hy (V 4)) : Ev (ContDiffAt ℝ ∞ (G n f) x) :=
  h.smooth.mono fun j => (j n f).contDiffAt

lemma waveWindow [Scale] {c : Hy ℝ} (vn : ValidN n)
    (hf : WaveWindow c f) : WaveWindow c (G n f) := by
  obtain ⟨_, sd, hf⟩ := hf
  exact ⟨_, sd.map₂ h.fee_std (· - ·), h.window vn sd hf⟩

lemma ch {d : Hy ℝ} (vn : ValidN n) (sd : Std YY d) (hf : Ch 1 d f) :
    Ch 1 (d - fee) (G n f) := by
  refine ⟨h.smooth.mono (fun j => j n f), ?_⟩
  intro s x hx
  let : Scale := ⟨s⟩
  exact (h.window vn sd hf.windowCh x hx (.refl _)).1

end GreenLaw

variable [Drum] [GreenOps]

class GreenPairAPI [Ch.Green] : Prop where
  /-- High narrow test: an actual contributing packet pair across
  the wave inverse, with prices for input and pairing separately.
  Useful for wire estimates. -/
  green_pair [Scale] {n : Hy Fld} {f : Hy CFld} {b' : Hy Beam} {u' d : Hy ℝ} :
    ValidN n → WaveWindow b'.time f → InCh b'.x →
    Std YY d → Freq b'.k u' → Ev (0.40 < u') → Narrow (green n f) b' d →
    ∃ (l r : Hy ℝ) (b : Hy Beam) (u : Hy ℝ) (Y X : Hy CFld) (a : Hy ℝ),
      WPair n l r b b' u u' Y X ∧ NearTime b'.time b.time ∧ Ev (u' ≤ u) ∧
      Std YY a ∧ Narrow f b a ∧
      hh ^ (d + packetFee - a) ≲[sub] ‖pair X (Ch.w n l Y)‖ ∧
      1 ≲[powb] ‖pair X (Ch.w n l Y)‖

  /-- Local comparison on inputs vanishing to the left. -/
  green_retarded [Scale] {n : Hy Fld} {f : Hy CFld}
      {x k : Hy (V 4)} {l u d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x → NearTime (x 0) l →
    (∀ y : Hy (V 4), InCh y → NearTime (x 0) (y 0) → Ev (y 0 ≤ l → f y = 0)) →
    Ev (l ≤ x 0) → Freq k u → Ev (b / 4 < u) → Std YY d →
    ¬Found 0 (green n f - Ch.w n l f) x k d

export GreenPairAPI (green_pair green_retarded)

class GreenAPI : Prop where
  green_law : GreenLaw green (3 * S)
  greenA_law : GreenLaw greenA (3 * S)
  greenR_law : GreenLaw greenR (3 * S)
  green0_law : GreenLaw green0 packetFee
  elliptic_law : GreenLaw elliptic packetFee

  green_split : Ev (∀ n, green n = greenA n + greenR n + green0 n)

  green_linWave [Scale] {n : Hy Fld} {f : Hy CFld} {x k : Hy (V 4)} {u d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x →
    Freq k u → Ev (b / 4 < u) → Std YY d →
    ¬Found 0 (green n (linWave n f) - f) x k d

  linWave_green [Scale] {n : Hy Fld} {f : Hy CFld} {x k : Hy (V 4)} {u d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x →
    Freq k u → Ev (b / 4 < u) → Std YY d →
    ¬Found 0 (linWave n (green n f) - f) x k d

  elliptic_point [Scale] {n : Hy Fld} {f : Hy CFld} {x : Hy (V 4)} {d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x → Std YY d →
    (∀ y : Hy (V 4), Mic (1/3) x y → ‖f y‖ ≲[sub] hh ^ d) →
    Typed 1 (d - packetFee) (elliptic n f) x

  elliptic_narrow [Scale] {n : Hy Fld} {f : Hy CFld} {b : Hy Beam} {d : Hy ℝ} :
    ValidN n → WaveWindow b.time f → InCh b.x → Std YY d →
    Narrow (elliptic n f) b d →
    Narrow f b (d + packetFee) ∧ ∃ u : Hy ℝ, Freq b.k u ∧ Ev (0.90 ≤ u ∧ u ≤ 1)

  /-- Away from the cone, `elliptic` is in fact an inverse, in the
  following sense useful for WKB calculations at gates. -/
  elliptic_local [Scale] {n : Hy Fld} {f W : Hy CFld}
      {x : Hy (V 4)} {h p q a d : Hy ℝ}
      {φ : Hy (V 4 → ℝ)} {A : Hy CFld} :
    ValidN n → WaveWindow (x 0) f → InCh x →
    Ev (0 < h) → h ≐[sub] hh →
    Std YY p → Std YY q → Std YY a →
    Ev (0.7 ≤ p ∧ 0 ≤ q ∧ q ≤ 0.02 ∧ p + q < 1) →
    (∀ y : Hy (V 4), Mic 0.1 x y →
      Typed 0 0 φ y ∧ Typed p a A y ∧
      Ev (W y = Micro.cis (φ y / h) • A y) ∧
      hh ^ q ≲[sub] bil (lc n y).1 (grad φ y) (grad φ y)) →
    (∀ y : Hy (V 4), Mic 0.1 x y → Ev (ContDiffAt ℝ ∞ W y)) →
    Std YY d → (∀ y : Hy (V 4), Mic 0.1 x y → ‖linWave n W y - f y‖ ≲[sub] hh ^ d) →
    ‖WJ.j2 (elliptic n f) x - WJ.j2 W x‖ ≲[sub] hh ^ (d - packetFee)

export GreenAPI
  (green_law greenA_law greenR_law green0_law elliptic_law green_split
   green_linWave linWave_green elliptic_point elliptic_narrow elliptic_local)

open Code

/-! ## Packet rules for the decomposition -/

section
variable [Scale]

/-- Low or residual output: `a` is a possible input price.
At high input frequency we can find a narrow packet on the input
side as well as an ordinary detection (not necessarily at the
*same* frequency). -/
structure ResidualStep [Badges] (extra : Prop)
    (f : Hy CFld) (t u u' a d : Hy ℝ) : Prop where
  high : Ev (Param.b / 4 ≤ u')
  range : Ev (u' ≤ u ∧ u ≤ 1)
  std : Std YY a
  pay : Ev (a ≤ d + (u - u') * S + packetFee)
  found : ∃ x k : Hy (V 4), InCh x ∧ NearTime t (x 0) ∧ Freq k u ∧ Found 0 f x k a ∧
    (Ev (u' < u) → Freq (sp k) u)
  narrow : Ev (0.40 < u) →
    ∃ b : Hy Beam, InCh b.x ∧ NearTime t b.time ∧ Freq b.k u ∧ Narrow f b a ∧
      (Ev (u' < u) → Freq (sp b.k) u) ∧
      (extra → Ev (0.46 < u) → Ev (u' < u) ∧ NearCone b ∧ Horizon b) ∧
      (Ev (0.998 < u ∧ u' ≤ 0.01) → Seen b)

/-- Potentially amplified output: only at very high frequencies,
and there are licenses on both ends. -/
structure LicensedStep [Ribbons] [Built] [Badges]
    (f : Hy CFld) (b b' : Hy Beam) (u u' v v' a d : Hy ℝ) : Prop where
  chamber : InCh b.x
  near : NearTime b'.time b.time
  high : Ev (1 - 20 / Λ ≤ u')
  range : Ev (u' ≤ u ∧ u ≤ 1)
  freq : Freq b.k u
  freq' : Freq b'.k u'
  cone : NearCone b
  cone' : NearCone b'
  catch_lic : Catch 0.31 v b
  fire_lic : Fire 0.31 v' b'
  drop : Ev (u' < u) → Horizon b
  std : Std YY a
  pay : Ev (a ≤ d + (u - u') * S + (v - v') + packetFee)
  narrow : Narrow f b a

/-- An ordinary `green0` step; diagonal or characteristically connected.
We can literally reuse the output beam in the diagonal alternative. -/
structure LightStep (f : Hy CFld) (b b' : Hy Beam) (u u' d : Hy ℝ) : Prop where
  chamber : InCh b.x
  near : NearTime b'.time b.time
  high : Ev (0.445 ≤ u')
  range : Ev (u' ≤ u ∧ u ≤ 1)
  change_bound : Ev ((u - u') * S ≤ 1)
  freq : Freq b.k u
  freq' : Freq b'.k u'
  narrow : Narrow f b (d + packetFee)
  relation : @b = @b' ∨ (NearCone b ∧ NearCone b' ∧ RayRel 0.10 b b' ∧
    (Ev (0.80 ≤ u') → RayRel 0.31 b b'))

end

class DemuxAPI [Ribbons] [Built] [Badges] : Prop where
  green_low [Scale] {n : Hy Fld} {f : Hy CFld} {x k : Hy (V 4)} {u' d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x →
    Std YY d → Freq k u' → Ev (u' ≤ 0.47) → Found 0 (green n f) x k d →
    ∃ u a : Hy ℝ, ResidualStep False f (x 0) u u' a d

  greenR_found [Scale] {n : Hy Fld} {f : Hy CFld} {x k : Hy (V 4)} {u' d : Hy ℝ} :
    ValidN n → WaveWindow (x 0) f → InCh x →
    Std YY d → Freq k u' → Found 0 (greenR n f) x k d →
    ∃ u a : Hy ℝ, ResidualStep True f (x 0) u u' a d

  greenA_narrow [Scale] {n : Hy Fld} {f : Hy CFld} {b' : Hy Beam} {d : Hy ℝ} :
    ValidN n → WaveWindow b'.time f → InCh b'.x →
    Std YY d → Narrow (greenA n f) b' d →
    ∃ (b : Hy Beam) (u u' v v' a : Hy ℝ), LicensedStep f b b' u u' v v' a d

  green0_narrow [Scale] {n : Hy Fld} {f : Hy CFld} {b' : Hy Beam} {d : Hy ℝ} :
    ValidN n → WaveWindow b'.time f → InCh b'.x →
    Std YY d → Narrow (green0 n f) b' d →
    ∃ (b : Hy Beam) (u u' : Hy ℝ), LightStep f b b' u u' d

  green0_sub_elliptic [Scale] {n : Hy Fld} {f : Hy CFld} {b' : Hy Beam} {d : Hy ℝ} :
    ValidN n → WaveWindow b'.time f → InCh b'.x →
    Std YY d → Narrow (green0 n f - elliptic n f) b' d →
    beamSym b' ≲[sub] hh ^ (-1.85 : ℝ) ∧
      ∃ (b : Hy Beam) (u u' : Hy ℝ), LightStep f b b' u u' d

export DemuxAPI (green_low greenR_found greenA_narrow green0_narrow green0_sub_elliptic)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
