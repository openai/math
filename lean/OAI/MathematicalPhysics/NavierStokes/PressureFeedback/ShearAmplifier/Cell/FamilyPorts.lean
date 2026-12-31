module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.View.AlgebraOfCellCharges
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Temporal
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.AwakeAPI


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Estimates Costs

variable [Scale]

/-! ## Spatial kernel analysis

The slight motion of focus, and the allowed oscillations in shape,
give analytic dependence in the kernel formula. For damping
at fixed Laplace integration point we can split into two regimes:
damping exponential zero on an entire disc when damping is strong;
bounded exponent variation otherwise.
-/
namespace Family

open scoped DiffRules
open Laplace

private lemma small_one {z : 𝓡} (hz : ‖z‖ < 1) : z ≤ 1 :=
  (col_lt zero_le_one (by simpa)).le

lemma bdisc_cexp : BDisc cexp 1 :=
  BDisc.of_deriv (fun _ => cexp)
    (fun _ => NearlyInternalOn.id.cexp fun _ hx => DiffRules.exp_one_ok.mono (small_one hx))
    (fun _ _ hx => hasDerivAt_cexp (DiffRules.exp_one_ok.mono (small_one hx)))
    (fun _ _ hx => DiffRules.norm_cexp_le_one (small_one hx))

variable {k t : 𝓡 → 𝓡}

lemma disc_cexp (d : Disc k) (hk : ExpOK (k 0)) (sm : ∀ z, ‖z‖ < 1 → ‖k z - k 0‖ < 1) :
    Disc (fun z => cexp (k z)) :=
  ((bdisc_cexp.disc.compose_open (d.sub (.const _)) sm).mul (.const (cexp (k 0)))).congr
    fun z hz => by
      rw [← cexp_add (DiffRules.exp_one_ok.mono (small_one (sm z hz))) hk, sub_add_cancel]

/-- Disc property and a relative change bound. -/
structure Growing (k t : 𝓡 → 𝓡) : Prop where
  kd : Disc k
  td : Disc t
  nonneg (z) : ‖z‖ < 1 → 0 ≤ k z
  dist (z) : ‖z‖ < 1 → max ‖k z - k 0‖ ‖t z - t 0‖ ≤ ‖k 0‖

namespace Growing

variable (h : Growing k t)
include h

lemma schwarz (z : 𝓡) (hz : ‖z‖ < 1) : ‖k z - k 0‖ ≤ ‖z‖ * ‖k 0‖ := by
  have d : BDisc k ‖k 0‖ := h.kd.bdisc fun y hy => by trop [h.dist y hy]
  simpa using d.norm_sub_le hz (y := 0) (by simp)

lemma disc : Disc (fun z => wilt (k z) (t z)) := by
  rcases le_or_gt ‖k 0‖ 1 with m | m
  · have ok := ExpOK.of_nonpos (neg_nonpos.mpr (h.nonneg 0 (by simp)))
    have a := disc_cexp h.kd.neg ok (fun z hz => by
      rw [neg_sub_neg, norm_sub_rev]
      trop [h.schwarz z hz, m, hz])
    exact a.smul (h.td.wave fun z hz => by trop [h.dist z hz, m])
  · refine (Disc.const 0).congr fun z hz => ?_
    have u : 1 < ‖k z‖ := by trop [h.schwarz z hz, m, hz]
    have p := (h.nonneg z hz).lt_of_ne (Ne.symm (norm_pos_iff.mp (by trop [u])))
    exact (wilt_zero p u).symm

lemma scale {x : 𝓡} (hx : x ∈ uIcc (0 : 𝓡) 1) : Growing (fun z => k z * x) (fun z => t z * x) where
  kd := h.kd.mul (.const _)
  td := h.td.mul (.const _)
  nonneg z hz := mul_nonneg (h.nonneg z hz) (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
  dist z hz := by rw [← sub_mul, ← sub_mul]; trop [h.dist z hz]

/-- Denominator cost. Variation no bigger than the center norm;
hence inversion preserves Disc. -/
lemma inv : Disc (fun z => (1 - wilt (k z) (t z))⁻¹) := by
  refine ((Disc.const _).sub h.disc).inv_of_norm_le fun z hz => ?_
  have a := h.nonneg z hz
  have b := h.nonneg 0 (by simp)
  have e := den_bound 1 b (t 0)
  rw [den, one_mul] at e
  have l : ‖(1 - wilt (k z) (t z)) - (1 - wilt (k 0) (t 0))‖ ≤ ‖k 0‖ := by
    trop [wilt_lip (t := t z) (t' := t 0) a b, h.dist z hz]
  trop [l, e, wilt_le (t := t z) a]

end Growing

variable {σ v : 𝓡} {g : 𝓡 → Row}

lemma disc_laplace (h : Growing k (fun z => σ * t z))
    (hf : ∀ z, ‖z‖ < 1 → Free σ (k z) (t z))
    (ng : ∀ z, ‖z‖ < 1 → NearlyInternal (g z))
    (dg : ∀ y, Disc (fun z => g z (y + z * v))) (y) :
    Disc (fun z => laplace σ (k z) (t z) (g z) (y + z * v)) := by
  simp only [laplace, div_eq_mul_inv]
  refine (Disc.ci ?_ ?_).mul h.inv
  · intro x hx
    simp only [add_sub_right_comm y]
    exact (h.scale hx).disc.mul (dg _)
  · intro z hz
    exact ((hf z hz).has (ng z hz) _).ni

variable {b : 𝓡 → Bed} {s : 𝓡 → State} {q : Pitch}

lemma disc_R (h : Growing (fun z => q.k (s z)) (fun z => σ * q.carrier (s z)))
    (hd : ∀ z, ‖z‖ < 1 → Duct (b z) (s z) q σ)
    (dc : ∀ y, Disc (fun z => wave (q.chirp (b z) (s z) (y + z * v))))
    (lg : ∀ z, ‖z‖ < 1 → Loop (g z))
    (dg : ∀ y, Disc (fun z => g z (y + z * v))) (y) :
    Disc (fun z => R (b z) (s z) q σ (g z) (y + z * v)) := by
  refine (dc y).mul (disc_laplace h (fun z hz => (hd z hz).free)
    (fun z hz => ((hd z hz).loop_send (lg z hz)).ni) (fun y => ?_) y)
  simp only [send, wave_neg]
  exact ((dc y).inv_of_norm_le (by simp)).mul (dg y)

lemma disc_vertical [p : Params] [Separated p] (ng : ∀ z, ‖z‖ < 1 → NearlyInternal (g z))
    (dg : ∀ y, Disc (fun z => g z (y + z * v))) (y) :
    Disc (fun z => vertical (g z) (y + z * v)) :=
  (Disc.const _).smul (disc_laplace ⟨.const _, .const _, by simp, by simp⟩
    (fun _ _ => vertical_free) ng dg y)

/-! ### Winding prefix

Here we have a different source of denominator control: near
a fixed nonresonance. Phase perturbations are tiny.
-/

variable {a b' : 𝓡} {H : Hue a b'} {r : ℝ}

lemma glow_small {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [FiniteDimensional 𝓡 E]
    [IsUltrametricDist E] {g : 𝓡 → E} {A : ℝ} (dg : BDisc g A)
    {z : 𝓡 × 𝓡 → 𝓡} (h : Glow H z) (hr : r < 1)
    (hb : ∀ p ∈ hueBox a b', ‖z p‖ ≤ r) :
    Glow H (fun p => g (z p)) := by
  intro L
  simpa only [one_mul] using! ((Glow.const 1).compose_mask h (dg.map L.toContinuousLinearMap)
    hr (fun p hp _ => hb p hp)).scalar

lemma glow_inv {f : 𝓡 × 𝓡 → 𝓒} (h : Glow H f) {x : 𝓒}
    (h0 : 0 ≤ r) (hr : r < ‖x‖)
    (hb : ∀ p ∈ hueBox a b', ‖f p - x‖ ≤ r) : Glow H (fun p => (f p)⁻¹) := by
  have hx := h0.trans_lt hr
  have xn := norm_pos_iff.mp hx
  let w p := (x - f p) * x⁻¹
  have g : Glow H w := ((Glow.const x).sub h).mul (.const _)
  have hr' := (div_lt_one hx).mpr hr
  have bw p (hp : p ∈ hueBox a b') : ‖w p‖ ≤ r / ‖x‖ := by
    rw [show w p = (x - f p) / x from (div_eq_mul_inv ..).symm, norm_div, norm_sub_rev]
    exact div_le_div_of_nonneg_right (hb p hp) hx.le
  have series : Glow H (fun p => ∑' n : ℕ, w p ^ n) :=
    .closed (fun N => Glow.sum (s := Finset.range N) (fun i _ => g.pow i))
      (tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one (div_nonneg h0 hx.le) hr')
        (fun n p hp => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (bw p hp) n)))
  refine (series.mul (.const x⁻¹)).congr fun p hp => ?_
  dsimp only
  rw [tsum_geometric_of_norm_lt_one ((bw p hp).trans_lt hr'), ← mul_inv]
  rw [sub_mul, one_mul, show w p * x = x - f p from inv_mul_cancel_right₀ xn _, sub_sub_cancel]

/-- Tiny damping and near a fixed nonresonance. -/
structure Sunken (H : Hue a b') (k t : 𝓡 × 𝓡 → 𝓡) (T : 𝓡) (r : ℝ) : Prop where
  kg : Glow H k
  tg : Glow H t
  rate : r ∈ Ico 0 1
  gap : r < ‖1 - wave T‖
  nonneg (p) : p ∈ hueBox a b' → 0 ≤ k p
  dist (p) : p ∈ hueBox a b' → max ‖k p‖ ‖t p - T‖ ≤ r

namespace Sunken

variable {k t : 𝓡 × 𝓡 → 𝓡} {T} (h : Sunken H k t T r)
include h

lemma seed {x : 𝓡} (hx : x ∈ uIcc (0 : 𝓡) 1) :
    Glow H (fun p => wilt (k p * x) (t p * x)) := by
  rw [uIcc_of_le zero_le_one] at hx
  have n := norm_mono hx.1 hx.2
  have g := glow_small bdisc_wave ((h.tg.sub (.const T)).mul (.const x)) h.rate.2
    (fun p hp => by trop [h.dist p hp, n])
  have f := glow_small bdisc_cexp (h.kg.mul (.const x)).neg h.rate.2
    (fun p hp => by trop [h.dist p hp, n])
  refine f.smul ((g.mul (.const (wave (T * x)))).congr fun p _ => ?_)
  dsimp only
  rw [← wave_add, sub_mul, sub_add_cancel]

lemma inv : Glow H (fun p => (1 - wilt (k p) (t p))⁻¹) := by
  have g := h.seed right_mem_uIcc
  simp only [mul_one] at g
  refine glow_inv ((Glow.const _).sub g) h.rate.1 h.gap fun p hp => ?_
  rw [← show wilt 0 T = wave T by simp [wilt]]
  trop [wilt_lip (t := t p) (t' := T) (h.nonneg p hp) (le_refl 0), h.dist p hp]

end Sunken

/-- Glow through the prefix, uniformly bounded and with the NI
condition for integrating in angle. Arguments of `g`: line parameter,
then time and angle. -/
structure Gleams (H : Hue a b') (g : 𝓡 → Cloth 𝓒) (v : 𝓡) : Prop where
  ni (z) : ‖z‖ < 1 → NearlyInternalOn (Function.uncurry (g z)) (Icc a b' ×ˢ univ)
  bound : ∃ M, ∀ z, ‖z‖ < 1 → Within (Icc a b') (g z) M
  glow (y) : Glow H (fun p => g p.2 p.1 (y + p.2 * v))

variable {g : 𝓡 → Cloth 𝓒}

lemma glow_laplace {k t : 𝓡 × 𝓡 → 𝓡} {T}
    (h : Sunken H k (fun p => σ * t p) T r)
    (hg : Gleams H g v) (y) :
    Glow H (fun p => laplace σ (k p) (t p) (g p.2 p.1) (y + p.2 * v)) := by
  have hx x (hx : x ∈ uIcc (0 : 𝓡) 1) : 0 ≤ x := by
    rw [uIcc_of_le zero_le_one] at hx; exact hx.1
  obtain ⟨M, b⟩ := hg.bound
  simp only [laplace, div_eq_mul_inv]
  refine (Glow.paramCI (A := M) ?_ ?_ ?_).mul h.inv
  · intro x xm
    simp only [add_sub_right_comm y]
    exact (h.seed xm).mul (hg.glow _)
  · intro z hz
    refine (ni_wilt ((h.kg.ni hz).liftRight.mul NearlyInternalOn.id.fst)
      ((h.tg.ni hz).liftRight.mul NearlyInternalOn.id.fst)
      (fun _ hp => mul_nonneg (h.nonneg _ ⟨hp.2, hz⟩) (hx _ hp.1))).mul ?_
    exact (hg.ni _ hz).comp (NearlyInternalOn.id.snd.prod
      ((NearlyInternalOn.const (y + z * v)).sub
        ((NearlyInternalOn.const σ).mul NearlyInternalOn.id.fst)))
      fun _ hp => ⟨hp.2, trivial⟩
  · intro x xm p hp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (wilt_le (mul_nonneg (h.nonneg p hp)
      (hx _ xm)))).trans (b _ hp.2 _ hp.1 _)

def phase (c : 𝓡 → Channel) (q : Pitch) (p : 𝓡 × 𝓡) :=
  q.chirp (c p.2).toBed ((c p.2).s p.1)

lemma glow_R {c : 𝓡 → Channel} {T}
    (h : Sunken H (fun p => q.k ((c p.2).s p.1)) (fun p => σ * q.carrier ((c p.2).s p.1)) T r)
    (hc : ∀ z, ‖z‖ < 1 → (c z).OK (Icc a b'))
    (gc : ∀ y, Glow H (fun p => phase c q p (y + p.2 * v)))
    (bc : ∀ p ∈ hueBox a b', ∀ y, ‖phase c q p y‖ ≤ r)
    (hg : Gleams H g v) (y) :
    Glow H (fun p => R (c p.2).toBed ((c p.2).s p.1) q σ (g p.2 p.1) (y + p.2 * v)) := by
  let f z t y := wave (-phase c q (t, z) y) * g z t y
  refine (glow_small bdisc_wave (gc y) h.rate.2 (fun p hp => bc p hp _)).mul
    (glow_laplace (g := f) h ⟨?_, ?_, ?_⟩ y)
  · intro z hz
    have d := hc z hz
    have u := ((NearlyInternalOn.const q.ν).mul d.ni.snd.liftLeft).mul d.loopP.ni.liftRight
    exact u.neg.wave.mul (hg.ni _ hz)
  · simpa only [Within, f, norm_mul, norm_wave, one_mul] using hg.bound
  · intro y
    exact (glow_small bdisc_wave (gc y).neg h.rate.2
      (fun p hp => (norm_neg _).trans_le (bc p hp _))).mul (hg.glow y)

end Family

/-! ## Prescribed inputs -/
namespace View

open Family Amplification

variable [cfg : Params]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

namespace Guided

variable {w : View X} {f : X → Focus} {s : X → Path} (h : w.Guided f s)
include h

lemma beats {x} (hx : x ∈ w.dom) {t} (ht : t ∈ w.I) {d} (hd : d ∈ w.arc t) :
    Beats w.toSpan (f x) (s x) t d :=
  ⟨h.run x hx, h.arcing x hx t ht d hd, ht, (h.valid.arc t ht d hd).1, (h.valid.arc t ht d hd).2⟩

lemma toll {g : X → Cloth 𝓒} {M} (hg : w.Rate g M)
    {x} (hx : x ∈ w.dom) {t} (ht : t ∈ w.I) {d} (hd : d ∈ w.arc t) :
    Toll (fun z => g x (t + z * d)) M :=
  ⟨(h.beats hx ht hd).wraps (hg.wrap hx), hg.fare _ hx _ ht _ hd⟩

lemma joint_state : Joint w.dom w.I (fun x t _ => s x t) :=
  h.family.path.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst)
    (fun _ ha => ⟨ha.1, ha.2.1⟩)

variable [Separated cfg]

lemma packed : w.Rate (fun x t _ => Sharp.Packed (s x t)) (cap 811.8) where
  nonneg := by trop []
  joint := h.joint_state.prod ((h.joint_state.fst.fst.fst.inv
    (fun _ ha => ((h.run _ ha.1).pos _ ha.2.1).1.ne')).prod
      (h.joint_state.fst.snd.inv (fun _ ha => ((h.run _ ha.1).pos _ ha.2.1).2.ne')))
  loops _ _ _ _ _ := rfl
  bound x hx t ht _ := ((h.run x hx).bounds t ht).trans (by trop [])
  lines l hl := (h.glides l hl).sees
  fare _ hx _ ht _ hd _ := (h.beats hx ht hd).packed

lemma clip_rate (i) : w.Rate (fun x t _ => clip (f x).time i t) 1 where
  nonneg := zero_le_one
  joint := by
    have τ : Joint w.dom w.I (fun x _ _ => (f x).time) :=
      h.family.focus.liftLeft.fst.fst
    apply regular_cstep.ni.after
    refine (NearlyInternalOn.const _).mul ?_
    cases i
    · exact τ.sub NearlyInternalOn.id.snd.fst
    · exact NearlyInternalOn.id.snd.fst.sub τ
  loops _ _ _ _ _ := rfl
  bound _ _ _ _ _ := clip_small
  lines l hl := by
    have a := h.valid.lines l hl
    refine ⟨fun t _ _ _ _ => (Disc.const (clip (f (l.point 0)).time i t)).congr
      (fun z hz => by dsimp only; rw [(h.glides l hl).time z hz]), ?_⟩
    intro i₀ j H hue y v _
    refine (Glow.const (if i then (0 : 𝓡) else 1)).congr fun z hz => ?_
    exact clip_left i ((((a.prefix_ok hue).2.2 hz.1).2.trans
      (h.run _ (a.stays _ hz.2)).span.pre))
  fare _ hx _ ht _ hd _ := clip_fare _ _ _ (h.beats hx ht hd).small

end Guided

/-- All hypotheses for one particular scan. -/
structure Look (w : View X) (l : Scan X) (f : X → Focus) (s : X → Path) : Prop
    extends w.Guided f s, w.ValidScan l, w.Glides l f s where
  mem : l ∈ w.line

variable {w : View X} {l : Scan X} {f : X → Focus} {s : X → Path}

lemma Guided.peek (h : w.Guided f s) (hl : l ∈ w.line) : w.Look l f s :=
  ⟨h, h.valid.lines l hl, h.glides l hl, hl⟩

namespace Look

variable (h : w.Look l f s)
include h

lemma runs (z) (hz : ‖z‖ < 1) : Run w.toSpan (full (f (l.point z))) (s (l.point z)) :=
  h.run _ (h.stays z hz)

lemma timing : w.toSpan.OK (f (l.point 0)) := (h.run _ h.center).span

lemma soft : Soft (fun z => full (f (l.point z))) :=
  have e : ‖(1 : 𝓡) - 1‖ ≤ (cap 751)⁻¹ := by rw [sub_self]; trop []
  ⟨fun z hz => (h.runs z hz).pulse, fun z hz => ⟨h.temper z hz, e, e⟩,
    h.focus.prodMk (Disc.const _)⟩

variable {t : 𝓡}

lemma see {g : X → Cloth 𝓡} {M} (d : w.Rate g M) : l.Sees g := d.lines _ h.mem

lemma clear {g : X → 𝓡 → 𝓡} {M} (d : w.Rate (fun x t _ => g x t) M)
    (ht : t ∈ l.clear) : Disc (fun z => g (l.point z) t) :=
  (h.see d).disc _ ht 0 0 h.zero

lemma hue {g : X → 𝓡 → 𝓡} {M} (d : w.Rate (fun x t _ => g x t) M)
    {a b H} (k : l.hue a b H) : Glow H (fun p => g (l.point p.2) p.1) :=
  (h.see d).glow k 0 0 h.zero

end Look

variable [Separated cfg]

lemma Guided.bed (h : w.Guided f s) :
    w.Rate (fun x _ y => let b := (full (f x)).bed; (b.P y, b.W y, b.edge y)) (cap 742) := by
  have sn : Sent (fun z : X × 𝓡 => full (f z.1)) (w.dom ×ˢ univ) :=
    ⟨h.family.focus.liftLeft.prod (.const _), fun _ hz => (h.run _ hz.1).pulse⟩
  have y : NearlyInternalOn Prod.snd (w.dom ×ˢ (univ : Set 𝓡)) := NearlyInternalOn.id.snd
  refine .static h.valid (by trop []) ((sn.P y).prod ((sn.W y).prod (sn.edge y)))
    ?_ (fun x hx => ((h.run x hx).fitted battery).bed_price) ?_
  · intro x _ z
    have b := (full (f x)).bed_ok
    dsimp only
    rw [b.loopP.periodic, b.loopW.periodic, b.loopEdge.periodic]
  · intro l hl y v hv
    have i := h.peek hl
    have d := i.dirs v hv
    exact (i.soft.P y d).prodMk ((i.soft.W y d).prodMk (i.soft.edge y d))

/-- Price list for the prescribed inputs. -/
structure Basics (w : View X) (f : X → Focus) (s : X → Path) : Prop where
  Q : w.Rate (fun x t _ => (s x t).Q) (cap 811.8)
  eta : w.Rate (fun x t _ => (s x t).η) (cap 811.8)
  axis : w.Rate (fun x t _ => (s x t).D) (cap 811.8)
  T : w.Rate (fun x t _ => (s x t).T) (cap 811.8)
  inv : w.Rate (fun x t _ => (s x t).D⁻¹) (cap 811.8)
  P : w.Rate (fun x _ => (full (f x)).bed.P) (cap 742)
  W : w.Rate (fun x _ => (full (f x)).bed.W) (cap 742)
  edge : w.Rate (fun x _ => (full (f x)).bed.edge) (cap 742)

lemma Guided.basic (h : w.Guided f s) : w.Basics f s :=
  let p := h.packed
  let u := p.fst
  let v := u.fst
  let b := h.bed
  ⟨v.fst.fst, v.fst.snd, v.snd, u.snd, p.snd.snd, b.fst, b.snd.fst, b.snd.snd⟩

lemma Guided.r (h : w.Guided f s) : w.Rate (fun x t _ => (s x t).r) (cap 811.9) := by
  change w.Rate (fun x t _ => (s x t).Q / (s x t).D) _
  simp only [div_eq_mul_inv]
  exact (h.basic.Q.mul h.basic.inv).mono (by trop [])

/-! ## Preserving the charges -/

namespace Look

variable (h : w.Look l f s)
include h

variable {n : ℕ}
variable {σ : 𝓡}

variable {t v : 𝓡}

lemma growing (ht : t ∈ l.clear) (hn : 1 ≤ n) (hs : sign σ) :
    Growing (fun z => (harmonic n).k (s (l.point z) t))
      (fun z => σ * (harmonic n).carrier (s (l.point z) t)) where
  kd := (Disc.const _).mul (h.clear h.r ht)
  td := (Disc.const _).mul (((Disc.const _).mul (h.clear h.basic.eta ht)).sub (.const _))
  nonneg _ hz := (((h.runs _ hz).whole hn).at_time (h.sub ht)).k_pos.le
  dist z hz := by
    have c := (h.close t ht z hz).1
    simp only [Pitch.carrier, Pitch.k, ← mul_sub, sub_sub_sub_cancel_right]
    trop [c.r, c.eta, sign_norm hs]

open scoped DiffRules in
lemma chirp (ht : t ∈ l.clear) (hn : 1 ≤ n) (hv : v ∈ l.dirs) (y) :
    Disc (fun z => wave ((harmonic n).chirp (full (f (l.point z))).bed (s (l.point z) t)
      (y + z * v))) := by
  have d := h.dirs v hv
  unfold Pitch.chirp
  refine Disc.wave (((Disc.const _).mul (h.clear h.basic.T ht)).mul (h.soft.P y d)) fun z hz => ?_
  have a := h.soft.ok 0 (by simp)
  have b := h.soft.ok z hz
  simp only [zero_mul, add_zero]
  have yv : ‖y + z * v - y‖ ≤ (cap 750)⁻¹ := by rw [add_sub_cancel_left]; trop [d, hz]
  trop [pitch_norm hn, (h.soft.drift z hz).P a b yv, a.norm_P y, a.cost,
    (h.close t ht z hz).2.1, h.clock _ (h.stays _ hz) t (h.sub ht)]

variable {r : 𝓡 → Row}

lemma pipe_disc (ht : t ∈ l.clear) (hn : 1 ≤ n) (hs : sign σ)
    (hr : ∀ z, ‖z‖ < 1 → Loop (r z)) (dr : Sifts l.dirs r) :
    Sifts l.dirs (fun z =>
      R (full (f (l.point z))).bed (s (l.point z) t) (harmonic n) σ (r z)) :=
  fun y _ hv => disc_R (h.growing ht hn hs)
    (fun z hz => Laplace.duct (full _).bed_ok ((h.runs z hz).pos _ (h.sub ht))
      (pitch_pos hn) hs) (h.chirp ht hn hv) hr (fun _ => dr _ _ hv) y

lemma action (ht : t ∈ l.clear) (hn : 1 ≤ n)
    (hr : ∀ z, ‖z‖ < 1 → Loop (r z)) (dr : Sifts l.dirs r) :
    Sifts l.dirs (fun z =>
      H (full (f (l.point z))).bed (s (l.point z) t) (harmonic n) (r z)) := by
  intro y v hv
  let g z := (full (f (l.point z))).bed.charge (r z)
  have lg z hz : Loop (g z) := loop_charge (full _).bed_ok (hr z hz)
  have dg : Sifts l.dirs g := fun _ _ hw => (h.soft.edge _ (h.dirs _ hw)).smul (dr _ _ hw)
  have c {σ} hs := h.pipe_disc ht hn (σ := σ) hs lg dg y v hv
  simp only [H, div_eq_mul_inv]
  exact (h.clear h.basic.axis ht).smul
    (((c sign_pos).add (c sign_neg)).mul (.const _))

/-! ## On the winding prefix -/

omit h in
/-- The undamped, deep denominator has the same gap as
in the vertical problem, also at standard harmonics. -/
lemma gap (hn : 1 ≤ n) (hs : sign σ) :
    ‖1 - wave (σ * ((harmonic n).ν * α₂⁻¹))‖ = ‖sp (-5)‖ := by
  have k : σ ∈ cInt := by rcases hs with rfl | rfl <;> simp
  have m : ‖σ * n‖ = 1 := by
    simp [sign_norm hs, norm_natCast_col (Nat.ne_zero_of_lt hn)]
  rw [show σ * ((harmonic n).ν * α₂⁻¹) = σ * n * (mu / α₂) by simp [harmonic]; ring]
  rw [vertical_gap (cInt.mul_mem k (natCast_mem cInt n)) (by trop [m]), m, one_mul]

variable {a b : 𝓡} {H : Hue a b} (hue : l.hue a b H)
include hue

omit [Separated cfg] in
lemma prefix_sub : Icc a b ⊆ w.I := fun _ ht => ((h.prefix_ok hue).2.2 ht).1

lemma sunken (hn : 1 ≤ n) (hs : sign σ) :
    Sunken H (fun p => (harmonic n).k (s (l.point p.2) p.1))
      (fun p => σ * (harmonic n).carrier (s (l.point p.2) p.1))
      (σ * ((harmonic n).ν * α₂⁻¹)) (cap 750)⁻¹ where
  kg := (Glow.const _).mul (h.hue h.r hue)
  tg := (Glow.const _).mul
    (((Glow.const _).mul (h.hue h.basic.eta hue)).sub (.const _))
  rate := ⟨by trop [], by trop []⟩
  gap := by rw [gap hn hs]; trop []
  nonneg _ hp := (((h.runs _ hp.2).whole hn).at_time (h.prefix_sub hue hp.1)).k_pos.le
  dist _ hp := by
    rw [Pitch.carrier, show (harmonic n).ρ = 0 from rfl, sub_zero, ← mul_sub, ← mul_sub, Pitch.k]
    trop [h.sunk hue _ hp.1 _ hp.2, pitch_norm hn, sign_norm hs]

variable {g : 𝓡 → Cloth 𝓒}

lemma pipe_glow (hn : 1 ≤ n) (hs : sign σ) (hv : v ∈ l.dirs)
    (hg : Gleams H g v) (y) :
    Glow H (fun p => (channel (f (l.point p.2)) (s (l.point p.2))).pipe (harmonic n) σ
      (g p.2) p.1 (y + p.2 * v)) := by
  let c z := channel (f (l.point z)) (s (l.point z))
  have r z hz : (c z).OK (Icc a b) :=
    (((h.runs z hz).whole hn).mono (h.prefix_sub hue) ordConnected_Icc).toOK
  refine glow_R (c := c) (h.sunken hue hn hs) r ?_ ?_ hg y
  · intro y
    exact ((Glow.const _).mul (h.hue h.basic.T hue)).mul
      ((h.see h.basic.P).glow hue y v hv)
  · intro p hp y
    dsimp only [phase, Pitch.chirp, c, channel]
    have j := (h.runs _ hp.2).pulse
    trop [j.cost, j.norm_P y, h.sunk hue _ hp.1 _ hp.2, pitch_norm hn]

lemma drive_glow (hn : 1 ≤ n) (hv : v ∈ l.dirs)
    (hg : Gleams H g v) (y) :
    Glow H (fun p => (channel (f (l.point p.2)) (s (l.point p.2))).drive (harmonic n)
      (g p.2) p.1 (y + p.2 * v)) := by
  let u z t := (full (f (l.point z))).bed.charge (g z t)
  have gu : Gleams H u v := by
    constructor
    · intro z hz
      exact (full _).bed_ok.loopEdge.ni.liftRight.smul (hg.ni z hz)
    · obtain ⟨M, bg⟩ := hg.bound
      refine ⟨cap 741 * M, fun z hz t ht y => ?_⟩
      unfold u Bed.charge
      trop [bg z hz t ht y, (h.runs z hz).pulse.norm_edge y]
    · exact fun y => ((h.see h.basic.edge).glow hue y v hv).smul_base (hg.glow y)
  have k {σ} hs := h.pipe_glow hue hn (σ := σ) hs hv gu y
  simp only [Channel.drive, Cell.H, div_eq_mul_inv]
  exact (Glow.const _).mul ((h.hue h.basic.axis hue).smul_base
    (((k sign_pos).add (k sign_neg)).mul (.const _)))

end Look

variable {M : ℝ} (h : w.Guided f s)
include h

/-- Rate propagates along both ports. -/
lemma Guided.pipe {g} {σ n} (hn : 1 ≤ n) (hs : sign σ) (hg : w.Rate g M) :
    w.Rate (fun x t => R (full (f x)).bed (s x t) (harmonic n) σ (g x t))
      (cap 811.8 * M) where
  nonneg := by trop [hg.nonneg]
  joint := ni_R h.basic.P.angle h.joint_state (fun _ hp => (h.run _ hp.1).pos _ hp.2.1)
    (pitch_pos hn) hs hg.angle NearlyInternalOn.id.snd.snd
  loops _ hx _ ht :=
    (((((h.run _ hx).whole hn).at_time ht).port hs).loop ((hg.wrap hx).loop ht)).periodic
  bound x hx t ht y :=
    (((((h.run _ hx).whole hn).at_time ht).port hs).bound ((hg.wrap hx).loop ht)
      (hg.bound x hx t ht) y).trans (by
        change M / ‖(harmonic n).k (s x t)‖ ≤ _
        trop [hg.nonneg, (h.run x hx).k_fee hn ht])
  fare _ hx _ ht _ hd y := ((h.beats hx ht hd).pipe hn hs (h.toll hg hx ht hd)).fare y
  lines l hl := by
    have a := h.peek hl
    have d := hg.lines l hl
    refine ⟨fun t ht => a.pipe_disc ht hn hs
      (fun z hz => (hg.wrap (a.stays z hz)).loop (a.sub ht)) (d.disc _ ht), ?_⟩
    intro _ _ _ hue y v hv
    exact a.pipe_glow hue hn hs hv (g := fun z => g (l.point z))
      ⟨fun z hz => ((hg.wrap (a.stays z hz)).mono (a.prefix_sub hue)).ni,
        ⟨M, fun z hz _ ht => hg.bound _ (a.stays z hz) _ (a.prefix_sub hue ht)⟩,
        fun _ => d.glow hue _ v hv⟩ y

lemma Guided.vert {g} (hg : w.Rate g M) :
    w.Rate (fun x _ => vertical (g x w.start)) (cap 800.01 * M) := by
  have t x hx := (h.run x hx).span.start
  have e x hx := (hg.wrap hx).loop (t x hx)
  refine Rate.static h.valid (by trop [hg.nonneg]) ?_
    (fun x hx => (verticalLaw.loop (e x hx)).periodic)
    (fun x hx => verticalLaw.bound (e x hx) (hg.bound x hx _ (t x hx))) ?_
  · exact (NearlyInternalOn.const _).smul (Laplace.ni (.const _) (.const _) (fun _ _ => vertical_free)
      (hg.joint.comp (NearlyInternalOn.id.fst.fst.prod
        ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd))
        (fun _ hp => ⟨hp.1.1, t _ hp.1.1, trivial⟩))
      NearlyInternalOn.id.snd)
  · intro l hl y v hv
    have i := h.valid.lines l hl
    exact disc_vertical (fun z hz => (e _ (i.stays z hz)).ni)
      (fun _ => i.start (t _ i.center) (hg.lines l hl) _ v hv) y

end View
end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
