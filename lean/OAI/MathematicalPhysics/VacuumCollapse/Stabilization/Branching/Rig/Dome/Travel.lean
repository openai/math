module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Relay
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Moving the point of evaluation

We deal with the shift in Mm3–Mn, and also with a move between
locations (as in Mm4). Our base point is in view of a pulse at age
R, thickness d, with glint q. Consider shifts in the synthetic
argument by distance ≲P B through jets (including nil), with B
negligible relative to R. Here ≲P allows polynomial losses.

We can compare evaluations via chords for functions regular through
R-scale jets, and also through d-scale jets under size restrictions.
In particular, for raw pulses we have a common modulus of continuity
through these jets, using axial gains. The comparison to the raw
pulse in Mm3.2 is a consequence; we keep track of gains in this
comparison too, for use in Mm4.

Then we carry out Mm4 itself: comparing the external field (actual)
to its replacement used in designing the modification. The key
case computation for the cost reduces to the rate lemmas like
`Stand.pair_fine`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)

/-! ## Chords -/

variable {x : Hy X}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {A B l : Hy ℝ}

lemma joint_chord [CompleteSpace E] {u v : Hy (Nil X)} {f : Hy (Nil E)} {s : Hy ℝ}
    (hs : Ev (s ≠ 0)) (hb : B ≲[β] s)
    (hu : Joint β s l (fun t y => u t y - u 0 x) x)
    (hv : Joint β B l (fun t y => v t y - u t y) x)
    (hf : ∀ z : Hy X, ‖z - u 0 x‖ ≲[β] B → Joint β A s f z) :
    Joint β (A * (B / s)) l (fun t y => f t (v t y) - f t (u t y)) x := by
  let U : Hy (Nil (V 2 × X)) := fun t y => (t, s⁻¹ • (u t y - u 0 x))
  let W : Hy (Nil (V 2 × X)) := fun t y => (t, s⁻¹ • (v t y - u 0 x))
  have g : Joint β 1 l U x :=
    Joint.time.prodMk ((hu.const_smul (.refl _)).mono (by ugrow []))
  have d : Joint β (B / s) l (fun t y => W t y - U t y) x := by
    simp only [W, U, Prod.mk_sub_mk, sub_self, ←smul_sub, sub_sub_sub_cancel_right]
    exact Joint.zero.prodMk ((hv.const_smul (.refl _)).mono (by ugrow []))
  have h : Joint β 1 l W x := by
    simpa only [sub_add_cancel] using ((d.mono (by ugrow [hb])).add g)
  let F : Hy (V 2 × X → E) := fun p => f p.1 (u 0 x + s • p.2)
  have k : Joint β (A * (B / s)) l (fun t y => F (W t y) - F (U t y)) x := by
    apply AllJetAt.comp_sub d h g
    simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]
    intro z hz
    have e : Ev (z.1 = 0 ∧ ‖z‖ ≤ ‖W 0 x - U 0 x‖) := by
      simp only [U, sub_self, smul_zero, Prod.mk_zero_zero] at hz
      simp only [U, sub_self, smul_zero, Prod.mk_zero_zero, sub_zero]
      filter_upwards [hz] with _ h
      rcases h with ⟨a, b, ha, hb, h, e⟩
      rw [←e, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg ha]
      exact ⟨smul_zero a, (mul_le_of_le_one_left (norm_nonneg _) (h ▸ le_add_of_nonneg_right hb))⟩
    have g : ‖z.2‖ ≲[β] B / s := by
      ugrow [e.mono And.right, d.val,
        show Ev (‖z.2‖ ≤ ‖z‖) from .of_forall (by intro; rw [Prod.norm_def]; exact le_max_right _ _)]
    have j : AllJetAt β 1 (fun p => p) z := .id (by ugrow [e.mono And.right, d.val, hb])
    apply (hf (u 0 x + s • z.2) (by simp only [add_sub_cancel_left, norm_smul]; ugrow [g])).plot hs
      j.fst (e.mono And.left) (g := fun p => u 0 x + s • p.2) _ (.of_forall rfl)
    simp only [add_sub_add_left_eq_sub, ←smul_sub]
    pjet [j, g, hb]
  apply k.congr
  exact hs.mono fun h => .of_forall fun _ => by simp only [F, W, U, smul_inv_smul₀ h, add_sub_cancel]

end

variable [Zoom] [Depth] [Bench]

/-- Synthetic point in range. -/
def Reach (d : Hy Kit) (i : Hy Lift) (x : Hy X) (B : Hy ℝ) (z : Hy X) : Prop :=
  ‖z - back d i x‖ ≲[poly] B

/-- Families of shifts in the synthetic chart, at estimation scale l.
B bounds both distance and jet, but if B is large we need to know
the positive jets of the shifted argument stay affordable by the
thickness at destination (`fits`).
-/
structure Move (d : Hy Kit) (i : Hy Lift) (x : Hy X)
    (l B : Hy ℝ) (u : Hy (Nil X)) : Prop extends Sight d i x where
  view : Ev (View d i x)
  pos : Ev (0 < B)
  small : B ≺[poly] age d i x
  scale : l ≲[poly] thin d i x
  shift : AtScale poly x l B (fun t y => u t y - back d i y)
  fits : AtScale poly x l (Pulse.d r (u 0 x)) (fun t y => u t y - u 0 x)

variable {d : Hy Kit} {k : Hy Keys} {s : Hy Suite} {K : Hy Kiln} {v : Hy (Nil H)}
  {i : Hy Lift} {h : Hy Half}

local macro:max "music" : term => `(answer (relay d s K) v)
local macro:max "pot" : term => `((fun t => K (v t) i h))
local macro:max "R₀" : term => `(age d i x)
local macro:max "d₀" : term => `(thin d i x)
local macro:max "eₓ" : term => `(aspect d i x)
local macro:max "q₀" : term => `(glint d i x)
local macro:max "w₀" : term => `(nibWidth d i x)
local macro:max "V₀" : term => `(volume d i x)
local macro:max "J₀" : term => `(AtScale poly x d₀)
variable [Early] [Slow] [Brief]
  {A B l : Hy ℝ} {y z : Hy X} {u : Hy (Nil X)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Points nearby -/

/-- Physical point nearby; both points in frame. -/
structure Next (d : Hy Kit) (i : Hy Lift) (x : Hy X) (B : Hy ℝ) (y : Hy X) : Prop
    extends Sight d i y where
  start : Sight d i x
  small : B ≺[poly] age d i x
  change : ‖back d i y - back d i x‖ ≲[poly] B
  delta : ‖y - x‖ ≲[poly] B * rad x

namespace Sight

lemma neighbor (p : Sight d i x) (hx : Ev (View d i x)) (hb : B ≺[poly] R₀)
    (hz : Reach d i x B z) :
    Next d i x B ((chart d i).ψ z) ∧ Ev (back d i ((chart d i).ψ z) = z) := by
  unfold Reach at hz
  have e := p.room hx (z := z) (by ugrow [hz, hb, p.ticks, subp_poly, mac_subp])
  have k := e.1.mono fun g => g.2.2
  refine ⟨⟨.of_screen p.prism (e.1.mono fun g => g.2.1), p, hb, ?_, ?_⟩, k⟩
  · have eq : Ev (‖back d i ((chart d i).ψ z) - back d i x‖ = ‖z - back d i x‖) :=
      k.mono fun e => by rw [e]
    ugrow [hz, eq]
  · ugrow [hz, e.2, subp_poly]

end Sight

lemma Sight.next (p : Sight d i x) (hx : Ev (View d i x)) (hb : B ≺[poly] R₀)
    (hy : ‖y - x‖ ≲[poly] B * rad x) :
    Next d i x B y := by
  have e : ‖y - x‖ ≺[subp] rad x := by ugrow [hy, hb, p.ticks, subp_poly]
  have q := p.margin (by norm_num) (by norm_num) le_rfl hx e
  exact ⟨.of_screen p.prism q, p, hb,
    by ugrow [p.lip (by norm_num) (by norm_num) hx e, hy, subp_poly], hy⟩

omit [Early] [Slow] [Brief] in
lemma Next.reach (g : Next d i x B y) : Reach d i x B (back d i y) := g.change

namespace Next

variable (g : Next d i x B y)
include g

lemma compared :
    age d i y ≐ R₀ ∧ rad y ≐ rad x ∧
    thin d i y - d₀ ≲[poly] B := by
  ugrow [g.change, g.small, g.delta, g.start.ticks,
    R_diff r (back d i x) (back d i y), radius_diff x y,
    d_diff r_pos (back d i x) (back d i y), subp_poly]

lemma volume_eq : volume d i y ≐ V₀ := by
  unfold volume; ugrow [g.compared]

lemma tight (hb : B ≺[poly] d₀ ∨ B ≲[poly] r) :
    thin d i y ≐[poly] d₀ := by
  rcases hb with h|h <;> ugrow [g.compared, h, g.start.ticks, g.ticks]

omit [Slow] [Brief] in
lemma cone (hc : Ev (Cone d i h x)) (hn : d₀ ≺ R₀) :
    Ev (Cone d i h y) :=
  cone_near r_pos hn hc (by ugrow [g.change, g.small])

lemma width_sq (hb : Ev (0 < B)) :
    nibWidth d i y ^ 2 ≲[poly] w₀ ^ 2 + B / R₀ := by
  by_cases hn : d₀ ≺ R₀
  · obtain ⟨h, hc⟩ := cone_exists r_pos hn
    have hy := g.cone hc hn
    ugrow [g.start.glint_slide g.toSight hc hy, cone_bearing r_pos hc hy,
      g.change, g.small, g.compared, hb, g.rates, g.start.rates, g.nib_tick, g.start.nib_tick]
  · ugrow [hn, hb, g.rates, g.start.rates, g.nib_tick, g.start.nib_tick]

end Next

/-! ## Comparison formulas -/

/-- Jump under a change of synthetic argument. -/
def shifted : Hy (Kit → Lift → Nil X → Nil E → Nil E) :=
  fun d i u f t y => f t (u t y) - f t (back d i y)

/-- Jump, from a physical field. -/
def moved : Hy (Kit → Lift → Nil X → Nil E → Nil E) :=
  fun d i u f t y => f t ((chart d i).ψ (u t y)) - f t y

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma Joint.recenter {β : Budget} {l' : Hy ℝ} {f : Hy (Nil E)}
    (hf : Joint β A l f x) (e : Ev (x = y)) (h : Ev (l = l')) :
    Joint β A l' f y :=
  AllJetAt.congr hf ((e.and h).mono fun g => .of_forall fun _ => by dsimp only; rw [g.1, g.2])

namespace Move

variable (g : Move d i x l B u)
include g

omit [Early] [Slow] [Brief] in
lemma here : Reach d i x B (u 0 x) := g.shift.val

lemma inverse_delta : AtScale poly x l d₀ (fun _ y => back d i y - back d i x) :=
  (g.thinMeter.loosen subp_poly).narrow (g.inv_delta.mono_budget subp_poly) g.scale

omit [Slow] [Brief] in
lemma fetch {f : Hy (Nil E)}
    (hf : Joint poly A (Pulse.d r (u 0 x)) f (u 0 x)) :
    AtScale poly x l A (fun t y => f t (u t y)) :=
  hf.comp (by ugrow [sizes r_pos (u 0 x)]) g.fits (.of_forall rfl)

lemma fetch_here {f : Hy (Nil E)}
    (hf : Joint poly A d₀ f (back d i x)) :
    AtScale poly x l A (fun t y => f t (back d i y)) :=
  hf.comp g.thin_nz g.inverse_delta (.of_forall rfl)

lemma self_next : Next d i x B x :=
  g.next g.view g.small (by simp only [sub_self, norm_zero]; ugrow [])

lemma dest {f : Hy (Nil E)}
    (hf : ∀ y : Hy X, Next d i x B y →
      Joint poly A (thin d i y) f (back d i y)) :
    AtScale poly x l A (fun t y => f t (u t y)) := by
  have ⟨n, e⟩ := g.neighbor g.view g.small g.here
  exact g.fetch ((hf _ n).recenter e (e.mono fun e => by rw [thin, e]))

variable [CompleteSpace E] {f : Hy (Nil E)}

lemma chord
    (hf : ∀ y : Hy X, Next d i x B y →
      Joint poly A (age d i y) f (back d i y)) :
    AtScale poly x l (A * (B / R₀)) (shifted d i u f) := by
  apply joint_chord (by ugrow [g.rates]) (by ugrow [g.small])
    (g.inverse_delta.mono (by ugrow [g.rates])) g.shift
  intro z hz
  have ⟨n, e⟩ := g.neighbor g.view g.small hz
  exact ((hf _ n).narrow (by ugrow [n.rates]) (by ugrow [n.compared])).recenter e (.of_forall rfl)

lemma modulus
    (hf : ∀ y : Hy X, Next d i x B y →
      Joint poly A (thin d i y) f (back d i y)) :
    AtScale poly x l (A * B / (d₀ + B)) (shifted d i u f) := by
  by_cases h : B ≺[poly] d₀
  · have g₁ : AtScale poly x l (A * (B / d₀)) (shifted d i u f) := by
      apply joint_chord g.thin_nz (by ugrow [h]) g.inverse_delta g.shift
      intro z hz
      have ⟨n, e⟩ := g.neighbor g.view g.small hz
      exact ((hf _ n).narrow n.thin_nz (by ugrow [n.tight (.inl h)])).recenter e (.of_forall rfl)
    exact g₁.mono (by ugrow [g.rates, g.pos, h])
  exact ((g.dest hf).sub (g.fetch_here (hf _ g.self_next))).mono (by ugrow [g.rates, g.pos, h])

omit [CompleteSpace E] in
lemma to_moved (hf : AtScale poly x l A
    (shifted d i u (fun t z => f t ((chart d i).ψ z)))) :
    AtScale poly x l A (moved d i u f) := by
  apply hf.transport
  filter_upwards [g.eventually_right] with _ e
  filter_upwards [continuous_snd.continuousAt.eventually e] with p ep
  rw [moved, shifted, ep]

lemma regular
    (hf : ∀ y : Hy X, Next d i x B y →
      AtScale poly y (age d i y) A f) :
    AtScale poly x l (A * (B / R₀)) (moved d i u f) :=
  g.to_moved (g.chord fun y n =>
    (n.joint_iff subp_poly (by ugrow [n.rates]) (.refl _)).mp (hf y n))

lemma coarse
    (hf : ∀ y : Hy X, Next d i x B y →
      AtScale poly y (thin d i y) A f) :
    AtScale poly x l (A * B / (d₀ + B)) (moved d i u f) :=
  g.to_moved (g.modulus fun y n =>
    (n.joint_iff subp_poly n.thin_nz (by ugrow [n.rates])).mp (hf y n))

end Move

/-! ## Axial modulus -/

namespace Choir

variable (c : Choir d k s) (hw : weak = false) (p : Sight d i x) (hc : Ev (Cone d i h x))
include c hw p hc

lemma raw_core :
    AtScale subp x R₀ V₀
      (fun _ => carry d i (cinder h (original d s i))) :=
  (p.solo_project.joint.mv (p.solo_reg (c.stable hw p hc)).joint).mono (by ugrow [])

lemma raw_jump :
    AtScale subp x d₀ (V₀ * w₀ ^ 2)
      (fun _ => s.h i - carry d i (cinder h (original d s i))) := by
  apply (((p.regular p.solo_project).mv
    (p.solo_small (c.jump_jet hw p hc)).joint).mono (by ugrow [])).transport
  filter_upwards [p.eventually_carried (s.h i)] with _ e
  filter_upwards [continuous_snd.continuousAt.eventually e] with z g
  rw [Pi.sub_apply, jump, Matrix.mulVec_sub, g]
  rfl

end Choir

lemma Move.axial_modulus (g : Move d i x l B u) (c : Choir d k s) (hw : weak = false) :
    AtScale poly x l (V₀ * (B / R₀ + B / (d₀ + B) * w₀ ^ 2)) (moved d i u (fun _ => s.h i)) := by
  by_cases h : d₀ ≺ R₀
  · obtain ⟨a, hc⟩ := cone_exists r_pos h
    have q := g.regular (A := V₀) (f := fun _ => carry d i (cinder a (original d s i))) (fun _ n =>
      ((c.raw_core hw n.toSight (n.cone hc h)).mono (by ugrow [n.volume_eq])).mono_budget subp_poly)
    have q' := g.coarse (A := V₀ * (w₀ ^ 2 + B / R₀))
      (f := fun _ => s.h i - carry d i (cinder a (original d s i)))
      (fun _ n => ((c.raw_jump hw n.toSight (n.cone hc h)).mono_budget subp_poly).mono
        (by ugrow [n.volume_eq, n.width_sq g.pos]))
    apply ((q.mono (by ugrow [g.rates, g.pos])).add
      (q'.mono (by ugrow [g.rates, g.pos]))).transport
    exact Here.all fun _ _ => by simp only [moved, Pi.sub_apply]; abel
  · apply (g.coarse (A := V₀) ?_).mono (by ugrow [g.rates, g.pos, h])
    exact fun _ n => ((c.fluted hw n.toSight).size.mono (by ugrow [n.volume_eq])).mono_budget subp_poly

/-! ## With the actual shift -/

local macro:max "χ" : term => `(fun t => slip d i h (pot t))
local macro:max "τ" : term => `(fun t => replay d i h (pot t))
local macro:max "z₁" : term => `(χ 0 x)
local macro:max "y₁" : term => `(τ 0 x)
local macro:max "f₀" : term => `(original d s i)
local macro:max "f₁" : term => `(rough h f₀)

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma slip_thin :
    Pulse.d r z₁ ≐[subp] d₀ := by
  ugrow [p.slip_near, p.ticks, d_diff r_pos (back d i x) z₁, sizes r_pos z₁]

lemma fits :
    AtScale subp x d₀ (Pulse.d r z₁) (fun t y => χ t y - z₁) := by
  apply (((p.slip_delta.mono (by ugrow [p.rates, p.slip_thin])).add
    (p.inv_delta.mono (by ugrow [p.slip_thin]))).sub
    (Joint.const (p.slip_near.trans (by ugrow [p.rates, p.slip_thin])))).transport
  exact Here.all fun _ _ => by dsimp only; abel

lemma slip_jet : AtScale subp x d₀ R₀ χ :=
  ((p.slip_delta.mono (by ugrow [p.rates])).add (p.regular p.solo_back)).transport
    (.all fun _ _ => (sub_add_cancel ..).symm)

variable [Deep]

lemma trip :
    Move d i x d₀ (r * R₀) χ :=
  ⟨p.toSight, p.view, by ugrow [p.ticks], by ugrow [r_poly, p.ticks], .refl _,
    by simp only [slip, add_sub_cancel_left]; pjet [p.delayed_size],
    p.fits.mono_budget subp_poly⟩

lemma there : Next d i x (r * R₀) y₁ :=
  (p.neighbor p.view p.trip.small p.trip.here).1

lemma across : Ev (Cone d i h y₁) :=
  p.there.cone p.cone (by ugrow [p.narrow])

omit [Deep] in
lemma thickness : thin d i y₁ ≐[subp] d₀ := by
  have e : Ev (thin d i y₁ = Pulse.d r z₁) :=
    p.slip_local.mono fun g => congrArg (Pulse.d r) g.2.2
  ugrow [e, p.slip_thin]

lemma width_kept : nibWidth d i y₁ ^ 2 ≲[poly] w₀ ^ 2 := by
  ugrow [p.there.width_sq p.trip.pos, p.rates, p.nib_tick, subp_poly]

variable {β : Budget}

omit [Deep] in
lemma slip_pull {f : Hy (Nil E)} (hb : subp ≤ β)
    (hf : Joint β A (thin d i y₁) f (back d i y₁)) :
    AtScale β x d₀ A (fun t y => f t (χ t y)) :=
  (hf.recenter (p.slip_local.mono fun g => g.2.2)
      (p.slip_local.mono fun g => congrArg (Pulse.d r) g.2.2)).comp
    (by ugrow [p.slip_thin, p.rates]) (w := χ) (p.fits.mono_budget hb) (.of_forall rfl)

lemma replay_pull {f : Hy (Nil E)} (hb : subp ≤ β)
    (hf : AtScale β y₁ (thin d i y₁) A f) :
    AtScale β x d₀ A (fun t y => f t (τ t y)) :=
  p.slip_pull hb ((p.there.joint_iff hb p.there.thin_nz (by ugrow [p.there.rates])).mp hf)

omit [Deep] in
lemma slip_read {f : Hy (X → E)}
    (hf : Solo subp A (thin d i y₁) f (back d i y₁)) :
    AtScale subp x d₀ A (fun t y => f (χ t y)) :=
  p.slip_pull le_rfl hf.joint

lemma there_nhds {P : Hy (Nil Prop)} (h : Here y₁ P) :
    Here x (fun t y => P t (τ t y)) := by
  -- Need τ continuous; transfer joint id field.
  have f := p.replay_pull le_rfl (f := fun _ y => y)
    (A := rad y₁) (by pjet [radius_tick y₁, p.there.rates])
  exact f.pull p.thinMeter.nz h

omit [Deep] in
lemma there_back :
    Here x (fun t y => back d i (τ t y) = χ t y) := by
  filter_upwards [p.slip_local, Ω_open, p.slip_jet.cd p.thinMeter.nz 0, back_chart p.prism]
    with _ g h f e
  exact (f.continuousAt.eventually ((h d i).eventually_mem g.1)).mono fun _ h => e h

lemma there_raw :
    Here x (fun t y => s.h i (τ t y) = project d i (τ t y) *ᵥ f₀ (χ t y)) := by
  have g := p.there_nhds (P := fun _ y => s.h i y = carry d i f₀ y)
    ((p.there.eventually_carried (s.h i)).mono fun e => e.comp_tendsto (continuous_snd.tendsto (0, y₁)))
  near_here [g, p.there_back]
  intro _ t y e b
  rw [e, carry, b]

omit [Deep] in
lemma there_sky :
    Here x (fun t y => sky d i h (τ t y) = sky d i h y) :=
  p.there_back.imp fun _ _ b => by rw [sky, sky, b]; simp only [slip_set, bearing_setS]

variable [CompleteSpace E] {f : Hy (Nil E)}

/-- Difference between evaluating now and at the replay point,
for a field regular at full age: r times the size. -/
lemma lag
    (hf : ∀ y : Hy X, Next d i x (r * R₀) y →
      AtScale poly y (age d i y) A f) :
    J₀ (r * A) (fun t y => f t y - f t (τ t y)) := by
  apply ((p.trip.regular hf).mono (by ugrow [])).neg.transport
  exact Here.all fun _ _ => by rw [moved, neg_sub]; rfl

lemma lag_thin
    (hf : ∀ y : Hy X, Next d i x (r * R₀) y →
      AtScale poly y (thin d i y) A f) :
    J₀ (r * A / eₓ) (fun t y => f t y - f t (τ t y)) := by
  apply ((p.trip.coarse hf).mono (by ugrow [p.rates])).neg.transport
  exact Here.all fun _ _ => by rw [moved, neg_sub]; rfl

lemma lag_project :
    J₀ r (fun t y => project d i y - project d i (τ t y)) := by
  simpa only [mul_one] using p.lag (f := fun _ => project d i) fun _ n =>
    n.solo_project.joint.mono_budget subp_poly

end Active

/-! ## Cost of shifting and modification -/

lemma Choir.rough_size (c : Choir d k s) (hw : weak = false)
    (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp (V₀ * w₀ ^ 2) d₀ f₁ (back d i x) := by
  unfold rough
  have t : Solo subp 1 d₀ (fun z => tt (bearing h z)) (back d i x) :=
    ((reg_tt subp r_pos hc).thin r_pos).small r_pos
  pjet [t, c.jump_jet hw p hc]

variable [Deep]

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma read_raw : AtScale subp x d₀ V₀ (fun t y => f₀ (χ t y)) :=
  (p.slip_read ((p.polar p.hw p.there.toSight).thin.small r_pos)).mono
    (by ugrow [p.there.volume_eq])

lemma read_rough : J₀ (V₀ * w₀ ^ 2) (fun t y => f₁ (χ t y)) :=
  ((p.slip_read (p.rough_size p.hw p.there.toSight p.across)).mono_budget subp_poly).mono
    (by ugrow [p.there.volume_eq, p.width_kept])

lemma correction :
    J₀ (V₀ * r) (fun t y => post d i h (pot t) y *ᵥ f₁ (χ t y)) :=
  (p.post_fine.jet.mv p.read_rough).mono
    (by ugrow [p.rates, p.nib_tick, subp_poly])

lemma music_lag :
    J₀ (V₀ * r) (fun t y => music i t y - s.h i (τ t y)) := by
  apply (((p.lag_project.mv (p.read_raw.mono_budget subp_poly)).mono (by ugrow [])).add
    p.correction).transport
  near_here [p.formula, p.there_raw]
  intro _ t y a b
  rw [a, b, play, Matrix.sub_mulVec]
  dsimp only
  abel

lemma music_size : AtScale subp x d₀ V₀ (music i) := by
  have c : AtScale subp x d₀ V₀ (fun t y => post d i h (pot t) y *ᵥ f₁ (χ t y)) :=
    fun n => ⟨(p.correction n).cd, by ugrow [(p.correction n).bound, r_poly]⟩
  exact ((((p.regular p.solo_project).mv p.read_raw).mono (by ugrow [])).add c).transport p.formula

lemma music_change :
    J₀ (V₀ * r * w₀ ^ 2 / eₓ) (fun t y => music i t y - s.h i y) := by
  apply ((p.music_lag.mono (by ugrow [p.rates, p.nib_tick])).add
    ((p.trip.axial_modulus p.toChoir p.hw).mono (by ugrow [p.rates, p.nib_tick]))).transport
  exact Here.all fun _ _ => (sub_add_sub_cancel ..).symm

end Active

namespace Stand

variable (p : Stand d k s K v i x)
include p

lemma size : AtScale subp x d₀ V₀ (music i) := by
  rcases p.cases_hot with ⟨_, a⟩ | g
  · exact a.music_size
  · exact (p.toChoir.fluted p.hw p.toSight).size.transport (p.cold_eq g)

lemma change :
    J₀ (V₀ * r * w₀ ^ 2 / eₓ) (fun t y => music i t y - s.h i y) := by
  rcases p.cases_hot with ⟨_, a⟩ | g
  · exact a.music_change
  · exact Joint.zero.transport ((p.cold_eq g).imp fun _ _ => sub_eq_zero.mpr)

lemma small_change : J₀ r (fun t y => music i t y - s.h i y) :=
  p.change.mono (by unfold volume; ugrow [p.rates, p.nib_tick, b_tick])

lemma near_inset (hr : R₀ ≲[poly] r) :
    AtScale poly x r r (fun t => inset d i (music i t) (strongModel d k i.1)) := by
  apply p.thin_boost subp_poly
  apply (((((p.regular p.solo_readout).mono_budget subp_poly).mv p.small_change).mono (by ugrow [])).add
    ((p.raw_inset p.hw p.toSight (by ugrow [hr, r_poly])).mono_budget subp_poly)).transport
  exact Here.all fun _ _ => by rw [inset, inset, Matrix.mulVec_sub, ←add_sub_assoc, sub_add_cancel]

end Stand

lemma Recital.music_inset (p : Recital d k s K v) :
    StrongInset d (fun i => music i 0) (strongModel d k) :=
  fun hi hr => ((p.stand hi).near_inset hr).solo

/-! ## Frozen comparison and slope gain -/

namespace Stand

variable (p : Stand d k s K v i x)
include p

lemma frozen (hb : Ev (0 < B)) (hr : r ≲[poly] B) (hl : l ≲[subp] d₀)
    (hB : l ≲[poly] B) (h : B ≺[poly] R₀) (hy : ‖y - x‖ ≲[poly] B * rad x) :
    AtScale poly x l (V₀ * (B / R₀ + B / (d₀ + B) * w₀ ^ 2))
      (fun t z => music i t z - s.h i y) := by
  have n := p.next p.view h hy
  have g : Move d i x l B (fun _ _ => back d i y) := by
    refine ⟨p.toSight, p.view, hb, h, hl.mono subp_poly, ?_, ?_⟩
    · apply ((Joint.const n.change).sub
        (((p.back_diff (by ugrow [hl, p.rates])).joint.mono_budget subp_poly).mono hB)).transport
      exact Here.all fun _ _ => (sub_sub_sub_cancel_right ..).symm
    · simp only [sub_self]; exact .zero
  apply ((((p.thinMeter.loosen subp_poly).narrow p.change (hl.mono subp_poly)).mono
    (by ugrow [hb, hr, p.rates, subp_poly])).sub (g.axial_modulus p.toChoir p.hw)).transport
  exact n.right.mono fun e => .of_forall fun _ => by simp only [moved, e, sub_sub_sub_cancel_right]

lemma axial_lift :
    J₀ (V₀ * w₀ ^ 2) (fun t y => music i t y - s.h i x) := by
  by_cases g : d₀ ≺[poly] R₀
  · exact (p.frozen (by ugrow [p.rates]) (by ugrow [p.rates]) (.refl _) (.refl _) g
      (by simp only [sub_self, norm_zero]; ugrow [])).mono (by ugrow [p.rates, p.nib_tick])
  · exact ((p.size.sub (.const (p.toChoir.fluted p.hw p.toSight).size.val)).mono_budget subp_poly).mono
      (by ugrow [p.rates, p.nib_tick, g])

lemma axial_slope :
    J₀ (V₀ * w₀ ^ 2 / d₀) (fun t => slope (music i t)) := by
  apply ((p.thinMeter.loosen subp_poly).slope p.axial_lift).transport
  exact Here.all fun _ _ => funext fun _ => by
    simp only [slope_apply, rpd, pd_sub_const]

end Stand

omit [Deep] in
lemma AlignedPair.width {j : Hy Lift} (g : AlignedPair d i j x) (p : Sight d i x) :
    w₀ ^ 2 ≲[poly] d₀ + angle d i j x ^ 2 := by
  ugrow [p.glint_cover g.adj g.cone, g.ord, p.rates, p.nib_tick, angle_nonneg d i j x]

lemma Recital.slopeGain (p : Recital d k s K v) : SlopeGain d √b music x := by
  intro i j h _ _ g
  have a := p.stand h
  apply (a.thin_boost subp_poly a.axial_slope).mono
  unfold volume; ugrow [g.width a.toSight, a.rates, g.ord, b_tick]

/-! ## Cost accounting for exterior fields -/

/-- Total site allowance. -/
def charge : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => ledger d x * age d i x ^ 2 * thin d i x

local macro:max "M₀" : term => `(cost d i x)
local macro:max "Q₀" : term => `(crossing d i x)
local macro:max "C₀" : term => `(charge d i x)
local macro:max "Jᵦ" : term => `(AtScale poly x r)

namespace Stand

variable (p : Stand d k s K v i x)
include p

omit [Deep] in
lemma charge_eq :
    Ev (0 < C₀ ∧ C₀ = ledger d x * R₀ ^ 2 * d₀) ∧ q₀ ≲ C₀ := by
  unfold charge; ugrow [p.rates, p.venue.ledger_one x, p.venue.pays_glint p.view]

variable [PairAPI]

lemma charge_cross : Q₀ ≲[poly] C₀ := by
  refine (p.venue.crossing_env p.view).bound (by ugrow [p.rates, p.charge_eq]) fun j h => ?_
  have ho := h.mono And.left
  have hj := h.mono And.right
  have q := p.venue.sight hj
  by_cases a : d₀ ≺[poly] 1
  swap
  · ugrow [a, p.rates, q.rates, p.charge_eq, subp_poly]
  by_cases b : thin d j x ≺[poly] 1
  swap
  · ugrow [b, p.rates, q.rates, p.charge_eq]
  have hc := PairAPI.across p.hd ⟨view_window p.view, view_window hj, a, b⟩ ho
  ugrow [hc.left, p.rates, q.rates, p.charge_eq, p.venue.pays_pair p.view hj ho]

lemma bills :
    q₀ ≲ C₀ ∧
    M₀ * w₀ ^ 2 ≲[poly] C₀ ∧
    eₓ * M₀ ≲ q₀ := by
  ugrow [p.rates, p.cost_rate p.venue, p.nib_tick, p.charge_eq, p.charge_cross]

variable {j : Hy Lift}

lemma pair_fine (a : d₀ ≺[poly] 1) (hj : Ev (View d j x)) (hn : Ev (i≠j)) :
    1 / age d j x ≲[poly] q₀ ∧
    R₀ * nibWidth d j x ^ 2 / (age d j x * (d₀ + thin d j x)) ≲[poly] M₀ := by
  have q := p.venue.sight hj
  by_cases b : thin d j x ≺[poly] 1
  swap
  · ugrow [p.rates, p.cost_rate p.venue, q.rates, q.nib_tick, b, subp_poly]
  have he : Encounter d i j x := ⟨view_window p.view, view_window hj, a, b⟩
  by_cases adj : Ev (Adj d i j)
  · rcases PairAPI.aligned p.hd he adj with g|g
    · ugrow [p.rates, p.cost_rate p.venue, q.rates, q.nib_tick, g.ord, g.thin_age,
        g.sky, angle_nonneg d i j x, p.glint_cover adj g.cone, subp_poly]
    · ugrow [p.rates, p.cost_rate p.venue, q.rates, g.width q, g.ord, g.sky, subp_poly]
  have ho : Ev (Off d i j) := hn.and (ev_not.mpr adj)
  have g := PairAPI.across p.hd he ho
  ugrow [p.rates, p.cost_rate p.venue, q.rates, q.nib_tick, g.left, g.right,
    p.venue.crossing_cover p.view ho hj]

lemma external_rate (hj : Ev (View d j x)) (hn : Ev (i≠j)) :
    1 / age d j x ≲[poly] C₀ := by
  by_cases a : d₀ ≺[poly] 1
  · exact (p.pair_fine a hj hn).1.trans (by ugrow [p.charge_eq])
  · ugrow [p.rates, (p.venue.sight hj).rates, a, p.charge_eq, p.venue.pays hj, subp_poly]

lemma foreign_cost (hj : Ev (View d j x)) (hn : Ev (i≠j))
    (hs : eₓ * q₀ ≺[poly] 1) (hy : ‖y - x‖ ≲[poly] d₀ * rad x) :
    Jᵦ (r * eₓ * M₀) (fun t z => music j t z - s.h j y) := by
  have q := p.stand hj
  have n := p.pair_fine (by ugrow [p.rates, subp_poly, hs]) hj hn
  apply (q.frozen (by ugrow [p.rates]) (by ugrow [p.rates]) (by ugrow [q.rates])
    (by ugrow [p.rates]) (by ugrow [p.rates, q.rates, n, hs, subp_poly]) hy).mono
  unfold volume; ugrow [p.rates, q.rates, p.cost_rate p.venue, n, subp_poly, b_tick]

end Stand

/-! ## External perturbation -/

local macro:max "ext₀" : term => `(fun t => stream (fun j => music j t) (v t) i)
local macro:max "c₀" : term => `(center d i h x)

omit [Bench] [Early] [Slow] [Brief] [Deep] in
lemma stream_sum [UIdx] {f : Fans H} {i : Lift} {u : Fabric} {z : X} {s : Finset Lift}
    (hi : i ∈ s) (h : ∀ j ∉ s, f j z = 0) :
    stream f u i z = r⁻¹ • (u z + ∑ j ∈ s.erase i, f j z) := by
  rw [stream, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, chorus_eq h, ←Finset.sum_erase_add _ _ hi,
    add_sub_cancel_right]

namespace Stand

variable (p : Stand d k s K v i x)
include p

omit [Deep] in
lemma roster_ext :
    Here x (fun t y => ext₀ t y = r⁻¹ • (v t y + ∑ j ∈ (roster d x).erase i, music j t y)) := by
  filter_upwards [p.music_plays (v := v) |>.roll p.venue p.ne, p.venue.mem_roster.mpr p.view] with _ h hi
  filter_upwards [continuous_snd.continuousAt.eventually h] with u hu
    using stream_sum hi (fun j hj => hu j hj u.1)

omit [Deep] in
lemma roster_raw (hy : ‖y - x‖ ≺[subp] rad x) :
    Ev (∀ t, stream s.h (v t) i y =
      r⁻¹ • (v t y + ∑ j ∈ (roster d x).erase i, s.h j y)) := by
  have e : Ev (∀ j ∉ roster d x, s.h j y = 0) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    have h : Ev (¬Lit d j y) := by
      apply ev_not.mpr; intro g
      apply ev_not.mp hj
      apply p.venue.mem_roster.mpr
      exact (p.venue.sight g).margin (by norm_num) (by norm_num) (by norm_num) g
        (by have ee : Ev (‖x - y‖=‖y - x‖) := .of_forall (norm_sub_rev ..)
            ugrow [hy, ee, p.rates, radius_diff x y])
    filter_upwards [p.plays.point, h] with _ g h using g _ _ h
  filter_upwards [e, p.venue.mem_roster.mpr p.view] with _ e hi t using stream_sum hi e

lemma ext_rate (ha : 1 ≲[poly] A)
    (g : ∀ j : Hy Lift, Ev (View d j x) → Ev (i≠j) → 1 / age d j x ≲[poly] A) :
    Jᵦ A ext₀ := by
  have h := roster_sum_erase (i := i) (x := x) (l := r) (B := r * A) (u := music) p.venue fun j hj n =>
    let q := p.stand hj
    (q.thin_boost subp_poly (q.size.mono_budget subp_poly)).mono
      (by unfold volume;ugrow [g j hj (n.mono Ne.symm), b_tick])
  refine Joint.transport ?_ p.roster_ext
  pjet [h, (p.canvas.boost p.ne).mono_budget subp_poly, ha]

lemma canvas_modulus (hy : ‖y - x‖ ≲[poly] d₀ * rad x) (ht : d₀ ≺[poly] 1) :
    Jᵦ (r * d₀) (fun t z => v t z - v t y) := by
  have e : Jᵦ (d₀ * rad x) (fun _ z => y - z) :=
    ((Joint.const hy).sub (Joint.displ.mono (by ugrow [p.rates]))).transport
      (Here.all fun _ _ => (sub_sub_sub_cancel_right ..).symm)
  have g : Jᵦ (r * (d₀ * rad x / rad x)) (fun t z => v t y - v t z) := by
    apply joint_chord (by ugrow [p.rates]) (by ugrow [ht])
      (Joint.displ.mono (by ugrow [p.rates, r_poly])) e
    intro z hz
    have a : rad z ≐ rad x := by ugrow [p.rates, radius_diff x z, hz, ht]
    have b : Ev (rad z≠0) := by ugrow [p.rates, a]
    exact ((p.canvas z (b.mono rad_eq_zero.not.mp)).mono_budget subp_poly).narrow b (by ugrow [a])
  simpa only [neg_sub] using ((g.neg).mono (B := r * d₀) (by ugrow []))

variable [PairAPI]

lemma ext_charge : Jᵦ C₀ ext₀ :=
  p.ext_rate (by ugrow [p.rates, p.charge_eq]) fun _ => p.external_rate

lemma ext_fine (he : eₓ ≺[poly] 1) : Jᵦ q₀ ext₀ :=
  p.ext_rate (by ugrow [p.rates]) fun _ hj hn =>
    (p.pair_fine (by ugrow [p.rates, he, subp_poly]) hj hn).1

lemma ext_compare (hs : eₓ * q₀ ≺[poly] 1) (hy : ‖y - x‖ ≲[poly] d₀ * rad x) :
    Jᵦ (eₓ * M₀) (fun t z => ext₀ t z - stream s.h (v t) i y) := by
  have ht : d₀ ≺[poly] 1 := by ugrow [hs, p.rates, subp_poly]
  have g := roster_sum_erase (i := i) (u := fun j t z => music j t z - s.h j y) p.venue
    fun j hj hn => p.foreign_cost hj (hn.mono Ne.symm) hs hy
  apply ((((p.canvas_modulus hy ht).mono
    (by ugrow [p.rates, p.cost_rate p.venue, subp_poly])).add g).const_smul
      (.refl r⁻¹) |>.mono (by ugrow [])).transport
  filter_upwards [p.roster_ext, p.roster_raw (y := y) (by ugrow [hy, ht, p.rates, subp_poly])]
    with _ e f
  filter_upwards [e] with z g
  rw [g, f, ←smul_sub, add_sub_add_comm, Finset.sum_sub_distrib]

end Stand

namespace Active

variable (p : Active d k s K v i h x) (he : aspect d i x ≺[poly] 1)
include p he

omit [Deep] in
lemma range : d₀ ≺[poly] R₀ := by ugrow [he, p.rates]

omit [Deep] in
lemma freeze [CompleteSpace E] {f : Hy (X → E)} (hz : Reach d i x d₀ z)
    (hf : ∀ y : Hy X, Next d i x d₀ y →
      Solo subp 1 (age d i y * rad y) f y) :
    Jᵦ eₓ (fun _ y => f ((chart d i).ψ z) - f y) := by
  have g : Move d i x d₀ d₀ (fun _ _ => z) := by
    refine ⟨p.toSight, p.view, by ugrow [p.rates], p.range he, .refl _, ?_, ?_⟩
    · exact ((Joint.const hz).sub (p.inv_delta.mono_budget subp_poly)).transport
        (Here.all fun _ _ => (sub_sub_sub_cancel_right ..).symm)
    · simp only [sub_self]; exact .zero
  exact (p.thin_boost subp_poly
    (g.regular (f := fun _ => f) fun y n => (hf y n).joint.mono_budget subp_poly)).mono
      (by ugrow [p.rates])

omit [Deep] in
lemma central :
    Next d i x d₀ c₀ :=
  (p.neighbor p.view (p.range he) (z := setS h (back d i x) 0)
    (by unfold Reach; ugrow [p.central_delta p.cone])).1

omit [Deep] in
lemma here_dir :
    Jᵦ eₓ (fun _ y => ray (sky d i h x) - ray (sky d i h y)) := by
  apply (p.freeze he (z := back d i x) (by unfold Reach; simp only [sub_self, norm_zero]; ugrow [])
    fun _ n => n.sky_reg (n.cone p.cone (by ugrow [p.narrow])) (fun _ => ray_cd contDiffAt_id)).transport
  exact p.right.mono fun e => .of_forall fun _ => by simp only [e, id]

end Active

/-- Matrix for the source from the external field. -/
def wash : Hy (Kit → Lift → Half → X → Mat 10 10) :=
  fun d i h y => temper d i h y • readout d i y

omit [Deep] in
lemma Sight.wash_jet (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp 1 (R₀ * rad x) (wash d i h) x :=
  (((p.solo_temper hc).joint.smul p.solo_readout.joint).mono (by ugrow [])).solo

namespace Active

variable [PairAPI] (p : Active d k s K v i h x)
include p

lemma source_compare (hs : eₓ * q₀ ≺[poly] 1) :
    Jᵦ (eₓ * M₀) (fun t y => source d i h (ext₀ t) y -
      source d i h (stream s.h (v t) i) c₀) := by
  have he : eₓ ≺[poly] 1 := by ugrow [p.rates, hs]
  have g : Jᵦ eₓ (fun _ y => wash d i h c₀ - wash d i h y) :=
    p.freeze he (by unfold Reach;ugrow [p.central_delta p.cone])
      fun _ n => n.wash_jet (n.cone p.cone (by ugrow [p.narrow]))

  have n := p.central he
  have a : Jᵦ 1 (fun _ _ => wash d i h c₀) :=
    Joint.const ((n.wash_jet (n.cone p.cone (by ugrow [p.narrow]))).val.mono subp_poly)
  apply (((a.mv (p.ext_compare hs n.delta)).mono (by ugrow [])).sub
    ((g.mv (p.ext_fine he)).mono (by ugrow [p.rates, p.cost_rate p.venue]))).transport
  exact Here.all fun _ _ => by
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, source, wash, Matrix.smul_mulVec]; abel

lemma numerator (hs : eₓ * q₀ ≺[poly] 1) :
    Jᵦ (eₓ * M₀) (fun t y => source d i h (ext₀ t) y -
      fderiv ℝ (pot t) (back d i y) (ray (sky d i h y))) := by
  have a := p.thin_boost subp_poly (p.at_back subp_poly (p.fire.radial hs))
  have g := (p.thin_boost subp_poly p.pot_grad.jet).act (p.here_dir (by ugrow [p.rates, hs]))
  apply (((p.source_compare hs).sub a).add
    (g.mono (by ugrow [p.rates, p.cost_rate p.venue]))).transport
  exact Here.all fun _ _ => by simp only [ray, map_sub]; abel

/-- Mm4: in a thin shell the external field in frame slots may be
replaced up to the allowed error by B. -/
lemma foreign (he : eₓ ≺[poly] 1) :
    Jᵦ (eₓ * M₀) (fun t y => readout d i y *ᵥ ext₀ t y - replacement d i h (pot t) y) := by
  by_cases hs : eₓ * q₀ ≺[poly] 1
  swap
  · exact (((((p.thin_boost le_rfl (p.regular p.solo_readout)).mono_budget subp_poly).mv
        (p.ext_fine he)).mono (by ugrow [])).sub
      (p.thin_boost subp_poly p.replacement_fine.jet)).mono
        (by ugrow [p.rates, p.cost_rate p.venue, hs])

  have g := p.thin_boost le_rfl
    (p.regular ((p.solo_temper p.cone).inv_unit (p.temper_unit p.venue p.cone)))
  apply (((g.mono_budget subp_poly).smul (p.numerator hs)).mono (by ugrow [])).transport
  have hn : Here x (fun _ y => temper d i h y ≠ 0) :=
    p.conic p.cone fun _ n hc => by ugrow [n.temper_unit p.venue hc]
  exact hn.imp fun _ _ n => by rw [source, replacement, smul_sub, inv_smul_smul₀ n]

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
