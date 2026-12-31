module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.CarryData
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Peel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalPhysical

/-!
# Matching throughout the tape

Given matching launch inputs, and tapes agreeing geometrically on
the spool, we need the solutions on either side to agree through
the fold (on the core; everywhere for the carried impulses and
force data). Even though folding isn't an operation carrying one
whole solution to the other: the chart correspondence holds only
on that core and the parcel cutoffs aren't intertwined!

We run child Picard iteration starting with carried parent solution.
It suffices for the iteration step to preserve seams against the
_actual_ solution on the parent side. Picard traces and matching of
RHS imply the transformed and new iterates agree in derivative and
at tape origin, pointwise on each label of interest.
-/

open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol FastMatrix

variable [Scale]

variable {p : Pass} {e e' : EvalParams} {δ : ℝ}
  {s t : Spool} {x : AsymptoticVector3}

/-! ## Aligned charts -/

namespace Pass

variable {y : AsymptoticVector3}

lemma jac_eqOn {f g : AsymptoticVector3 → AsymptoticVector3} {s}
    (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x)
    (he : EqOn f g s) (hs : UniqueDiffOn 𝓡 s) (hx : x ∈ s) :
    jacobianWithin univ f x = jacobianWithin univ g x := by
  have h := fderivWithin_congr (𝕜 := 𝓡) he (he hx)
  rw [fderivWithin_eq_fderiv (hs _ hx) hf, fderivWithin_eq_fderiv (hs _ hx) hg] at h
  simp only [jacobianWithin, dirDerivWithin, fderivWithin_univ, h]

/-- Two charts agree through the fold on inner cores. -/
public structure Align (e : EvalParams) (p : Pass)
    (Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ok : p.OK e
  left : Chart Y
  right : Chart Y'
  eq (b x) : x ∈ tube (3 / 5) → Y b x = Y' b (p.E x)

variable {Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3}

lemma chart_repeats (h : Chart Y) (b) : Repeats (Y b) := by
  intro n hn q
  rw [shift_asymptoticUnitVec, h.periodic_int _ hn]

/-- Chain rule on a tube of compatibility (including its boundary). -/
lemma OK.jac_tube (hp : p.OK e) {r} (hr : 0 < r)
    (hl : Chart Y) (hr' : Chart Y') (b)
    (he : ∀ q ∈ tube r, Y b q = Y' b (p.E q)) (hx : x ∈ tube r) :
    jacobianWithin univ (Y b) x = jacobianWithin univ (Y' b) (p.E x) * jacobianWithin univ p.E x := by
  have hd : DifferentiableAt 𝓡 (Y' b) (p.E x) := ((hr'.reg b).regAt univ_mem).diff
  rw [← jacobianWithin_comp hd (hp.diff x)]
  exact jac_eqOn ((hl.reg b).regAt univ_mem).diff (hd.comp x (hp.diff x)) he
    (tube_uniqueDiff hr) hx

namespace Align

variable (h : p.Align e Y Y')
include h

public lemma jac (b) (hx : x ∈ tube (3 / 5)) :
    jacobianWithin univ (Y b) x = jacobianWithin univ (Y' b) (p.E x) * jacobianWithin univ p.E x :=
  h.ok.jac_tube (by norm_num) h.left h.right b (h.eq b) hx

lemma into_image (b) (hy : y ∈ Fold.Sat p.E (tube (3 / 5))) :
    Y' b y ∈ Chart.image Y (3 / 5) := by
  obtain ⟨x, hx, he⟩ := hy
  rw [← (chart_repeats h.right b).on_same he, ← h.eq _ _ hx]
  exact Chart.mem_image _ _ hx

/-- If label fields agree through the fold, their Eulerian pushes agree
(on the nose) — check on the common image, then use support. -/
public lemma push_eq {Z : Type} [Zero Z] {f g : Bool → AsymptoticVector3 → Z}
    (rf : ∀ b i, i ∈ cInt → Function.Periodic (f b) (i • asymptoticUnitVec 2))
    (rg : ∀ b i, i ∈ cInt → Function.Periodic (g b) (i • asymptoticUnitVec 2))
    (hs : ∀ b, InTube (f b) (1 / 2))
    (hz : ∀ b y, y ∉ Fold.Sat p.E (tube (3 / 5)) → g b y = 0)
    (he : ∀ b x, x ∈ tube (3 / 5) → g b (p.E x) = f b x) :
    Chart.push Y f = Chart.push Y' g := by
  funext x
  by_cases hx : x ∈ Chart.image Y (3 / 5)
  · obtain ⟨b, q, hq, rfl⟩ := Chart.mem_image_iff.mp hx
    have k := core_load hq
    rw [h.left.push_at rf b k, h.eq b q hq,
      h.right.push_at rg b (core_load (half_core (h.ok.sat_E k))), he b q hq]
  have h0 : Chart.push Y f x = 0 := by
    by_contra hn
    obtain ⟨b, q, hq, rfl⟩ := Chart.mem_image_iff.mp (Chart.supp_push hs hn)
    exact hx (Chart.mem_image _ b (half_core hq))
  rw [h0]
  by_cases hy : x ∈ Chart.image Y' (17 / 20)
  · obtain ⟨b, q, hq, rfl⟩ := Chart.mem_image_iff.mp hy
    rw [h.right.push_at rg b hq, hz b q (mt (h.into_image b) hx)]
  exact (Chart.push_zero hy).symm

public lemma impulse (hm : s.Match p t) (hs : s.Fit e δ) (ht : t.w.OK e') :
    Chart.impulse Y s.w.N = Chart.impulse Y' t.w.N := by
  change Chart.push Y (Chart.components Y s.w.N) = Chart.push Y' (Chart.components Y' t.w.N)
  refine h.push_eq (h.left.components_periodic hs.state) (h.right.components_periodic ht)
    (fun b => Chart.supp_components (hs.supp_N b)) ?_ ?_
  · intro b y hy
    rw [Chart.components, hm.N_off b hy, Matrix.mulVec_zero]
  · intro b x hx
    rw [Chart.components, Chart.components, hm.N b hx, Matrix.mulVec_mulVec, h.jac b hx,
      Matrix.mul_inv_rev, Matrix.transpose_mul]
    rfl

end Align

end Pass

lemma State.OK.X_load {w : State} (h : w.OK e) (b) (hx : x ∈ tube (3 / 5)) :
    w.X b x ∈ tube (17 / 20) :=
  (h.X_mem b (by norm_num)).mpr (Pass.core_load hx)

public lemma Spool.Match.align {Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3}
    (hm : s.Match p t) (hp : p.OK e) (hs : s.w.OK e) (ht : t.w.OK e')
    (l : Chart Y) (r : Chart Y')
    (ha : ∀ b, ∀ q ∈ tube (17 / 20), Y' b (p.E q) = Y b q) :
    p.Align e (Chart.motion Y s.w) (Chart.motion Y' t.w) := by
  refine ⟨hp, l.motion_chart hs, r.motion_chart ht, fun b x hx => ?_⟩
  unfold Chart.motion
  rw [hm.X b hx, ha _ _ (hs.X_load b hx)]

/-! ## Matching RHS

In corresponding scenes, as long as we have matching states:
the actual physical impulses coincide (above), so physical velocity
coincides too. Pull this back to compare the vector drives in labels.
Stress in labels transforms as a covector up to an additional factor,
from differentiating tangents in the distinguished horizontal direction.
This factor is taken up by the change in weight; hence the impulse
equation itself transforms exactly as a covector. All these statements
refer to the matched core and the active set of the stress as appropriate.
-/

namespace Pass

open Chart (motion)

lemma core_buffer : tube (3 / 5) ⊆ tube (4 / 5) := tube_mono (by norm_num)

lemma core_cut : tube (3 / 5) ⊆ tube (5 / 8) := tube_mono (by norm_num)

lemma OK.E_core (h : p.OK e) (hx : x ∈ tube (3 / 5)) : p.E x ∈ tube (3 / 5) :=
  half_core (h.sat_E (core_load hx))

variable {Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3}

/-- Parent and child meeting in a pair of compatible scenes. -/
structure Contact (e e' : EvalParams) (δ : ℝ) (p : Pass)
    (Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3) (k k' : Scene) (s t : Spool) : Prop where
  pass : p.OK e
  at_label : ∀ b, ∀ x ∈ tube (17 / 20), Y' b (p.E x) = Y b x
  left : k.FitsChart e Y
  right : k'.FitsChart e' Y'
  ok : k.OK e
  ok' : k'.OK e'
  seam : s.Match p t
  fit : s.Fit e δ
  state : t.w.OK e'
  force : t.F.OK e'

lemma live {v : Force} (hv : v.OK e) {b : Bool}
    (hs : ∀ q, v.a b q ≠ 0 → v.d b q = 0) (ha : v.a b x ≠ 0) :
    (∀ᶠ q in 𝓝 x, v.d b q = 0) ∧ v.W b x ≠ 0 := by
  refine ⟨(((hv.ba b).reg.regAt univ_mem).diff.continuousAt.eventually_ne ha).mono
    (fun q => hs q), fun hz => ?_⟩
  have k := hv.guard b x
  rw [hs _ ha, hz, norm_zero, norm_zero, max_self] at k
  exact zero_ne_one k

namespace Contact

variable {k k' : Scene} (h : p.Contact e e' δ Y Y' k k' s t)
include h

lemma align : p.Align e (motion Y s.w) (motion Y' t.w) :=
  h.seam.align h.pass h.fit.state h.state h.left.1 h.right.1 h.at_label

lemma weight (b) (hx : x ∈ tube (3 / 5)) :
    t.F.a b (p.E x) = p.h * s.F.a b x := by
  rw [h.seam.carried_F, Force.carried_a, Pi.smul_apply,
    h.pass.load_at (h.fit.force.ba b).repeats (core_load hx),
    smul_eq_mul]

lemma dir (b) (hx : x ∈ tube (3 / 5)) :
    jacobianWithin univ p.E x *ᵥ s.F.W b x = p.h • t.F.W b (p.E x) := by
  rw [h.seam.carried_F, Force.carried_W, h.pass.load_at (h.fit.force.bW b).repeats (core_load hx)]
  exact h.pass.jac_transverse x (h.fit.transverse ..)

lemma tangent (b) (hx : x ∈ tube (3 / 5)) :
    Chart.tangent (motion Y s.w) s.F.W b x =
    Chart.tangent (motion Y' t.w) t.F.W b (p.E x) := by
  rw [Chart.tangent, Chart.tangent, h.align.jac b hx, ← Matrix.mulVec_mulVec, h.dir b hx,
    Matrix.mulVec_smul, Raw.dir_smul h.pass.h_pos]

lemma slope_tangent (b) (hx : x ∈ tube (1 / 2)) (hw : t.F.W b (p.E x) ≠ 0) :
    dirDerivWithin univ (s.F.W b x) (Chart.tangent (motion Y s.w) s.F.W b) x =
    p.h • dirDerivWithin univ (t.F.W b (p.E x)) (Chart.tangent (motion Y' t.w) t.F.W b) (p.E x) := by
  have he : Chart.tangent (motion Y s.w) s.F.W b =ᶠ[𝓝 x]
      Chart.tangent (motion Y' t.w) t.F.W b ∘ p.E :=
    mem_of_superset (tube_nhds (show (1 : 𝓡) / 2 < 3 / 5 by norm_num) hx)
      fun _ hq => h.tangent b hq
  have hx' := half_core hx
  have d := h.align.right.tangent_regularAt
    (tube_mono (by norm_num) (h.pass.E_core hx'))
    ((h.force.bW b).reg.regAt univ_mem) hw
  rw [← jacobianWithin_mulVec, jacobianWithin_congr he, jacobianWithin_comp d.diff (h.pass.diff x),
    ← Matrix.mulVec_mulVec, h.dir b hx', Matrix.mulVec_smul, jacobianWithin_mulVec]

variable [NearlyInternal.ColKernelTheory]

lemma stress (b) (hx : x ∈ tube (3 / 5)) (ha : s.F.a b x ≠ 0) :
    p.cov x *ᵥ k.stress s.w s.F b x =
    p.h • k'.stress t.w t.F b (p.E x) := by
  have ha' : t.F.a b (p.E x) ≠ 0 := by
    rw [h.weight b hx]
    exact mul_ne_zero h.pass.h_pos.ne' ha
  obtain ⟨ld, _⟩ := live h.fit.force (h.fit.safe b) ha
  have safe : ∀ q, t.F.a b q ≠ 0 → t.F.d b q = 0 := by
    rw [h.seam.carried_F]; exact fun q => (p.safety h.fit b q).2.2
  obtain ⟨ld', hw⟩ := live h.force safe ha'
  have hx' := h.pass.E_core hx
  rw [(h.left.story h.ok h.fit.state).stress h.fit.force b (core_buffer hx) ld,
    (h.right.story h.ok' h.state).stress h.force b (core_buffer hx') ld',
    h.slope_tangent b (h.fit.supp_a b ha) hw, h.align.jac b hx,
    Matrix.transpose_mul, Matrix.mulVec_mulVec, ← mul_assoc, h.pass.cov_right,
    one_mul, Matrix.mulVec_smul]

lemma drive (b) (hx : x ∈ tube (3 / 5)) :
    jacobianWithin univ p.E (s.w.X b x) *ᵥ k.drive s.w b x =
    k'.drive t.w b (p.E x) := by
  have hx' := h.pass.E_core hx
  apply h.right.1.mulVec_injective b (tube_mono (by norm_num) (h.state.X_load b hx'))
  have jac := h.pass.jac_tube (by norm_num) h.left.1 h.right.1 b
    (fun x hx => (h.at_label b x hx).symm) (h.fit.state.X_load b hx)
  rw [← h.seam.X b hx] at jac
  rw [Matrix.mulVec_mulVec, ← jac,
    ← (h.left.story h.ok h.fit.state).vel b _ (core_buffer hx),
    ← (h.right.story h.ok' h.state).vel b _ (core_buffer hx')]
  rw [h.align.eq b x hx, Chart.velocity, h.align.impulse h.seam h.fit h.state]
  rfl

lemma motion_eqn (b) (hx : x ∈ tube (3 / 5)) :
    jacobianWithin univ p.E (s.w.X b x) *ᵥ (k.rhs s.w s.F e).x b x =
    (k'.rhs t.w t.F e').x b (p.E x) := by
  unfold State.x Scene.rhs
  rw [h.left.gate, h.right.gate, one_smul, one_smul,
    e.one (core_cut hx), e'.one (core_cut (h.pass.E_core hx)), one_smul, one_smul]
  exact h.drive b hx

lemma impulse_eqn (b) (hx : x ∈ tube (3 / 5)) :
    p.cov x *ᵥ (k.rhs s.w s.F e).N b x =
    (k'.rhs t.w t.F e').N b (p.E x) := by
  unfold State.N Scene.rhs
  rw [h.left.gate, h.right.gate, one_smul, one_smul, h.weight b hx]
  dsimp only
  rw [Matrix.mulVec_smul, mul_comm p.h, mul_smul]
  by_cases ha : s.F.a b x = 0
  · rw [ha, zero_smul, zero_smul]
  · rw [h.stress b hx ha]

end Contact
end Pass

namespace Spool.Match

lemma weight_off_core (hm : s.Match p t) (hs : s.Fit e δ)
    (b) (hx : x ∉ Fold.Sat p.E (tube (3 / 5))) :
    t.F.a b x = 0 := by
  rw [hm.carried_F, Force.carried_a, Pi.smul_apply,
    Pass.load_zero_core (hs.supp_a b) hx, smul_zero]

end Spool.Match

/-! ## Trace tools -/

variable {T T' : Tape}

public lemma Tape.Trace.impulse {w : State} {f g : Slot → State}
    (h : T.Trace w f g) (hn : State.NIFam f T.times) (b x) :
    T.RunsWith (fun q => (f q).N b x) (fun q => (g q).N b x) :=
  (h.cell hn b x).map (.snd ..)

lemma Tape.Trace.trajectory {w : State} {f g : Slot → State}
    (h : T.Trace w f g) (hn : State.NIFam f T.times) (b x) :
    T.RunsWith (fun q => (f q).X b x) (fun q => (g q).x b x) :=
  ((Tape.RunsWith.const x).add ((h.cell hn b x).map (.fst ..))).congr
    (fun _ _ => rfl) (fun _ _ => (zero_add _).symm)

section

variable {g f g' f' : Slot → AsymptoticVector3}

lemma Pass.OK.post (hp : p.OK e) (h : T.RunsWith g f) :
    T.RunsWith (fun q => p.E (g q)) (fun q => jacobianWithin univ p.E (g q) *ᵥ f q) where
  ni := hp.good.reg.ni.comp h.ni (mapsTo_univ _ _)
  join hi := by rw [h.join hi]
  terminal ht := by rw [h.terminal ht]
  deriv {i t} hi ht := by
    rw [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
    exact ((hp.diff _).hasFDerivAt.comp_hasDerivAt t (h.deriv hi ht))

lemma Tape.RunsWith.sync (h : T.RunsWith g f) (h' : T'.RunsWith g' f')
    (he : T.n = T'.n) (hs : T.n.Small)
    (hz : g (0, 0) = g' (0, 0)) (hf : EqOn f f' T.slots) :
    EqOn g g' T.times := by
  intro q hq
  have hq' : q ∈ T'.times := by rw [times, ← he]; exact hq
  rw [(h.congr (fun _ _ => rfl) hf.symm).value hs hq,
    h'.value (he ▸ hs) hq', hz, integral_congr_length he]

end

/-! ## Picard matching -/

namespace Page.Align

variable (h : Page.Align e e' p T T')
include h

lemma slots : T.slots = T'.slots := by unfold Tape.slots; rw [h.length]
lemma times : T.times = T'.times := by unfold Tape.times; rw [h.length]

lemma parent : T.Physical e := fun _ hq =>
  let ⟨_, _, c, _⟩ := h.compat hq
  c.physical

lemma child : T'.Physical e' := fun _ hq =>
  let ⟨_, _, _, c, _⟩ := h.compat (h.slots.symm ▸ hq)
  c.physical

end Page.Align

namespace Spool

variable [NearlyInternal.ColKernelTheory] {δ' : ℝ} {u : 𝓡}
  (hm : s.Match p t) (hp : p.Along e e')
  (hl : T.OK e) (hr : T'.OK e') (ha : Page.Align e e' p T T')
  (hu : ‖u‖ ≤ 1) (hs : s.Fit e δ) (ht : t.Fit e' δ')

include hm hp hl hr ha hu hs ht

/-- Picard preservation of matching against the actual (parent) solution. -/
lemma Match.next {f : Slot → State}
    (hf : T'.ValidPath e' true f)
    (h : ∀ q ∈ T.times, (s.during T e u q).Match p ⟨f q, t.F⟩) (q) (hq : q ∈ T.times) :
    (s.during T e u q).Match p ⟨T'.step e' t.F t.w u f q, t.F⟩ := by
  let g := T.solve e s.F s.w u
  have contact (q) (hq : q ∈ T.slots) :
      ∃ Y Y', p.Contact e e' δ Y Y' (T.scene q) (T'.scene q) ⟨g q, s.F⟩ ⟨f q, t.F⟩ := by
    obtain ⟨Y, Y', a, c, r⟩ := ha.compat hq
    have hq' := ha.slots ▸ hq
    have hq₀ := T.slots_subset_times hq
    exact ⟨_, _, hp.ok, r, a, c, hl.scene hq, hr.scene hq', h q hq₀,
      hs.during hl ha.parent hu hq₀, (hf.good (T'.slots_subset_times hq')).ok, ht.force⟩

  -- Compare traces via equality at zero and of derivatives.
  have parent := hs.runSetup hl ha.parent hu
  have child := ht.runSetup hr ha.child hu
  have ni := parent.valid.ni
  have ni' := (child.valid_step hf).ni
  have T₁ := parent.trace
  have T₂ := child.step_trace hf
  refine ⟨hm.carried_F, fun b x hx => ?_, fun b x hx => ?_, fun b x hx => ?_⟩
  · have a := (T₁.impulse ni b x).map (p.cov x).mulVecLin.toContinuousLinearMap
    change T.RunsWith (fun q => p.cov x *ᵥ (g q).N b x)
      (fun q => p.cov x *ᵥ (T.slope e s.F u g q).N b x) at a
    symm
    refine a.sync (T₂.impulse ni' b (p.E x)) ha.length hl.small ?_ (fun q hq => ?_) hq
    · unfold g; rw [T₁.zero, T₂.zero]
      exact (hm.N b hx).symm
    · obtain ⟨_, _, c⟩ := contact q hq
      simp only [Tape.slope, State.N, Pi.smul_apply, Prod.smul_snd,
        Matrix.mulVec_smul, ha.gain hq.1]
      exact congrArg (_ • ·) (c.impulse_eqn b hx)
  · refine (T₂.impulse ni' b x).sync (Tape.RunsWith.const 0) rfl hr.small ?_
      (fun q _ => ?_) (ha.times ▸ hq)
    · rw [T₂.zero]; exact hm.N_off b hx
    · simp only [Tape.slope, State.N, Pi.smul_apply, Scene.rhs,
        Prod.smul_snd, hm.weight_off_core hs b hx, zero_smul, smul_zero]

  · symm
    refine (hp.ok.post (T₁.trajectory ni b x)).sync (T₂.trajectory ni' b (p.E x))
      ha.length hl.small ?_ (fun q hq => ?_) hq
    · rw [T₁.zero, T₂.zero]; exact (hm.X b hx).symm
    · obtain ⟨_, _, c⟩ := contact q hq
      simp only [Tape.slope, State.x, Pi.smul_apply, Prod.smul_fst,
        Matrix.mulVec_smul, ha.gain hq.1]
      exact congrArg (_ • ·) (c.motion_eqn b hx)

/-- Match propagates throughout the tape. -/
lemma Match.during (q) (hq : q ∈ T.times) :
    (s.during T e u q).Match p (t.during T' e' u q) := by
  -- Seed matching pair from the parent solution.
  have parent := hs.runSetup hl ha.parent hu
  have child := ht.runSetup hr ha.child hu
  have fit := fun {q} => hs.during (q := q) hl ha.parent hu
  let f q := (T.solve e s.F s.w u q).carried p
  have valid : T'.ValidPath e' true f := by
    have good {q} (hq : q ∈ T.times) := hp.carried_good (fit hq)
    refine ⟨fun {q} hq => good (q := q) (ha.times.symm ▸ hq), ?_⟩
    rw [← ha.times]
    exact parent.valid.ni.carried (fun _ hx => (fit hx).state) hp.ok

  -- Iterate on child side.
  let v (n : ℕ) := (T'.step e' t.F t.w u)^[n] f
  have inv (n) :
      T'.ValidPath e' true (v n) ∧
      ∀ q ∈ T.times, (s.during T e u q).Match p ⟨v n q, t.F⟩ := by
    induction n with
    | zero =>
      refine ⟨valid, fun _ hq => ?_⟩
      rw [hm.carried_F]; exact (fit hq).match_carried hp.ok
    | succ n ih =>
      unfold v; rw [Function.iterate_succ_apply']
      exact ⟨child.valid_step ih.1, hm.next hp hl hr ha hu hs ht ih.1 ih.2⟩

  -- Limit.
  have seam (n) := (inv n).2 q hq
  have lim (b x) : Tendsto (fun n => v n q b x) atTop (𝓝 ((t.during T' e' u q).w b x)) :=
    child.conv valid (ha.times ▸ hq) b x
  have d b x := (continuous_snd.tendsto _).comp (lim b x)
  refine ⟨hm.carried_F, fun b x hx => ?_, fun b x hx => ?_, fun b x hx => ?_⟩
  · exact tendsto_nhds_unique (d b (p.E x))
      (tendsto_const_nhds.congr (fun n => ((seam n).N b hx).symm))
  · exact tendsto_nhds_unique (d b x)
      (tendsto_const_nhds.congr (fun n => ((seam n).N_off b hx).symm))
  · have d := (continuous_fst.tendsto _).comp (lim b (p.E x))
    exact tendsto_nhds_unique (d.const_add (p.E x))
      (tendsto_const_nhds.congr (fun n => ((seam n).X b hx).symm))

public lemma Match.run :
    (s.run T e u).Match p (t.run T' e' u) := by
  rw [← s.during_end, ← t.during_end, ← ha.length]
  exact hm.during hp hl hr ha hu hs ht _ T.end_mem

end Spool

/-! ## Seam -/

public lemma Page.OK.seam [NearlyInternal.ColKernelTheory] {u : 𝓡} {δ' : ℝ} {P Q : Page}
    (h : P.OK e) (g : Q.OK e') (ha : P.Above e e' p Q) (hu : ‖u‖ ≤ 1)
    (hs : s.Fit e δ) (ht : t.Fit e' δ') (hm : (P.correct s e u).Match p t) :
    (P.latch s e u).Match p (Q.mark t e' u) ∧
      (P.latch s e u).run (P.reader.tape P.join) e u = P.mark s e u :=
  ⟨hm.run ha.along (h.ok.tape_ok ha.graft) (g.ok.tape_ok g.short) ha.align hu
    (h.correct hs hu (ha.correction h)) ht, h.latch_join hs hu ha⟩

end VorticityPreparation.LaunchDepth

end OAI.MathematicalPhysics.NavierStokes
