module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlaneDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP

/-!
# Plane profiles and lift calculus

Profiles are smooth on time × sphere (using ambient extensions),
with compact temporal support there. Lift synthesizes a smooth
solution of the wave equation. Here we give the basic calculus rules.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open HasIntegral.Extensions

open _root_.MeasureTheory Filter Topology
open scoped Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : X 4 → E} {k : ℕ∞} {z : X 4}

/-! ## Plane data -/

namespace PlaneData

lemma continuousOn (hf : PlaneData f) : ContinuousOn f (shellT 3) :=
  hf.smooth.continuousOn

lemma diff (hf : PlaneData f) (hz : z ∈ shellT 3) : DifferentiableAt ℝ f z :=
  (hf.smooth z hz).diff le_top

lemma int (hf : PlaneData f) : Integrable f (areaT 3) :=
  let ⟨_, hT⟩ := hf.supp
  integrable_areaT hf.continuousOn _ hT

lemma int_sq (hf : PlaneData f) : Integrable (fun x => ‖f x‖ ^ 2) (areaT 3) :=
  let ⟨T, hT⟩ := hf.supp
  integrable_areaT (hf.continuousOn.norm.pow 2) T fun x hx h => by rw [hT x hx h]; simp

lemma zero : PlaneData (0 : X 4 → E) :=
  ⟨fun _ _ => CAt.const _, 0, fun _ _ _ => rfl⟩

lemma add (hf : PlaneData f) (hg : PlaneData g) : PlaneData (f + g) := by
  refine ⟨fun x hx => (hf.smooth x hx).add (hg.smooth x hx), ?_⟩
  obtain ⟨T, hT⟩ := hf.supp
  obtain ⟨U, hU⟩ := hg.supp
  exact ⟨max T U, fun x hx h => by
    rw [Pi.add_apply, hT x hx (max_lt_iff.mp h).1, hU x hx (max_lt_iff.mp h).2, add_zero]⟩

lemma clm (hf : PlaneData f) (A : E →L[ℝ] F) : PlaneData (fun x => A (f x)) :=
  let ⟨T, hT⟩ := hf.supp
  ⟨fun x hx => (hf.smooth x hx).clm A, T, fun x hx h => by rw [hT x hx h, map_zero]⟩

lemma smul (hf : PlaneData f) {a : X 4 → ℝ} (ha : COn ⊤ a (shellT 3)) :
    PlaneData (fun x => a x • f x) :=
  let ⟨T, hT⟩ := hf.supp
  ⟨fun x hx => (ha x hx).smul (hf.smooth x hx), T, fun x hx h => by rw [hT x hx h, smul_zero]⟩

lemma const_smul (hf : PlaneData f) (a : ℝ) : PlaneData (a • f) :=
  hf.smul (fun _ _ => CAt.const a)

lemma neg (hf : PlaneData f) : PlaneData (-f) := by
  simpa using hf.const_smul (-1)

lemma sub (hf : PlaneData f) (hg : PlaneData g) : PlaneData (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma compact_germs (hf : PlaneData f) :
    ∃ T : ℝ, ∀ x : X 4, T < |x 0| → f =ᶠ[𝓝[shellT 3] x] 0 := by
  obtain ⟨T, hT⟩ := hf.supp
  refine ⟨T, fun x hx => ?_⟩
  have hc : ContinuousWithinAt (fun y : X 4 => |y 0|) (shellT 3) x :=
    (continuous_apply _).abs.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hc (lt_mem_nhds hx)] with y hy hyT
  exact hT y hy hyT

lemma time (hf : PlaneData f) : PlaneData (pd 0 f) := by
  obtain ⟨T, hT⟩ := hf.compact_germs
  refine ⟨fun x hx => (hf.smooth x hx).pd _ le_top, T, fun x hx h => ?_⟩
  exact (shellT_pd_congr hx (hf.diff hx) (differentiableAt_const 0) (hT x h)).trans
    (pd_const _ _)

lemma rotT (hf : PlaneData f) (i j : Fin 3) : PlaneData (rotT i j f) := by
  obtain ⟨T, hT⟩ := hf.compact_germs
  refine ⟨fun x hx => (hf.smooth x hx).rotT _ _ le_top, T, fun x hx h => ?_⟩
  rw [rotT_congr i j hx (hf.diff hx) (differentiableAt_const 0) (hT x h)]
  simp [StableAttractors.rotT, rot]

lemma rotsT (hf : PlaneData f) (w : List (Fin 3 × Fin 3)) : PlaneData (rotsT w f) := by
  induction w with
  | nil => exact hf
  | cons _ _ ih => exact ih.rotT _ _

lemma sum {ι : Type*} {s : Finset ι} {f : ι → X 4 → E} (hf : ∀ i ∈ s, PlaneData (f i)) :
    PlaneData (fun x => ∑ i ∈ s, f i x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma angLapT (hf : PlaneData f) : PlaneData (angLapT f) :=
  .const_smul (.sum fun _ _ => .sum fun _ _ => (hf.rotT _ _).rotT _ _) _

lemma translate (hf : PlaneData f) (r : ℝ) :
    PlaneData (fun x => f (X.cons (x 0 + r) (X.tail x))) := by
  obtain ⟨T, hT⟩ := hf.supp
  refine ⟨fun x hx => CAt.chain (hf.smooth _ (cons_mem_shellT.mpr hx)) ?_,
    T + |r|, fun x hx h => hT _ (cons_mem_shellT.mpr hx) ?_⟩
  · unfold CAt; fun_prop
  rw [X.cons_zero]
  exact (lt_sub_iff_add_lt.mpr h).trans_le (abs_sub_abs_le_abs_add ..)

lemma antipodal (hf : PlaneData f) :
    PlaneData (fun x => f (X.cons (x 0) (-X.tail x))) :=
  let ⟨T, hT⟩ := hf.supp
  ⟨fun x hx => CAt.chain (hf.smooth _ (cons_mem_shellT.mpr (neg_mem_shell.mpr hx)))
     (by unfold CAt; fun_prop), T, fun x hx h =>
      hT _ (cons_mem_shellT.mpr (neg_mem_shell.mpr hx)) h⟩

end PlaneData

/-! ## Plane wave operations -/

namespace PlaneWave

/-- Augmented direction. -/
def dir (y : X 4) : X 4 := X.cons 1 y.tail

/-- Sample point in synthesis. -/
def atDir (x : X 4) (w : X 3) : X 4 := X.cons (x 0 + x.tail ⬝ᵥ w) w

@[simp]
lemma atDir_mem {x : X 4} {w : X 3} : atDir x w ∈ shellT 3 ↔ w ∈ shell 3 :=
  cons_mem_shellT

lemma atDir_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (Function.uncurry atDir) := by
  unfold Function.uncurry atDir; fun_prop

/-- Effect of a spacetime derivative on a plane profile. -/
def next (i : Fin 4) (f : X 4 → E) : X 4 → E :=
  fun y => dir y i • pd 0 f y

@[simp]
lemma next_zero (f : X 4 → E) : next 0 f = pd 0 f := by funext; simp [next, dir]

lemma pd_dir (i : Fin 4) (x : X 4) : pd 0 (fun y => dir y i) x = 0 := by
  rw [← X.cons_tail x, ← deriv_time (by unfold dir; fun_prop)]
  simp [dir]

lemma pd_next (i : Fin 4) (hf : CAt 2 f z) :
    pd 0 (next i f) z = dir z i • pd 0 (pd 0 f) z := by
  unfold next
  rw [pd_smul _ (by unfold dir; fun_prop) (hf.pd _ le_rfl).diff1, pd_dir,
    zero_smul, zero_add]

lemma pd_atDir (i : Fin 4) (x : X 4) (w : X 3) :
    pd i (fun y => atDir y w) x = dir (atDir x w) i • axis (X 4) 0 := by
  have h (y : X 4) : atDir y w = X.cons (y ⬝ᵥ X.cons 1 w) w := by
    have e := X.dot_cons (y 0) 1 y.tail w
    rw [X.cons_tail, mul_one] at e
    rw [e]; rfl
  simp only [h, pd, dir, X.tail_cons, X.axis_zero]
  rw [X.fderiv_cons (by fun_prop) (differentiableAt_const w),
    fderiv_dot (f := fun y => y) differentiableAt_id (differentiableAt_const _)]
  apply X.ext_tail <;> simp

lemma pd_atDir_comp (i : Fin 4) {x : X 4} {w : X 3} (hf : DifferentiableAt ℝ f (atDir x w)) :
    pd i (fun y => f (atDir y w)) x = next i f (atDir x w) := by
  rw [pd_chain i (f := fun y => atDir y w) hf (by unfold atDir; fun_prop),
    pd_atDir, map_smul]
  rfl

omit [NormedSpace ℝ E] in
lemma continuousOn_atDir (hf : ContinuousOn f (shellT 3)) (x : X 4) :
    ContinuousOn (fun w => f (atDir x w)) (shell 3) :=
  hf.comp' (by unfold atDir; fun_prop) (fun _ hw => atDir_mem.mpr hw)

end PlaneWave

open PlaneWave

lemma PlaneData.next (hf : PlaneData f) (i : Fin 4) : PlaneData (next i f) :=
  hf.time.smul fun x _ => by unfold dir CAt; fun_prop

lemma has_planeLift (hf : COn 1 f (shellT 3)) (x : X 4) :
    HasIntegral (area 3) (fun w => (2 * π)⁻¹ • pd 0 f (atDir x w)) (planeLift f x) :=
  (integrable_area (continuousOn_atDir
    (hf.pd 0 (l := 0) le_rfl).continuousOn x)).hasIntegral.smul _

lemma planeLift_eq (x : X 4) :
    planeLift f x = ∫ w, (2 * π)⁻¹ • pd 0 f (atDir x w) ∂area 3 := by rw [integral_smul]; rfl

lemma planeLift_congr (hf : COn 1 f (shellT 3))
    (hg : COn 1 g (shellT 3))
    (he : Set.EqOn f g (shellT 3)) : planeLift f = planeLift g := by
  funext x
  rw [planeLift_eq, planeLift_eq]
  refine integral_congr_ae ((ae_area 3).mono fun w hw => ?_)
  dsimp only
  have h : atDir x w ∈ shellT 3 := atDir_mem.mpr hw
  rw [shellT_pd_congr h (hf _ h).diff1 (hg _ h).diff1 he.eventuallyEq_nhdsWithin]

lemma planeLift_add (hf : COn 1 f (shellT 3)) (hg : COn 1 g (shellT 3)) :
    planeLift (f+g) = planeLift f + planeLift g := by
  funext x
  rw [planeLift_eq]
  refine HasIntegral.eq (((has_planeLift hf x).add (has_planeLift hg x)).congr ?_)
  filter_upwards [ae_area 3] with w hw
  have h : atDir x w ∈ shellT 3 := atDir_mem.mpr hw
  rw [← smul_add, ← pd_add _ (hf _ h).diff1 (hg _ h).diff1]
  rfl

lemma planeLift_time (r : ℝ) (hf : COn 1 f (shellT 3)) (x : X 4) :
    planeLift (fun y => f (X.cons (y 0 + r) y.tail)) x =
      planeLift f (X.cons (x 0 + r) x.tail) := by
  rw [planeLift_eq, planeLift_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_area 3] with w hw
  congr 1
  have h (t) := (hf (X.cons t w) (cons_mem_shellT.mpr hw)).diff1
  simp only [atDir, X.cons_zero, X.tail_cons, add_right_comm (x 0) r]
  rw [← deriv_time, ← deriv_time (h _)]
  · simp only [X.cons_zero, X.tail_cons]
    exact deriv_comp_add_const (fun t => f (X.cons t w)) _ _
  · apply DifferentiableAt.comp
    · simpa using h _
    · fun_prop

lemma planeLift_vanish (x : X 4)
    (h : ∀ w ∈ shell 3, pd 0 f (atDir x w) = 0) : planeLift f x = 0 := by
  rw [planeLift_eq]
  refine HasIntegral.eq (.congr .zero ?_)
  filter_upwards [ae_area 3] with w hw
  rw [h w hw, smul_zero]

lemma PlaneData.support_lift (hf : PlaneData f) :
    ∃ T : ℝ, ∀ x : X 4, T + len x.tail < |x 0| → planeLift f x = 0 := by
  obtain ⟨T, hT⟩ := hf.time.supp
  refine ⟨T, fun x h => planeLift_vanish x fun w hw => hT _ (atDir_mem.mpr hw) ?_⟩
  have h₂ := abs_dot_le x.tail w
  rw [len_of_mem_shell hw, mul_one] at h₂
  rw [atDir, X.cons_zero]
  exact (lt_sub_iff_add_lt.mpr ((add_le_add_right h₂ T).trans_lt h)).trans_le
    (abs_sub_abs_le_abs_add ..)

variable [CompleteSpace E]

lemma planeLift_clm [CompleteSpace F] (A : E →L[ℝ] F)
    (hf : COn 1 f (shellT 3)) (x : X 4) :
    planeLift (fun y => A (f y)) x = A (planeLift f x) := by
  rw [planeLift_eq]
  refine HasIntegral.eq (((has_planeLift hf x).clm A).congr ?_)
  filter_upwards [ae_area 3] with w hw
  rw [map_smul, pd_clm _ _ (hf _ (atDir_mem.mpr hw)).diff1]

lemma planeLift_smul (hf : COn 1 f (shellT 3)) (a : ℝ) :
    planeLift (a • f) = a • planeLift f := by
  funext x
  exact planeLift_clm (a • ContinuousLinearMap.id ℝ E) hf x

private lemma lift_intJet (hf : COn (k+1) f (shellT 3)) (x : X 4) :
    IntJet k (area 3) (fun x w => (2 * π)⁻¹ • pd 0 f (atDir x w)) x :=
  intJet_area fun w hw =>
    (CAt.const _).smul (((hf _ (atDir_mem.mpr hw)).pd _ le_rfl).chain
      (f := Function.uncurry atDir) (x := (x, w)) atDir_smooth.contDiffAt)

lemma smooth_planeLift (hf : COn (k+1) f (shellT 3)) :
    ContDiff ℝ k (planeLift f) := by
  rw [funext planeLift_eq]
  exact contDiff_iff_contDiffAt.mpr fun x => (lift_intJet hf x).reg

lemma pd_planeLift (i : Fin 4) (hf : COn 2 f (shellT 3)) :
    pd i (planeLift f) = planeLift (PlaneWave.next i f) := by
  funext x
  rw [planeLift_eq, funext planeLift_eq]
  refine (HasIntegral.eq (((lift_intJet hf x).has_pd le_rfl i).congr ?_)).symm
  filter_upwards [ae_area 3] with w hw
  have h := hf (atDir x w) (atDir_mem.mpr hw)
  have hd := (h.pd 0 le_rfl).diff1
  rw [pd_smul _ (f := fun z => pd 0 f (atDir z w)) (differentiableAt_const _)
    (hd.comp x (f := fun x => atDir x w) (by unfold atDir; fun_prop)),
    pd_const, zero_smul, zero_add, pd_atDir_comp _ hd, pd_next _ h]
  rfl

lemma rotT_planeLift (i j : Fin 3) (hf : COn 2 f (shellT 3)) :
    rotT i j (planeLift f) = planeLift (rotT i j f) := by
  funext x
  have e (t : ℝ) : planeLift f (axisTurn i.succ j.succ t x) =
      (2 * π)⁻¹ • ∫ w, pd 0 f (axisTurn i.succ j.succ t (atDir x w)) ∂area 3 := by
    unfold planeLift
    rw [← integral_axisTurn i j t]
    simp only [axisTurn_succ, X.cons_zero, X.tail_cons, dot_axisTurn, atDir]
  have h₁ : IntJet 1 (area 3) (fun t w =>
      pd 0 f (axisTurn i.succ j.succ t (atDir x w))) 0 := by
    refine intJet_area fun w hw => CAt.chain ?_ ?_
    · rw [axisTurn_zero]
      exact (hf _ (atDir_mem.mpr hw)).pd 0 le_rfl
    · refine CAt.chain (f := fun p : ℝ × X 3 => (p.1, atDir x p.2))
        (contDiff_axisTurn _ _).contDiffAt ?_
      unfold CAt atDir; fun_prop
  have e' := h₁.fderiv_apply le_rfl 1
  simp only [fderiv_apply_one_eq_deriv] at e'
  have hd : DifferentiableAt ℝ (planeLift f) x :=
    CAt.diff1 (smooth_planeLift hf).contDiffAt
  rw [rotT, ← deriv_axisTurn_zero i.succ j.succ hd, funext e]
  refine Eq.trans (deriv_const_smul (2 * π)⁻¹ h₁.reg.diff1) ?_
  rw [e', planeLift]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_area 3] with w hw
  have hw' := hf (atDir x w) (atDir_mem.mpr hw)
  rw [deriv_axisTurn_zero _ _ (hw'.pd 0 le_rfl).diff1]
  exact (pd_rotT _ _ hw').symm

lemma PlaneData.lift_smooth (hf : PlaneData f) : ContDiff ℝ (⊤ : ℕ∞) (planeLift f) :=
  smooth_planeLift hf.smooth

omit [CompleteSpace E] in
lemma planeLift_sum {ι : Type*} {s : Finset ι} {f : ι → X 4 → E}
    (hf : ∀ i ∈ s, PlaneData (f i)) :
    planeLift (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, planeLift (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    funext x
    simp [planeLift]
  | @insert i s hi ih =>
    have hf' := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [← ih hf']
    exact planeLift_add ((hf _ (Finset.mem_insert_self ..)).smooth.lower le_top)
      ((PlaneData.sum hf').smooth.lower le_top)

/-- The synthesized field solves the flat wave equation. -/
lemma wave_planeLift (hf : PlaneData f) :
    pd 0 (pd 0 (planeLift f)) = ∑ i : Fin 3, pd i.succ (pd i.succ (planeLift f)) := by
  have e (i : Fin 4) :
      pd i (pd i (planeLift f)) = planeLift (PlaneWave.next i (PlaneWave.next i f)) := by
    rw [pd_planeLift _ (hf.smooth.lower le_top)]
    exact pd_planeLift _ ((hf.next i).smooth.lower le_top)
  have hp : ∀ i ∈ Finset.univ, PlaneData (PlaneWave.next (Fin.succ i) (PlaneWave.next i.succ f)) :=
    fun i _ => (hf.next _).next _
  simp only [e]
  rw [next_zero, next_zero, ← planeLift_sum hp]
  refine planeLift_congr (hf.time.time.smooth.lower le_top)
    ((PlaneData.sum hp).smooth.lower le_top) ?_
  intro y hy
  have e' (i : Fin 3) :
      PlaneWave.next i.succ (PlaneWave.next i.succ f) y =
        (y.tail i)^2 • pd 0 (pd 0 f) y := by
    change dir .. • pd 0 (PlaneWave.next _ f) y = _
    rw [pd_next _ ((hf.smooth _ hy).lower le_top), dir, X.cons_succ, smul_smul, ← sq]
  simp only [e', ← Finset.sum_smul, ← len_sq]
  rw [len_of_mem_shell hy, one_pow, one_smul]

/-! ## Radial slice -/

@[fun_prop]
lemma contDiff_scaleTail {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × X (d+1) => scaleTail p.1 p.2) := by
  unfold scaleTail; fun_prop

/-- Lift restricted to one radius; again a profile. -/
def PlaneWave.slice (r : ℝ) (f : X 4 → E) : X 4 → E :=
  fun x => planeLift f (scaleTail r x)

lemma PlaneData.slice_smooth (hf : PlaneData f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × X 4 => slice p.1 f p.2) :=
  hf.lift_smooth.comp contDiff_scaleTail

lemma PlaneData.slice (hf : PlaneData f) (r : ℝ) : PlaneData (slice r f) := by
  obtain ⟨T, hT⟩ := hf.support_lift
  refine ⟨fun x _ => ?_, T + |r|, fun x hx h => hT _ ?_⟩
  · exact (hf.slice_smooth.comp (contDiff_const (c := r) |>.prodMk contDiff_id)).contDiffAt
  · simpa only [scaleTail_tail, len_smul, len_of_mem_shell hx, mul_one, scaleTail_head]

lemma PlaneData.err (hf : PlaneData f) (r : ℝ) : PlaneData (planeErr r f) := by
  have h : PlaneData (fun x => f (X.cons (x 0 - r) (-x.tail))) := by
    simpa only [X.cons_zero, X.tail_cons, sub_eq_add_neg] using hf.antipodal.translate (-r)
  exact (((hf.slice r).const_smul r).sub (hf.translate r)).add h

/-! ## Time primitives -/

omit [CompleteSpace E]

lemma pd_angLapT {d : ℕ} {f : X (d+1) → E} {x : X (d+1)}
    (hf : CAt 3 f x) :
    pd 0 (angLapT f) x = angLapT (pd 0 f) x := by
  have h (i j) : CAt 2 (rotT i j f) x := hf.rotT i j le_rfl
  have h₂ (i j) := ((h i j).rotT i j le_rfl).diff1
  unfold angLapT
  have h₃ (i) : DifferentiableAt ℝ (fun y => ∑ j, rotT i j (rotT i j f) y) x :=
    .fun_sum fun j _ => h₂ i j
  rw [pd_smul _ (differentiableAt_const _) (.fun_sum fun i _ => h₃ i), pd_const,
    zero_smul, zero_add, pd_sum _ (fun i _ => h₃ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum _ (fun j _ => h₂ i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_rotT i j (h i j)]
  apply rot_local
  exact (hf.ev (by decide)).mono fun y hy => pd_rotT i j (hy.lower (by decide))

lemma angLapT_const_smul {d : ℕ} {f : X (d+1) → E} {x : X (d+1)}
    (a : ℝ) (hf : CAt 2 f x) :
    angLapT (fun y => a • f y) x = a • angLapT f x := by
  obtain ⟨t, x, rfl⟩ : ∃ t y, X.cons t y = x := ⟨_, _, X.cons_tail x⟩
  rw [← angLap_slice (f := fun y => a • f y) ((CAt.const _).smul hf), ← angLap_slice hf]
  exact angLap_const_smul a hf.slice

lemma PlaneData.primitive_lap {c : ℝ} (hf : PlaneData f) (hg : PlaneData g)
    (he : ∀ x ∈ shellT 3, pd 0 g x = c • f x) (hz : z ∈ shellT 3) :
    pd 0 (StableAttractors.angLapT g) z = c • StableAttractors.angLapT f z := by
  rw [pd_angLapT ((hg.smooth _ hz).lower le_top),
    ← angLapT_const_smul c ((hf.smooth _ hz).lower le_top)]
  exact angLapT_congr hz ((hg.time.smooth _ hz).lower le_top)
    (((hf.const_smul c).smooth _ hz).lower le_top)
    (Set.EqOn.eventuallyEq_nhdsWithin (fun y hy => he y hy))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
