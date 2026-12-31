module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Apparatus for chart construction

Some matrix and vector pointwise estimates and helpers.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

namespace Vec

variable {m n : ℕ}

lemma size (x : V n) :
    ‖x‖ ≤ rad x ∧ rad x ≤ √(n:ℝ) * ‖x‖ :=
  ⟨norm_le_rad x, rad_le x⟩

lemma time_space (z : V (n+1)) : ‖z‖ = max ‖z 0‖ ‖sp z‖ := by
  simpa using norm_tx (z 0) (sp z)

lemma form (G : Mat n n) (x y : V n) :
    bil G x y = x ⬝ᵥ (G *ᵥ y) := rfl

lemma mx (x y : ℝ) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left .., le_max_right .., max_choice ..⟩

lemma mn (x y : ℝ) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left .., min_le_right .., min_choice ..⟩

end Vec
end

meta section
namespace Vec

open Lean Meta Elab Tactic

def rule (x : Expr) : MetaM Expr := do
  let x := x.consumeMData.headBeta
  match_expr x with
  | Max.max _ _ x y => mkAppM ``mx #[x,y]
  | Min.min _ _ x y => mkAppM ``mn #[x,y]
  | rad _ v => mkAppM ``size #[v]
  | dotProduct _ _ _ _ _ u v => mkAppM ``norm_dotProduct_le #[u,v]
  | bil _ g u v => mkAppM ``form #[g,u,v]
  | Norm.norm _ _ y =>
    match_expr y.consumeMData.headBeta with
    | sp _ z => mkAppM ``time_space #[z]
    | tx _ t z => mkAppM ``norm_tx #[t,z]
    | Matrix.transpose _ _ _ g => mkAppM ``Matrix.norm_transpose #[g]
    | Matrix.mulVec _ _ _ _ _ g u => mkAppM ``norm_mulVec_le #[g,u]
    | HMul.hMul _ _ _ _ g h => mkAppM ``norm_mat_mul_le #[g,h]
    | _ => failure
  | _ => failure

def hook (reverse : Bool) : Grow.Hook := fun x => do
  if let some p ← observing? (withReducible (rule x)) then return #[p]
  (← Grow.vecHookWith reverse x).filterMapM fun p => do
    if let .forallE _ d _ .instImplicit ← inferType p then
      if let .some inst ← trySynthInstance d then return some (mkApp p inst)
      else return none
    return some p

/-- Like `vgrow`, also handles radii and some matrix operations. -/
scoped elab &"rigrow" "[" hs:term,* "]" : tactic => Grow.evalVec (hook false) hs.getElems

scoped elab &"rigrow!" "[" hs:term,* "]" : tactic => Grow.evalVec (hook true) hs.getElems

/-- Like `pjet` (Pulse.Eye), with growth rules as in rigrow. -/
scoped elab &"rijet" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `rijet fun target _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    JGrow.prove (← instantiateMVars target) (← hints.mapM instantiateMVars) PJ.ops (hook false)

end Vec
end

noncomputable section
open scoped SmoothBranching.Ultra.Grow Vec

example {m n : ℕ} (E : Hy (Mat n m)) (x : Hy (V m)) :
    bil (Eᵀ * E) x x ≲ ‖E‖ ^ 2 * rad x ^ 2 := by rigrow []

/-! ## Bounded invertible matrices -/

variable {m n : ℕ} {β : Budget} {a : Hy ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}

lemma matrix_jet {p : Hy (E → Mat m n)}
    (h : ∀ i j, AllJetAt β a (fun y => p y i j) x) :
    AllJetAt β a p x :=
  have j : AllJetAt β a (fun y i j => p y i j) x := .pi fun i => .pi (h i)
  j.map (ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

lemma matrix_bound {M : Hy (Mat m n)} (h : ∀ i j, M i j ≲[β] a) :
    ‖M‖ ≲[β] a :=
  (matrix_jet (p := fun _ : ℝ => M) (x := 0)
    (fun i j => AllJetAt.const (by ugrow [h i j]))).val

structure Sound (β : Budget) (M : Hy (Mat n n)) : Prop where
  bound : ‖M‖ ≲[β] 1
  det : M.det ≐[β] 1

variable {M N : Hy (Mat n n)}

lemma det_bound (h : ‖M‖ ≲[β] 1) : M.det ≲[β] 1 := by
  have v := (jet_det (AllJetAt.const (x := (0 : Hy ℝ)) h)).val
  simp only [one_pow] at v
  ugrow [v]

namespace Sound

variable (h : Sound β M)
include h

lemma ne : Ev (M.det ≠ 0) := by ugrow [h.det]

lemma unit : Ev (IsUnit M.det) := h.ne.mono isUnit_iff_ne_zero.mpr

lemma inv_bound : ‖M⁻¹‖ ≲[β] 1 := by
  have e : ‖M.adjugate‖ ≲[β] 1 := by
    refine matrix_bound fun i j => ?_
    simp only [adjugate_apply]
    refine det_bound (matrix_bound fun k l => ?_)
    simp only [updateRow_apply]
    split
    · ugrow []
    · ugrow [h.bound, show Ev (‖M k l‖ ≤ ‖M‖) from .of_forall (norm_entry_le_entrywise_sup_norm _)]
  simp only [inv_def,Ring.inverse_eq_inv]
  rigrow [e,h.det]

lemma inv : Sound β M⁻¹ := by
  refine ⟨h.inv_bound,?_⟩
  simp only [det_nonsing_inv,Ring.inverse_eq_inv]
  ugrow [h.det]

lemma mul (g : Sound β N) : Sound β (M * N) := by
  refine ⟨by rigrow [h.bound,g.bound],?_⟩
  simp only [det_mul]
  ugrow [h.det,g.det]

lemma trans : Sound β Mᵀ :=
  ⟨by rigrow [h.bound], by simpa only [det_transpose] using h.det⟩

lemma apply (u : Hy (V n)) : ‖M *ᵥ u‖ ≐[β] ‖u‖ := by
  have e : Ev (M⁻¹ *ᵥ M *ᵥ u = u) :=
    h.unit.mono fun h => by rw [mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]
  rigrow [e,h.bound,h.inv_bound]

lemma mono {β' : Budget} (g : β ≤ β') : Sound β' M :=
  ⟨by ugrow [h.bound,g], by ugrow [h.det,g]⟩

omit h

lemma one : Sound β (1 : Hy (Mat n n)) := ⟨by ugrow [], by simp only [det_one]; ugrow []⟩

lemma of_lower (b : ‖M‖ ≲[β] 1) (l : ∀ v : Hy (V n), ‖v‖ ≲[β] ‖M *ᵥ v‖) :
    Sound β M := by
  have ne : Ev (M.det ≠ 0) := by
    apply ev_not.mpr
    intro e
    obtain ⟨v,v₁⟩ := ev_exists.mp (e.mono exists_mulVec_eq_zero_iff.mpr)
    rigrow [v₁.left,v₁.right,l v]
  have i : ‖M⁻¹‖ ≲[β] 1 := by
    refine matrix_bound fun k j => ?_
    have e : Ev (M *ᵥ M⁻¹.col j = Pi.single j 1) :=
      ne.mono fun h => by
        rw [← mulVec_single_one,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]
    change M⁻¹.col j k ≲[β] 1
    rigrow [e,l (M⁻¹.col j),show Ev (‖M⁻¹.col j k‖ ≤ ‖M⁻¹.col j‖) from
      .of_forall (norm_le_pi_norm ..)]
  have di := det_bound i
  simp only [det_nonsing_inv,Ring.inverse_eq_inv] at di
  exact ⟨b,by ugrow [det_bound b,ne,di]⟩

include h

lemma perturb (g : ‖N-M‖ ≺[β] 1) : Sound β N := by
  refine of_lower (by rigrow! [h.bound,g]) fun v => ?_
  rigrow! [g,h.apply v,show Ev ((N-M) *ᵥ v = N *ᵥ v - M *ᵥ v) from .of_forall (sub_mulVec ..)]

end Sound

lemma inverse_jet {p : Hy (E → Mat n n)} (h : AllJetAt β 1 p x)
    (g : Sound β (p x)) : AllJetAt β 1 (fun y => (p y)⁻¹) x := by
  simpa only [inv_one] using jet_minv h g.ne (by simpa only [inv_one] using g.inv_bound)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
