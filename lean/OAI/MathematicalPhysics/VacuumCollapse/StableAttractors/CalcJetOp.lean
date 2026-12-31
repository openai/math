module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Natural smooth functions of finite jets

If a field operation has order `n` on fields with values in an open `U`,
we use one fixed smooth representative `lift` on the *whole* open set of
tapes (`n`-jets with all symmetry conditions forgotten). This stronger
than necessary formulation has several conveniences, e.g. coefficients
of the linearization can simply use the Fréchet derivative.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology
open scoped Accelerate FastAdditive

variable {E F G H ι σ : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {U : Set F} {m n : ℕ} {k : ℕ∞}
  {P : (E → F) → E → G} {Q : (E → F) → E → H}
  {f : E → F} {x : E} {j : Tape ι F n}

/-- Smooth field operation of order ≤`n` over an open `U`. Autonomous
(no explicit dependence on position). -/
structure IsJetOp (n : ℕ) (U : Set F) (P : (E → F) → E → G) : Prop where
  isOpen : IsOpen U
  exists_lift : ∃ L : Tape ι F n → G, (∀ j, j.value ∈ U → CAt ⊤ L j) ∧
    (∀ f x, CAt n f x → f x ∈ U → L (tape n f x) = P f x)

namespace IsJetOp

/-- One fixed smooth representative on tapes (not assumed unique off symmetric jets). -/
def lift (h : IsJetOp n U P) : Tape ι F n → G :=
  h.exists_lift.choose

theorem reg (h : IsJetOp n U P) (hj : j.value ∈ U) :
    CAt ⊤ h.lift j :=
  h.exists_lift.choose_spec.1 j hj

theorem lift_tape (h : IsJetOp n U P) (hf : CAt n f x) (hx : f x ∈ U) :
    h.lift (tape n f x) = P f x :=
  h.exists_lift.choose_spec.2 f x hf hx

theorem eventually_lift_tape (h : IsJetOp n U P) (hf : CAt n f x) (hx : f x ∈ U) :
    h.lift ∘ tape n f =ᶠ[𝓝 x] P f := by
  filter_upwards [hf.ev_nat, hf.continuousAt (h.isOpen.mem_nhds hx)] with y hf' hx'
  exact h.lift_tape hf' hx'

theorem cAt (h : IsJetOp n U P) (hf : CAt (k + n) f x) (hx : f x ∈ U) :
    CAt k (P f) x := by
  have hL : CAt ⊤ h.lift (tape n f x) := h.reg hx
  exact ((hL.lower le_top).comp x (hf.tape n le_rfl)).congr_of_eventuallyEq
    (h.eventually_lift_tape (hf.lower le_add_self) hx).symm

theorem atom (ho : IsOpen U) (L : F → G) (hL : COn ⊤ L U) :
    IsJetOp n U (fun (f : E → F) x => L (f x)) :=
  ⟨ho, fun j => L j.value, fun j hj => (hL _ hj).chain (Tape.cAt_value j),
    fun _ _ _ _ => rfl⟩

theorem field (ho : IsOpen U) : IsJetOp n U (fun f : E → F => f) :=
  atom ho id (fun _ _ => contDiffAt_id)

theorem up (h : IsJetOp m U P) (le : m ≤ n) : IsJetOp n U P :=
  ⟨h.isOpen, fun j => h.lift (j.trunc le),
    fun j hj => (h.reg (j := j.trunc le) hj).chain (Tape.cAt_trunc j le),
    fun _ _ hf hx => h.lift_tape (hf.lower (Nat.cast_le.mpr le)) hx⟩

theorem post (h : IsJetOp n U P) (L : G → H) (hL : ∀ y, CAt ⊤ L y) :
    IsJetOp n U (fun f x => L (P f x)) :=
  ⟨h.isOpen, L ∘ h.lift, fun _ hj => (hL _).chain (h.reg hj),
    fun _ _ hf hx => congrArg L (h.lift_tape hf hx)⟩

theorem postField (h : IsJetOp n U P) (L : F × G → H)
    (hL : ∀ y, y.1 ∈ U → CAt ⊤ L y) :
    IsJetOp n U (fun f x => L (f x, P f x)) := by
  refine ⟨h.isOpen, fun j => L (j.value, h.lift j), fun j hj => ?_, fun f x hf hx => ?_⟩
  · exact (hL (_, _) hj).comp j ((Tape.cAt_value j).prodMk (h.reg hj))
  · exact congrArg (fun y => L (f x, y)) (h.lift_tape hf hx)

theorem pair (h : IsJetOp n U P) (e : IsJetOp n U Q) :
    IsJetOp n U (fun f x => (P f x, Q f x)) :=
  ⟨h.isOpen, fun j => (h.lift j, e.lift j), fun _ hj => (h.reg hj).prodMk (e.reg hj),
    fun _ _ hf hx => Prod.ext (h.lift_tape hf hx) (e.lift_tape hf hx)⟩

theorem pi [Fintype σ] (ho : IsOpen U) {L : (E → F) → E → σ → G}
    (h : ∀ i, IsJetOp n U (fun f x => L f x i)) :
    IsJetOp n U L :=
  ⟨ho, fun j i => (h i).lift j, fun _ hj => CAt.pi_iff.mpr fun i => (h i).reg hj,
    fun _ _ hf hx => funext fun i => (h i).lift_tape hf hx⟩

theorem pd (h : IsJetOp n U P) (i : ι) :
    IsJetOp (n+1) U (fun f => pd i (P f)) := by
  have le := Nat.le_succ n
  refine ⟨h.isOpen, fun j => fderiv ℝ h.lift (j.trunc le) (j.slice i), ?_, ?_⟩
  · intro j hj
    have hL := h.reg (j := j.trunc le) hj
    exact ((hL.fderiv_c le_top).chain (Tape.cAt_trunc j le)).clm_apply
      (Tape.cAt_slice j i)
  · intro f x hf hx
    have hL := h.reg (j := tape n f x) hx
    have hT : CAt 1 (tape n f) x := hf.tape n (by simp [add_comm])
    refine Eq.trans ?_ (pd_congr i (h.eventually_lift_tape (hf.lower (Nat.cast_le.mpr le)) hx))
    dsimp only
    rw [trunc_tape, ← pd_tape hf]
    exact (pd_chain i (hL.diff le_top) hT.diff1).symm

theorem grad (h : IsJetOp n U P) :
    IsJetOp (n+1) U (fun f x (i : ι) => StableAttractors.pd i (P f) x) :=
  pi h.isOpen (fun i => h.pd i)

end IsJetOp

/-! ## Families

Differentiating the tape in a family of fields (parameter in `H`) gives
the tape of the variation, so differentiating `P` gives the linearization
via `lift`.
-/

section Family
variable [Axes H σ] {s : H} {g : H → E → F}

omit [Fintype ι] in
theorem pd_pds_family (w : List ι) (i : σ)
    (hg : CAt (↑(w.length+1)) (Function.uncurry g) (s, x)) :
    pd i (fun t => pds w (g t) x) s = pds w (fun y => pd i (fun t => g t y) s) x :=
  (pds_mixed hg [i] w (by simp [add_comm])).symm

omit [Axes H σ] in
private theorem tape_family_diff (hg : CAt (↑(n+1)) (Function.uncurry g) (s, x)) :
    DifferentiableAt ℝ (fun t => tape n (g t) x) s :=
  (hg.tape_joint (l := 1) n (by simp [add_comm])).left.diff1

theorem pd_tape_family (i : σ) (hg : CAt (↑(n+1)) (Function.uncurry g) (s, x)) :
    pd i (fun t => tape n (g t) x) s = tape n (fun y => pd i (fun t => g t y) s) x := by
  funext w
  rw [← pd_apply i (tape_family_diff hg)]
  exact pd_pds_family w i (hg.lower (Nat.cast_le.mpr (Nat.succ_le_succ w.property)))

omit [Axes H σ] in
theorem IsJetOp.eventually_lift_family (h : IsJetOp n U P)
    (hg : CAt n (Function.uncurry g) (s, x)) (hx : g s x ∈ U) :
    (fun z : H × E => h.lift (tape n (g z.1) z.2)) =ᶠ[𝓝 (s, x)] fun z => P (g z.1) z.2 := by
  filter_upwards [hg.ev_nat, hg.continuousAt (h.isOpen.mem_nhds hx)] with z hz hx'
  exact h.lift_tape hz.right hx'

omit [Axes H σ] in
theorem IsJetOp.cAt_family (h : IsJetOp n U P)
    (hg : CAt (k+n) (Function.uncurry g) (s, x)) (hx : g s x ∈ U) :
    CAt k (fun z : H × E => P (g z.1) z.2) (s, x) := by
  have hL : CAt k h.lift (tape n (g s) x) := (h.reg (j := tape n (g s) x) hx).lower le_top
  exact (CAt.chain (f := fun z : H × E => tape n (g z.1) z.2) hL
    (hg.tape_joint n le_rfl)).congr
    (h.eventually_lift_family (hg.lower le_add_self) hx).symm

theorem IsJetOp.pd_family (h : IsJetOp n U P) (i : σ)
    (hg : CAt (↑(n+1)) (Function.uncurry g) (s, x)) (hx : g s x ∈ U) :
    StableAttractors.pd i (fun t => P (g t) x) s =
      fderiv ℝ h.lift (tape n (g s) x) (tape n (fun y => StableAttractors.pd i (fun t => g t y) s) x) := by
  have ht : Tendsto (fun t => (t, x)) (𝓝 s) (𝓝 (s, x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have eq := (h.eventually_lift_family (hg.lower (by simp)) hx).symm.comp_tendsto ht
  refine (pd_congr i eq).trans ?_
  rw [← pd_tape_family i hg]
  exact pd_chain (f := fun t => tape n (g t) x) i
    ((h.reg (j := tape n (g s) x) hx).diff le_top) (tape_family_diff hg)

end Family

omit [Fintype ι] in
theorem tape_smul (t : ℝ) (hf : CAt n f x) :
    tape n (fun y => t • f y) x = t • tape n f x :=
  tape_clm (t • ContinuousLinearMap.id ℝ F) hf

/-- Derivative along an affine variation; no extra regularity needed. -/
theorem IsJetOp.hasDeriv (h : IsJetOp n U P) (hf : CAt n f x) (hx : f x ∈ U)
    {g : E → F} (hg : CAt n g x) :
    HasDerivAt (fun t : ℝ => P (f + t • g) x)
      (fderiv ℝ h.lift (tape n f x) (tape n g x)) 0 := by
  have d := ((h.reg (j := tape n f x) hx).diff le_top).hasFDerivAt.hasLineDerivAt (tape n g x)
  have c : ContinuousAt (fun t : ℝ => f x + t • g x) 0 := by fun_prop
  refine HasDerivAt.congr_of_eventuallyEq d ?_
  filter_upwards [c (h.isOpen.mem_nhds (by simpa using hx))] with t ht
  have tg : CAt n (fun y => t • g y) x := contDiffAt_const.smul hg
  refine (h.lift_tape (hf.add tg) ht).symm.trans ?_
  rw [tape_add hf tg, tape_smul t hg]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
