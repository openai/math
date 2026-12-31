module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPullPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Reflection operators

Properties on states, phases, and tensor waves. A reflection
operator factors into a smooth matrix and the pure pullback. It
has finite spectral shift and acts on both lanes to all orders. It
is not itself rough in the commutator sense.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Ultra Micro Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I] [Swap I]

/-- Properties of a reflection action. -/
structure MirrorAction (d : ℕ)
    (M : Reflection → S3 → Matrix I I ℂ) (R : Reflection → COp I I) : Prop where
  fiber_inv (r : Reflection) (q : S3) : M r q * M r (r.space q) = 1
  fiber_adj (r : Reflection) (q : S3) : (M r q)ᴴ = M r (r.space q)
  fiber_bar (r : Reflection) (q : S3) (i j : I) :
    star (M r q (Swap.rev i) (Swap.rev j)) = M r q i j
  factor [Period] (r : Reflection) :
    R r = matrixOp (fun p => M r p.2) ⊚ flipOp r
  via_coeff [Period] (r : Reflection) {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
    R r (coeff f) = coeff (fun p => M r p.2 *ᵥ f (r.map p))
  rep [Period] (r : Reflection) {v : CField I} {f} (h : CRep v f) :
    CRep (R r v) (fun p => M r p.2 *ᵥ f (r.map p))
  rowFin (r : Reflection) : (R r).RowFin
  colFin (r : Reflection) : (R r).ColFin
  support (r : Reflection) {q p} (h : (R r).get q p ≠ 0) :
    q.1.1 = p.1.1 ∧ S3.deg q.1.2 ≤ S3.deg p.1.2 + d ∧ S3.deg p.1.2 ≤ S3.deg q.1.2 + d
  dag (r : Reflection) : (R r)† = R r
  bar (r : Reflection) : cbarMat (R r) = R r
  cbar_ap (r : Reflection) (v) : cbar (R r v) = R r (cbar v)
  sq (r : Reflection) : R r ⊚ R r = 1
  inv (r : Reflection) (v) : R r (R r v) = v
  comm (r s : Reflection) : R r ⊚ R s = R s ⊚ R r
  mbd (r : Reflection) : MBd 1 1 (R r) 1
  scalar [Period] (r : Reflection) {f : ESU → ℂ} (hf : MemLp f 2 cylVol) :
    R r ⊚ scalarOp f = scalarOp (fun p => f (r.map p)) ⊚ R r

  coef [HPeriod] (r : Reflection) :
    Coeff .base 1 (fun p => M r p.2)
  shift [HPeriod] (r : Reflection) (i : Lane) : Shift .base 1 0 i i (R r)
  conorm [HPeriod] (r : Reflection) {v : Hy (CField I)} :
    Conorm v → Conorm (R r v)
  deep [Request] [Design] [Scene] (r : Reflection) : Deep (R r)

theorem MirrorAction.mbd_temp [Period] {d M} {R : Reflection → COp I I}
    (h : MirrorAction d M R) (r : Reflection) (s : ℝ) :
    MBd (temp s) (temp s) (R r) 1 := by
  rw [← mul_one (1 : ℝ)]
  apply (h.mbd r).change zero_le_one
  intro j i e
  rw [temp_apply, temp_apply, one_mul, (h.support _ e).1]
  exact le_rfl

class MirrorOK : Prop where
  state : MirrorAction 6 viaStateMat reflectState
  phase : MirrorAction 6 viaPhaseMat reflectPhase
  conn : MirrorAction 6 viaConnMat reflectConn
  wave : MirrorAction 4 (fun _ => viaWave) reflectWave
  turn {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] [Swap I]
    {T : S3 → E → E} {e : E ≃ₗ[ℝ] (I → ℝ)} {d}
    (h : UnitTurns T d e) (hi : ∀ i : I, Swap.rev i = i) :
    MirrorAction d (fun _ q => Pack.matrix e e (T q)) (turnOp e T)

  rough [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Swap I] [Swap J]
    {R : Reflection → COp I I} {S : Reflection → COp J J}
    {d M} (hR : MirrorAction d M R) {e N} (hS : MirrorAction e N S)
    (r : Reflection)
    {b : Budget} {A : Hy ℝ} {m i j} {X : Hy (COp I J)} (h : Rough b A m i j X) :
    Rough b A m i j (S r ⊚ X ⊚ R r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
