module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieTransfer

/-!
# Blocks of the tie

Here are some basic exact algebraic identities of each block,
and the claims on estimates for individual blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Matrix
open scoped FastInstances FastInstances.Normed

/-! ### Bilinearity at kernel level -/

abbrev StateFn := ESU → Ix.State → ℂ

abbrev TieTensor := ESU → ESU → ESU → Ix.State → Matrix Ix.State Ix.State ℂ

section
variable [Period]

/-- Bilinear integral operator with kernel `K`. -/
def tieAct (K : TieTensor) (u v : StateFn) : StateFn :=
  fun x i => hintegral cylVol fun y => hintegral cylVol fun z =>
    u y ⬝ᵥ (K x y z i *ᵥ v z)

/-- Composition with input and output operators. -/
def tieForge (A B C : COp Ix.State Ix.State) (K : TieTensor)
    (u v : StateField) : StateField :=
  A (coeff (tieAct K (toFn (B u)) (toFn (C v))))

private theorem int_add {f g h : ESU → ℂ} (he : ∀ x, f x = g x + h x) :
    hintegral cylVol f = hintegral cylVol g + hintegral cylVol h := by
  rw [← map_add, show f = g + h from funext he]

private theorem int_smul {f g : ESU → ℂ} {c : ℂ} (he : ∀ x, f x = c • g x) :
    hintegral cylVol f = c • hintegral cylVol g := by
  rw [← map_smul, show f = c • g from funext he]

theorem tieAct_bilinear (K : TieTensor) : IsBilinearMap ℂ (tieAct K) := by
  constructor <;> intros <;> funext x i
  · exact int_add fun _ => int_add fun _ => add_dotProduct ..
  · refine int_smul fun _ => int_smul fun _ => ?_
    rw [Pi.smul_apply, smul_dotProduct]
  · refine int_add fun _ => int_add fun _ => ?_
    rw [Pi.add_apply, mulVec_add, dotProduct_add]
  · refine int_smul fun _ => int_smul fun _ => ?_
    rw [Pi.smul_apply, mulVec_smul, dotProduct_smul]

theorem tieForge_bilinear (A B C : COp Ix.State Ix.State) (K : TieTensor) :
    IsBilinearMap ℂ (tieForge A B C K) := by
  have h := tieAct_bilinear K
  constructor <;> intros <;>
    simp only [tieForge, map_add, map_smul, h.add_left, h.smul_left, h.add_right, h.smul_right]

end

/-! ### Algebra of a block -/

variable [Request] [Design]

section
variable [Moment] [Horizon] [StagePt] [TieSym]
variable (s : Tile) (k p q : ℝ)

theorem tieRaw_forge (u v : StateField) :
    tieRaw s k p q u v =
      tieForge (cut k) (cutT q) (cutT p) (tieKernel s k p) v u :=
  rfl

theorem tieRaw_bilinear : IsBilinearMap ℂ (tieRaw s k p q) := by
  have h := tieForge_bilinear (cut k) (cutT q) (cutT p) (tieKernel s k p)
  exact
    { add_left := fun _ _ _ => h.add_right ..
      smul_left := fun _ _ _ => h.smul_right ..
      add_right := fun _ _ _ => h.add_left ..
      smul_right := fun _ _ _ => h.smul_left .. }

theorem tieBlock_bilinear : IsBilinearMap ℂ (tieBlock s k p q) := by
  by_cases he : s.Ties k p q
  · have h := tieRaw_bilinear s k p q
    have g := tieRaw_bilinear s k q p
    constructor <;> intros <;> simp only [tieBlock, ite_eq_left he]
    · rw [h.add_left, g.add_right, add_add_add_comm, smul_add]
    · rw [h.smul_left, g.smul_right, ← smul_add, smul_comm]
    · rw [h.add_right, g.add_left, add_add_add_comm, smul_add]
    · rw [h.smul_right, g.smul_left, ← smul_add, smul_comm]
  · constructor <;> intros <;> simp only [tieBlock, ite_eq_right he, smul_zero, add_zero]

theorem tieBlock_range (u v : StateField) : ∃ w, cut k w = tieBlock s k p q u v := by
  rw [tieBlock]; split
  · simp only [tieRaw, ← map_add, ← map_smul]
    exact ⟨_, rfl⟩
  · exact ⟨0, map_zero _⟩

theorem tieBlock_swap (u v : StateField) :
    tieBlock s k p q u v = tieBlock s k q p v u := by
  rw [tieBlock, tieBlock, add_comm]
  classical
  have h : s.Ties k p q ↔ s.Ties k q p := by unfold Tile.Ties; rw [min_comm, max_comm]
  exact if_congr h rfl rfl

theorem tieBlock_cutT {u v u' v' : StateField}
    (hu : cutT p u = cutT p u') (hv : cutT q v = cutT q v') :
    tieBlock s k p q u v = tieBlock s k p q u' v' := by
  simp only [tieBlock, tieRaw, hu, hv]

variable {s k p q}

theorem tieBlock_zero (h : ¬ s.Ties k p q ∨ s.factor tT = 0)
    (u v : StateField) : tieBlock s k p q u v = 0 := by
  rw [tieBlock]
  split
  next he =>
    have h' := h.resolve_left (not_not.mpr he)
    have hk (p : ℝ) (x y z : ESU) (i : Ix.State) : tieKernel s k p x y z i = 0 := by
      simp only [tieKernel, tieAmp, Tile.weight, h', zero_mul, zero_smul, smul_zero, tsum_zero]
    have ho (p : ℝ) (f g : StateFn) : tieKernelOp s k p f g = 0 := by
      funext x i
      simp only [tieKernelOp, hk, zero_mulVec, dotProduct_zero]
      rw [show hintegral cylVol (fun _ => 0) = 0 from map_zero _]
      exact map_zero _
    simp only [tieRaw, ho, map_zero, add_zero, smul_zero]
  · rfl

end

/-! ### Estimates -/

variable [Scene] [Pace]

structure TieStamp [Span] (t : Hy ℝ) (F : Hy (StateField → StateField → StateField)) :
    Prop extends Transfer F where
  far {x y : Hy StateField}
      (hx : OBall coarse 1 x 1) (hy : OBall coarse 1 y 1)
      {i : HPane} (h : FarArc (mark i) t) :
    Moot (pane i (F x y))

class TieAtomAPI [Mosaic] [Stage] [TieSym] : Prop where
  block_stamp [Span] [GoodSpan] {s : Hy Tile} {k p q : Hy ℝ}
    (h : Ev (1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ q ∧ s ∈ tiles k)) :
    TieStamp s.center.1 (tieBlock s k p q)

export TieAtomAPI (block_stamp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
