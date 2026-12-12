module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionGroupCriterion
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.RSys.Stable
import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks

/-!
# Block linear algebra and the convolution detector
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Groups

section
variable (n k : Type)

def front : ((n ⊕ k) → ℂ) →ₗ[ℂ] (n → ℂ) :=
  LinearMap.fst .. ∘ₗ (vecSumEquiv n k ℂ).symm.toLinearMap

def fore : (n → ℂ) →ₗ[ℂ] ((n ⊕ k) → ℂ) :=
  (vecSumEquiv n k ℂ).toLinearMap ∘ₗ LinearMap.inl ..

def aft : (k → ℂ) →ₗ[ℂ] ((n ⊕ k) → ℂ) :=
  (vecSumEquiv n k ℂ).toLinearMap ∘ₗ LinearMap.inr ..

lemma rear_aft (w) : rear n k (aft n k w) = w := rfl

lemma rear_fore (v) : rear n k (fore n k v) = 0 := rfl

lemma front_fore (v) : front n k (fore n k v) = v := rfl

lemma fore_injective : Function.Injective (fore n k) :=
  (Function.LeftInverse.injective (front_fore n k))

variable {n k}

lemma fore_front {v} (hv : rear n k v = 0) : fore n k (front n k v) = v :=
  funext fun
    | .inl _ => rfl
    | .inr i => congrFun hv.symm i

lemma exists_fore {v} (hv : rear n k v = 0) : ∃ u, fore n k u = v :=
  ⟨_, fore_front hv⟩

variable [Fintype n] [Fintype k]

lemma rear_mulVec (V : Matrix n n ℂ) (B : Matrix n k ℂ) (W : Matrix k k ℂ) (u) :
    rear n k (fromBlocks V B 0 W *ᵥ u) = W *ᵥ rear n k u :=
  mulVec_comp_inr_of_zero (A := fromBlocks V B 0 W) rfl u

lemma mulVec_fore (V : Matrix n n ℂ) (B : Matrix n k ℂ) (W : Matrix k k ℂ) (u) :
    fromBlocks V B 0 W *ᵥ fore n k u = fore n k (V *ᵥ u) :=
  mulVec_elim_left_of_zero (A := fromBlocks V B 0 W) rfl u

end

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

def Stable (Γ : Subgroup (GL k ℂ)) (S : Submodule ℂ (k → ℂ)) : Prop :=
  ∀ g ∈ Γ, MatStable g.val S

lemma Stable.sup {Γ : Subgroup (GL k ℂ)} {S T}
    (h : Stable Γ S) (h' : Stable Γ T) : Stable Γ (S ⊔ T) :=
  fun g hg => (h g hg).sup (h' g hg)

def diff (g : GL k ℂ) : Module.End ℂ (k → ℂ) :=
  g.val.mulVecLin - LinearMap.id

lemma diff_apply (g : GL k ℂ) (v) : diff g v = g.val *ᵥ v - v := rfl

variable {G : Type} [Group G]

lemma Sweep.stable {Z : Subgroup G} {x y} (s : Sweep Z x y)
    (V : G →* GL k ℂ) (S : Submodule ℂ (k → ℂ))
    (hx : MatStable (V x).val S)
    (hy : ∀ z ∈ Z, Commute z y → MatStable (V z).val S) :
    ∀ z ∈ Z, MatStable (V z).val S :=
  fun _ hz => mem_glSubStabilizer.mp <|
    s ((glSubStabilizer S).comap V) (mem_glSubStabilizer.mpr hx)
      (fun z h c => mem_glSubStabilizer.mpr (hy z h c)) hz

lemma Sweep.fixed {Z : Subgroup G} {x y} (s : Sweep Z x y)
    (V : G →* GL k ℂ) (v : k → ℂ)
    (hx : (V x).val *ᵥ v = v)
    (hy : ∀ z ∈ Z, Commute z y → (V z).val *ᵥ v = v) :
    ∀ z ∈ Z, (V z).val *ᵥ v = v :=
  fun _ hz => s ((MulAction.stabilizer (GL k ℂ) v).comap V)
    hx hy hz

lemma diff_comm (V : G →* GL k ℂ) {x y : G} (h : Commute x y) (u) :
    diff (V y) ((V x).val *ᵥ u) = (V x).val *ᵥ diff (V y) u := by
  rw [diff_apply, diff_apply, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
    ← Units.val_mul, ← Units.val_mul, (h.map V).eq]

namespace ConvolutionData

variable {Γ : Subgroup (GL k ℂ)} {K : Submodule ℂ (k → ℂ)}
  {L : G →* GL (n ⊕ k) ℂ}
  {V : G →* GL n ℂ} {W : G →* GL k ℂ}
  {Z A : Subgroup G} {x y : G}
  (m : ConvolutionData Γ K L V W Z A x y)

include m

lemma rear_mul (g) (v) : rear n k ((L g).val *ᵥ v) = (W g).val *ᵥ rear n k v := by
  obtain ⟨B,h⟩ := m.block g
  rw [h, rear_mulVec]

lemma rear_diff (g) (v) : rear n k (diff (L g) v) = diff (W g) (rear n k v) := by
  rw [diff_apply, map_sub, m.rear_mul, diff_apply]

lemma rear_vert {z} (hz : z ∈ Z) (v) : rear n k ((L z).val *ᵥ v) = rear n k v := by
  rw [m.rear_mul, m.vert z hz, Units.val_one, one_mulVec]

lemma mul_fore (g) (u) : (L g).val *ᵥ fore n k u = fore n k ((V g).val *ᵥ u) := by
  obtain ⟨B,h⟩ := m.block g
  rw [h, mulVec_fore]

/-- x-difference. -/
def X (_m : ConvolutionData Γ K L V W Z A x y) :
    ((n ⊕ k) → ℂ) →ₗ[ℂ] (n → ℂ) :=
  front n k ∘ₗ diff (L x)

/-- x- and y-difference. -/
def D : (k → ℂ) →ₗ[ℂ] (n → ℂ) :=
  m.X ∘ₗ diff (L y) ∘ₗ aft n k

lemma fore_X (v) : fore n k (m.X v) = diff (L x) v :=
  fore_front (v := diff (L x) v) (by rw [diff_apply, map_sub, m.rear_vert m.xm, sub_self])

lemma X_fore (u) : m.X (fore n k u) = (-2 : ℂ) • u := by
  apply fore_injective n k
  rw [m.fore_X, diff_apply, m.mul_fore, m.x_neg, neg_mulVec, one_mulVec, map_neg, neg_smul,
    two_smul ℂ, map_neg, map_add, neg_add, sub_eq_add_neg]

lemma X_comm {g} (hg : Commute g x) (v) :
    m.X ((L g).val *ᵥ v) = (V g).val *ᵥ m.X v := by
  apply fore_injective n k
  rw [m.fore_X, ← m.mul_fore, m.fore_X, diff_comm _ hg]

lemma lift_X (w) : ∃ v, rear n k v = w ∧ m.X v = 0 := by
  refine ⟨aft n k w + fore n k ((2 : ℂ)⁻¹ • m.X (aft n k w)), ?_, ?_⟩
  · rw [map_add, rear_aft, rear_fore, add_zero]
  · rw [map_add, m.X_fore, neg_smul, smul_inv_smul₀ (by norm_num), add_neg_cancel]

lemma Y_congr {u v} (h : rear n k u = rear n k v) :
    diff (L y) u = diff (L y) v := by
  obtain ⟨t,ht⟩ := exists_fore (v := u - v) (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← ht, diff_apply, m.mul_fore,
    m.y_one, one_mulVec, sub_self]

lemma X_Y (v) : m.X (diff (L y) v) = m.D (rear n k v) :=
  congrArg m.X (m.Y_congr (rear_aft ..).symm)

lemma fix_Y {z} (hz : z ∈ Z) (c : Commute z y) (v) :
    (L z).val *ᵥ diff (L y) v = diff (L y) v := by
  rw [← diff_comm _ c]
  exact m.Y_congr (m.rear_vert hz v)
