module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Jets of a circle ansatz

Common chain rule behind sampling, spike separation and linearization
in a number of the WKB arguments. Evaluate the profile at angle
`k * φ x + δ`, scaling amplitude by `a` (inverse frequency).
Only the term quadratic in ∂φ carries an explicit k at second order.
No periodicity is required here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def turned (k : ℝ) (φ : X 4 → ℝ) (δ : ℝ) (x : X 4) := (x, k * φ x + δ)

def tone (a k : ℝ) (φ : X 4 → ℝ) (V : X 4 × ℝ → E) (δ : ℝ) (x) :=
  a • V (turned k φ δ x)

variable {a k δ : ℝ} {φ : X 4 → ℝ} {V : X 4 × ℝ → E} {x : X 4}

local notation "P" => turned k φ δ
local notation "θ" => Sum.inr ()

theorem turned_reg {n : ℕ∞} (hp : CAt n φ x) : CAt n P x := /-impl-/
  contDiffAt_id.prodMk ((contDiffAt_const.mul hp).add contDiffAt_const)

theorem tone_reg {n : ℕ∞} (hp : CAt n φ x) (hv : CAt n V (P x)) :
    CAt n (tone a k φ V δ) x := /-impl-/
  (hv.chain (turned_reg hp)).const_smul a

theorem through (hp : CAt 1 φ x) (hv : CAt 1 V (P x)) (i) :
    pd i (fun y => V (P y)) x =
      pd (Sum.inl i) V (P x) + (k * pd i φ x) • pd θ V (P x) := /-impl-/ by
  have e : pd i P x =
      axis _ (Sum.inl i) + (k * pd i φ x) • axis _ θ := by
    refine (pd_of i ((hasFDerivAt_id _).prodMk
      ((hp.diff1.hasFDerivAt.const_mul k).add_const δ))).trans ?_
    change (axis (X 4) i, k * pd i φ x) =
      (axis _ i, 0) + _ • ((0 : X 4), (1 : ℝ))
    simp
  rw [pd_chain i hv.diff1 (turned_reg hp).diff1, e, map_add, map_smul]
  rfl

theorem pd_tone (hk : a*k = 1) (hp : CAt 1 φ x) (hv : CAt 1 V (P x)) (i) :
    pd i (tone a k φ V δ) x = a • pd (Sum.inl i) V (P x) + pd i φ x • pd θ V (P x) := /-impl-/ by
  unfold tone
  rw [pd_smul i (differentiableAt_const _) (hv.chain (turned_reg hp)).diff1,
    pd_const, zero_smul, zero_add, through hp hv, smul_add, smul_smul, ← mul_assoc, hk, one_mul]

open Filter Topology

theorem pd_pd_tone (hk : a*k = 1) (hp : CAt 2 φ x) (hv : CAt 2 V (P x)) (i j) :
    pd i (pd j (tone a k φ V δ)) x =
      a • pd (Sum.inl i) (pd (Sum.inl j) V) (P x) +
        (pd i (pd j φ) x • pd θ V (P x) +
          pd i φ x • pd (Sum.inl j) (pd θ V) (P x) +
          pd j φ x • pd (Sum.inl i) (pd θ V) (P x)) +
        (k * pd i φ x * pd j φ x) • pd θ (pd θ V) (P x) := /-impl-/ by
  have hp' : CAt 1 φ x := hp.lower (by decide)
  have hP : CAt 1 P x := turned_reg hp'
  have h : pd j (tone a k φ V δ) =ᶠ[𝓝 x] fun y =>
      tone a k φ (pd (Sum.inl j) V) δ y + pd j φ y • pd θ V (P y) := by
    filter_upwards [hp'.ev (by decide), hP.continuousAt.eventually (hv.ev (by decide))]
      with y hp hv
    exact pd_tone hk hp (hv.lower (by decide)) j
  have hj := (hp.pd j (l := 1) le_rfl).diff1
  have dh (l) : CAt 1 _ _ := hv.pd l le_rfl
  have d := ((dh θ).chain hP).diff1
  rw [pd_congr i h, pd_add i (tone_reg hp' (dh _)).diff1 (hj.fun_smul d),
    pd_tone hk hp' (dh _), pd_smul i hj d, through hp' (dh θ),
    pd_comm θ (Sum.inl j) hv, smul_add, smul_smul, mul_comm (pd j φ x)]
  abel

/-- The ansatz including a slow term. -/
def live (b : X 4 → E) (a k : ℝ) (φ : X 4 → ℝ) (V : X 4 × ℝ → E) (δ : ℝ) (x) :=
  b x + tone a k φ V δ x

variable {b : X 4 → E}

theorem live_first (hk : a*k = 1) (hb : CAt 1 b x) (hp : CAt 1 φ x) (hv : CAt 1 V (P x)) (i) :
    pd i (live b a k φ V δ) x =
      pd i b x + a • pd (Sum.inl i) V (P x) + pd i φ x • pd θ V (P x) := /-impl-/ by
  unfold live
  rw [pd_add i hb.diff1 (tone_reg hp hv).diff1, pd_tone hk hp hv, ← add_assoc]

theorem live_second (hk : a*k = 1) (hb : CAt 2 b x) (hp : CAt 2 φ x)
    (hv : CAt 2 V (P x)) (i j) :
    pd i (pd j (live b a k φ V δ)) x =
      pd i (pd j b) x + a • pd (Sum.inl i) (pd (Sum.inl j) V) (P x) +
        (pd i (pd j φ) x • pd θ V (P x) +
          pd i φ x • pd (Sum.inl j) (pd θ V) (P x) +
          pd j φ x • pd (Sum.inl i) (pd θ V) (P x)) +
        (k * pd i φ x * pd j φ x) • pd θ (pd θ V) (P x) := /-impl-/ by
  refine (pds_add [i, j] hb (tone_reg hp hv)).trans ?_
  simp only [pds_cons, pds_nil, pd_pd_tone hk hp hv, add_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet
