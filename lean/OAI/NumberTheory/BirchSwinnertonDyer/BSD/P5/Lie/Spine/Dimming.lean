module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine.Dimmer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PaceSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Dim discrepancies give good estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine

open P4 Hol XY _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

def quant (n : ℕ) (x : ℝ) : ℤ := round (scale n * x)
def quantR (n : ℕ) (x : ℝ) : ℝ := (scale n)⁻¹ * quant n x

lemma quantR_error (n x) : |x - quantR n x| ≤ (mesh n : ℝ)⁻¹ := by
  have e : scale n * (x - quantR n x) = scale n * x - quant n x := by
    rw [quantR,mul_sub,mul_inv_cancel_left₀ (scale_pos n).ne']
  have h : |scale n * (x - quantR n x)| ≤ 1/2 := by rw [e]; exact abs_sub_round _
  rw [abs_mul, abs_of_pos (scale_pos n)] at h
  rw [← mul_le_mul_iff_right₀ (scale_pos n)]
  refine h.trans ?_
  rw [scale, pow_two, mul_inv_cancel_right₀ (mesh_cast_pos n).ne']
  linarith [one_le_mesh n]

lemma quantR_bound (n x) : |quantR n x| ≤ |x| + 1 := by
  have h := (quantR_error n x).trans (inv_le_one_of_one_le₀ (one_le_mesh n))
  rw [abs_le] at h ⊢
  constructor <;> linarith [le_abs_self x,neg_le_abs x]

variable {p : Nat.Primes} {O : Ops p} {I : Type*} {n : I → ℕ}
  {M : Type*} [Ring M] {s : Log.Shape} {S : Spine O M s}
  {q k l : ℕ} {J : Type*} [Fintype J]

def miss (n : ℕ) (r : J → ℝ) (x : J → Sec M) (y : Sec M) : Sec M :=
  (∑ j, quant n (r j) • x j) - y

variable {r : J → ℝ} {x : I → J → Sec M} {y : I → Sec M}
  (hx : ∀ j, S.Pace (pc ∘ n) q (fun i => x i j))
  (hm : S.Dim n q 2 (fun i => miss (n i) r (x i) (y i)))
  (le : k+q ≤ l)

include hx hm le
variable [S.Laws]

lemma account (i : I) (win : ℕ) :
    (∑ j, quantR (n i) (r j) • S.over k l win (x i j)) -
        S.peak (n i) 2 k l win (miss (n i) r (x i) (y i)) =
      (scale (n i))⁻¹ • S.over k l win (y i) := by
  let z j := quant (n i) (r j) • x i j
  have kl : k ≤ l := by omega
  have tz (j) : S.toll k l (z j) := ⟨kl,zsmul_mem ((hx j).toll le i).2 _⟩
  have tsum : S.toll k l (∑ j, z j) := ⟨kl,sum_mem (fun j _ => (tz j).2)⟩
  conv =>
    rhs
    rw [show y i = (∑ j, z j) + -(miss (n i) r (x i) (y i)) by simp [miss,z]]
  rw [over_add tsum (hm.toll le i).neg,over_neg (hm.toll le i),← sub_eq_add_neg,
    smul_sub,over_sum kl _ _ tz]
  simp only [z,over_zsmul ((hx _).toll le i),Finset.smul_sum,smul_smul]
  rfl

variable [O.Laws] [O.Complete]

lemma quality :
    O.Tame (pc ∘ n) (fun i => (scale (n i))⁻¹ • S.over k l (t (n i)) (y i)) := by
  simp_rw [← account hx hm le]
  exact (Ops.Weight.sum_fixed (fun j => ((hx j).pane moderate_t le).smul_moderate
    ((Moderate.const _ _).of_le' (fun i => quantR_bound (n i) (r j))))).sub (hm.atT le)

lemma quiet :
    O.Ultra n (fun i => (∑ j, r j • S.over k l (d (n i)) (x i j)) -
      (scale (n i))⁻¹ • S.over k l (d (n i)) (y i)) := by
  simp_rw [← account hx hm le, sub_sub_eq_add_sub, add_sub_right_comm,
    ← Finset.sum_sub_distrib, ← sub_smul]
  exact (Ops.Ultra.sum fun j _ =>
    mesh_gain ((hx j).pane moderate_d le) (fun i => quantR_error (n i) (r j))).add (hm.atD le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
