module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Mark

/-! Finite averaging on packs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

namespace Pack
variable (P : Pack)

lemma av_const (x : ℝ) : P.av (fun _ => x) = x := by
  rw [av, ← Finset.sum_mul, P.sum_p, one_mul]

lemma av_add (f g : Mark → ℝ) :
    P.av (fun z => f z + g z) = P.av f + P.av g := by
  simp only [av, mul_add, Finset.sum_add_distrib]

lemma av_sub (f g : Mark → ℝ) :
    P.av (fun z => f z - g z) = P.av f - P.av g := by
  simp only [av, mul_sub, Finset.sum_sub_distrib]

lemma av_mul (x : ℝ) (f : Mark → ℝ) :
    P.av (fun z => x * f z) = x * P.av f := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma av_mul' (x : ℝ) (f : Mark → ℝ) :
    P.av (fun z => f z * x) = P.av f * x := by
  simp only [av, Finset.sum_mul, mul_assoc]

lemma av_sum {ι : Type*} (s : Finset ι) (f : ι → Mark → ℝ) :
    P.av (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, P.av (f i) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mono {f g : Mark → ℝ} (h : ∀ z, P.live z → f z ≤ g z) :
    P.av f ≤ P.av g := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (P.nonneg i).eq_or_lt with h0|hp
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (h _ ⟨i,hp,rfl⟩) hp.le

lemma congr {f g : Mark → ℝ} (h : ∀ z, P.live z → f z = g z) :
    P.av f = P.av g :=
  le_antisymm (P.mono fun z hz => (h z hz).le) (P.mono fun z hz => (h z hz).ge)

lemma bound {f : Mark → ℝ} {x : ℝ} (h : ∀ z, P.live z → f z ≤ x) :
    P.av f ≤ x := (P.mono h).trans_eq (P.av_const x)

lemma ident {f : Mark → ℝ} {x : ℝ} (h : ∀ z, P.live z → f z = x) :
    P.av f = x := (P.congr h).trans (P.av_const x)

lemma positive {f : Mark → ℝ} (h : ∀ z, P.live z → 0 ≤ f z) :
    0 ≤ P.av f := (P.av_const 0).symm.trans_le (P.mono h)

lemma prob_nonneg (ok : Mark → Bool) : 0 ≤ P.prob ok :=
  P.positive (by intros; split <;> simp)

lemma prob_le_one (ok : Mark → Bool) : P.prob ok ≤ 1 :=
  P.bound (by intros; split <;> simp)

lemma ae_of_zero {f : Mark → ℝ} (hf : ∀ z, 0 ≤ f z) (h : P.av f = 0) :
    P.ae (fun z => f z = 0) := by
  rintro _ ⟨i,hp,rfl⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (P.nonneg j) (hf _))).mp h i (Finset.mem_univ i))).resolve_left hp.ne'

lemma centered_iff : P.Centered ↔ ∀ l : Mark →ₗ[ℝ] ℝ, P.av l = 0 := by
  rw [Centered, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

lemma av_if {X : Type*} (A B : X) (ok : Mark → Bool) (f : X → ℝ) :
    P.av (fun z => f (if ok z then A else B)) =
      P.prob ok * f A + (1 - P.prob ok) * f B := by
  calc
    _ = P.av (fun z => (f A - f B) * (if ok z then 1 else 0) + f B) :=
      P.congr (by intros; split <;> ring)
    _ = _ := by rw [P.av_add, P.av_mul, P.av_const, ← prob]; ring

lemma pot_nonneg : 0 ≤ P.pot :=
  P.positive (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma pot_zero (h : P.ae (fun z => z.2 = 0)) : P.pot = 0 :=
  P.ident (by intro z hz; simp [h z hz, coef_zero])

variable {P}

lemma Blank.av (h : P.Blank) (f : Mark → ℝ) : P.av f = f 0 :=
  P.ident (fun z hz => congrArg f (h.ae z hz))

lemma Blank.center (h : P.Blank) : P.Centered :=
  P.centered_iff.mpr fun l => by rw [h.av, map_zero]

end Pack
end OAI.NumberTheory.BSD.C11.E.Walk
