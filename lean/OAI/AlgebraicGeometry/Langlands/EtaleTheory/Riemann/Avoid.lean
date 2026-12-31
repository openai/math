module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Valuation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Avoidance and polarity -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Filter

variable {L M : Type} [Field L] [Field M] {R : Subring L}
  {v : ValuationSubring L} {x c d : L}

structure Pool (R : Subring L) where
  val : ℕ → L
  mem (i) : val i ∈ R
  sep : ∀ {i j}, i ≠ j → ∃ u ∈ R, (val i - val j)*u=1

instance : CoeFun (Pool R) (fun _ => ℕ → L) := ⟨Pool.val⟩

namespace Pool
variable (P : Pool R)

def map (f : L →+* M) : Pool (R.map f) where
  val i := f (P i)
  mem i := ⟨_,P.mem i,rfl⟩
  sep h := by
    obtain ⟨u,m,e⟩ := P.sep h
    exact ⟨f u,⟨_,m,rfl⟩,by rw [← map_sub,← map_mul,e,map_one]⟩

lemma affine (h : R ≤ v.toSubring) (a b : L) :
    ∀ᶠ i in atTop, v.valuation b ≤ v.valuation (a + P i * b) := by
  by_cases k : ∀ i, v.valuation b ≤ v.valuation (a + P i * b)
  · exact Eventually.of_forall k
  push Not at k
  obtain ⟨i,t⟩ := k
  filter_upwards [eventually_gt_atTop i] with j g
  by_contra! u
  have lt : v.valuation ((P i - P j)*b) < v.valuation b := by
    rw [sub_mul,← add_sub_add_left_eq_sub _ _ a]
    exact (v.valuation.map_sub _ _).trans_lt (max_lt t u)
  obtain ⟨z,m,e⟩ := P.sep g.ne
  refine lt.not_ge (le_trans ?_ (mul_le_of_le_one_right zero_le (v_le.mp (h m))))
  rw [← map_mul,mul_right_comm,e,one_mul]

lemma avoid (h : R ≤ v.toSubring) (a : L) :
    ∀ᶠ i in atTop, a ≠ P i ∧ (a - P i)⁻¹ ∈ v.toSubring := by
  filter_upwards [P.affine h a (-1)] with i g
  have k : 1 ≤ v.valuation (a - P i) := by simpa [sub_eq_add_neg] using g
  exact ⟨fun e => by simp [e] at k, v_le.mpr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ k)⟩

lemma ne (a : L) : ∀ᶠ i in atTop, a ≠ P i :=
  (P.avoid (v := ⊤) le_top a).mono fun _ h => h.1

end Pool

lemma control (h : R ≤ v.toSubring) (hc : c ∈ R) (k : (x-c)⁻¹ ∈ R)
    (hx : x ∈ v.toSubring) : x ∈ localize R v := by
  simpa using (localize R v).add_mem
    (loc_orient h (.inr k) (sub_mem hx (h hc))) (le_localize hc)

lemma ratio_den {A : Subring L} (hc : c ∈ A) (hd : d ∈ A) (k : (x-c)⁻¹ ∈ A)
    (ne : x-c ≠ 0) : (x-d)/(x-c) ∈ A := by
  rw [← sub_add_sub_cancel x c d, add_div, div_self ne, div_eq_mul_inv]
  exact add_mem A.one_mem (mul_mem (sub_mem hc hd) k)

lemma control_inv (h : R ≤ v.toSubring) (hc : c ∈ R) (k : (x-c)⁻¹ ∈ R)
    (hd : d ∈ R) (hx : (x-d)⁻¹ ∈ v.toSubring) :
    (x-d)⁻¹ ∈ localize R v := by
  by_cases s : x-c = 0
  · refine loc_orient h (.inr ?_) hx
    rw [inv_inv,sub_eq_zero.mp s]
    exact sub_mem hc hd
  by_cases t : x-d = 0
  · simp [t]
  have r : (x-c)/(x-d) ∈ localize R v :=
    loc_orient h (.inr (by rw [inv_div]; exact ratio_den hc hd k s))
      (ratio_den (h hd) (h hc) hx t)
  have := mul_mem (le_localize k) r
  rwa [← mul_div_assoc,inv_mul_cancel₀ s,one_div] at this

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

