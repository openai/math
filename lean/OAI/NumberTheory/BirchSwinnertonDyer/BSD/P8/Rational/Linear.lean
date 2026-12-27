module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Rat


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common

private def saturate {A : Type*} [AddCommGroup A] (S : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ S}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  neg_mem' := by
    rintro x ⟨n, hn, h⟩
    exact ⟨n, hn, by simpa using S.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_comm m n, mul_smul]
    exact S.add_mem (S.nsmul_mem hx _) (S.nsmul_mem hy _)

private theorem rat_mem_sat {A : Type*} [AddCommGroup A] [Module ℚ A] {S : AddSubgroup A}
    {x : A} (hx : x ∈ S) (q : ℚ) : q • x ∈ saturate S := by
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem hx _

theorem linear {G : Type} [Group G] (f : FiniteRep ℂ G → ℂ)
    (hprod : ∀ U V, f (U.prod V) = f U + f V)
    (hchar : ∀ U V : FiniteRep ℂ G, U.character = V.character → f U = f V)
    {U V : FiniteRep ℂ G} {ι : Type*} [Fintype ι] {W : ι → FiniteRep ℂ G} {b : ι → ℚ}
    (h : ∀ g, U.character g - V.character g = ∑ i, (b i : ℂ) * (W i).character g) :
    f U - f V = ∑ i, (b i : ℂ) * f (W i) := by
  let p : FiniteRep ℂ G → (G → ℂ) × ℂ := fun A => (A.character, f A)
  have hp (A B) : p (A.prod B) = p A + p B := by
    refine Prod.ext (funext (fun g => ?_)) (hprod A B)
    exact LinearMap.trace_prodMap' (A.ρ g) (B.ρ g)
  let S : AddSubgroup ((G → ℂ) × ℂ) :=
    { carrier := {x | ∃ A B, p A - p B = x}
      zero_mem' := ⟨U, U, sub_self _⟩
      neg_mem' := by
        rintro _ ⟨A, B, rfl⟩
        exact ⟨B, A, by abel⟩
      add_mem' := by
        rintro _ _ ⟨A, B, rfl⟩ ⟨C, D, rfl⟩
        exact ⟨A.prod C, B.prod D, by rw [hp, hp]; abel⟩ }
  let x := p U - p V - ∑ i, b i • p (W i)
  have hx : x ∈ saturate S := by
    refine (saturate S).sub_mem ⟨1, Nat.one_pos, ?_⟩
      ((saturate S).sum_mem (fun i _ => rat_mem_sat (S := S) (x := p (W i)) ?_ (b i)))
    · rw [one_smul]; exact ⟨U, V, rfl⟩
    · exact ⟨(W i).prod U, U, by rw [hp, add_sub_cancel_right]⟩
  have x₁ : x.1 = 0 := by
    ext g : 1
    simp [x, p, h, Prod.fst_sum, Rat.smul_def]
  obtain ⟨n, hn, A, B, hAB⟩ := hx
  have he : f A = f B := by
    refine hchar _ _ (sub_eq_zero.mp ?_)
    change (p A - p B).1 = 0
    simp [hAB, x₁]
  have x₂ : x.2 = 0 := by
    have : (n:ℂ) * x.2 = 0 := by
      rw [← nsmul_eq_mul, ← Prod.smul_snd, ← hAB]
      exact sub_eq_zero.mpr he
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn.ne')
  simpa [x, p, Prod.snd_sum, Rat.smul_def, sub_eq_zero] using x₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
