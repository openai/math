module

public import OAI.AlgebraicGeometry.Langlands.Ban
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational

/-! # Smallness tested on classical points -/

namespace OAI.AlgebraicGeometry.Langlands.Ban

open NumberTheory.Langlands
open Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

omit [Nontrivial A] in
lemma tiny (a : A) (h : ∀ x : A →ₐ[K] K, ‖x a‖ < 1) (z : Berk A) :
    z a < 1 := by
  classical
  by_contra! hn
  obtain ⟨B,f,hf⟩ := isRegion_laurent K ∅ {a}
  obtain ⟨y,_⟩ := hf.surj (show z ∈ laurent ∅ {a} from by simp [laurent,hn])
  have := y.nontrivial
  obtain ⟨x⟩ := Affinoid.nonempty_pt (A := B) K
  exact (h (x.comp f)).not_ge ((hf.mem (Berk.pt x)).2 _ (by simp))

public lemma lt_one_of_test (f : Ban K A) (h : ∀ x, ‖eval x f‖ < 1) : ‖f‖ < 1 := by
  obtain ⟨n,a,g,p⟩ := f.approx (1/2) (by norm_num)
  have ha (x) : ‖g x‖ ^ (ringExpChar K ^ n) = ‖x a‖ := by rw [← norm_pow,(p x).1]
  have m := (pow_pos (expChar_pos K (ringExpChar K)) n).ne'
  obtain ⟨x⟩ := Affinoid.nonempty_pt (A := A) K
  obtain ⟨z,-,hi⟩ := isCompact_univ.exists_isMaxOn ⟨Berk.pt x,trivial⟩
    (Berk.continuous_eval a).continuousOn
  have hs : z a < 1 := tiny (K := K) a (fun x => by
    rw [← ha x]
    refine pow_lt_one₀ (norm_nonneg _) ?_ m
    rw [← dist_zero_right]
    exact (IsUltrametricDist.dist_triangle_max _ (eval x f) _).trans_lt
      (max_lt (by rw [dist_comm]; exact (p x).2.trans_lt (by norm_num))
        (by rw [dist_zero_right]; exact h x))) z
  by_contra! hn
  have one := one_le_pow₀ hn (n := ringExpChar K ^ n)
  rw [← NormPowClass.norm_pow_eq] at one
  refine (one.trans ((norm_le_iff ((by positivity : 0 ≤ (1/2:ℝ)^ (ringExpChar K ^ n)).trans
    (le_max_left _ (z a)))).mpr ?_)).not_gt (max_lt (pow_lt_one₀ (by norm_num) (by norm_num) m) hs)

  intro y
  rw [map_pow,norm_pow,← dist_zero_right]
  rcases le_max_iff.mp (IsUltrametricDist.dist_triangle_max (eval y f) (g y) 0) with l|l
  · exact le_max_of_le_left (pow_le_pow_left₀ dist_nonneg (l.trans (p y).2) _)
  · rw [dist_zero_right (g y)] at l
    refine le_max_of_le_right ((pow_le_pow_left₀ dist_nonneg l _).trans ?_)
    rw [ha y]
    exact hi (Set.mem_univ (Berk.pt y))

end OAI.AlgebraicGeometry.Langlands.Ban
