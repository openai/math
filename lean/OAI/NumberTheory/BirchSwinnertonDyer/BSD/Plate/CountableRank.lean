module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial

/-!
# Countable dimension finiteness lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open Function Cardinal

/-- Shorthand for countable dimension. -/
abbrev CountableRank (k V : Type) [Field k] [AddCommGroup V] [Module k V] : Prop :=
  Module.rank k V ≤ ℵ₀

namespace CountableRank

variable {k : Type} [Field k]
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]

lemma of_finite [Module.Finite k V] : CountableRank k V :=
  (Module.rank_lt_aleph0 k V).le

lemma of_injective (f : U →ₗ[k] V) (hf : Injective f) (h : CountableRank k V) :
    CountableRank k U := (f.rank_le_of_injective hf).trans h

lemma of_surjective (f : U →ₗ[k] V) (hf : Surjective f) (h : CountableRank k U) :
    CountableRank k V := (f.rank_le_of_surjective hf).trans h


lemma of_exact (f : U →ₗ[k] V) (g : V →ₗ[k] W) (e : Exact f g)
    (l : CountableRank k U) (r : CountableRank k W) : CountableRank k V := by
  rw [CountableRank, ← g.rank_range_add_rank_ker, e.linearMap_ker_eq, add_le_aleph0]
  exact ⟨g.range.rank_le.trans r, of_surjective f.rangeRestrict f.surjective_rangeRestrict l⟩

lemma prod (h : CountableRank k U) (i : CountableRank k V) : CountableRank k (U × V) := by
  rwa [CountableRank, rank_prod, lift_id, lift_id, add_le_aleph0, and_iff_left i]

lemma pi {ι : Type} [Finite ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (h : ∀ i, CountableRank k (V i)) : CountableRank k (∀ i, V i) := by
  rw [CountableRank, rank_pi]
  refine (sum_le_sum _ (fun _ => ℵ₀) h).trans ?_
  rw [sum_const, lift_id, lift_id]
  exact (mul_le_mul_left (show #ι ≤ ℵ₀ from mk_le_aleph0) _).trans (by simp)

lemma of_finiteType {A : Type} [CommRing A] [Algebra k A] [t : Algebra.FiniteType k A] :
    CountableRank k A := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp t
  apply of_surjective f.toLinearMap hf
  rw [CountableRank, MvPolynomial.rank_eq_lift, lift_id]
  exact (mk_le_of_injective (DFunLike.coe_injective)).trans mk_le_aleph0

variable {A B : DG} [Module k A] [A.Linear k] [Module k B] [B.Linear k]

omit [A.Linear k] in
lemma sub (S : A.Sub) [S.Linear k] (h : CountableRank k A) :
    CountableRank k S.dg :=
  of_injective (S.ι_linear k).map S.injective_ι h

lemma H (h : CountableRank k A) : CountableRank k A.H :=
  of_surjective (A.classMap_linear k).map A.surjective_classMap (h.sub A.cycles)

lemma iff_QI {i : ℤ} {f : A.Hom B i} (l : f.Linear k) (q : f.QI) :
    CountableRank k A.H ↔ CountableRank k B.H :=
  ⟨of_surjective l.H.map q.surjective, of_injective l.H.map q.injective⟩

end CountableRank

section

variable {k : Type} [Field k]
variable {A B C : DG} [Module k A] [A.Linear k] [Module k B] [B.Linear k]
  [Module k C] [C.Linear k]

lemma CountableRank.prod_H (h : CountableRank k A.H) (i : CountableRank k B.H) :
    CountableRank k (A.prod B).H :=
  of_injective (A.HProd_linear B k).map (A.bijective_HProd B).injective (h.prod i)

lemma CountableRank.raise_H (i : ℤ) :
    CountableRank k (A.raise i).H ↔ CountableRank k A.H :=
  iff_QI (A.lower_linear k i) (A.qi_lower i)

namespace DG.Triangle

variable {f : A.Hom B} {g : B.Hom C}
variable (s : Triangle f g) (hf : f.Linear k) (hg : g.Linear k)
include s hf hg

lemma countableRank_left (l : CountableRank k B.H) (r : CountableRank k C.H) :
    CountableRank k A.H :=
  CountableRank.of_exact (s.δ_linear hf hg).map hf.H.map s.les.left r l

lemma countableRank_middle (l : CountableRank k A.H) (r : CountableRank k C.H) :
    CountableRank k B.H :=
  CountableRank.of_exact hf.H.map hg.H.map s.les.middle l r

lemma countableRank_right (l : CountableRank k A.H) (r : CountableRank k B.H) :
    CountableRank k C.H :=
  CountableRank.of_exact hg.H.map (s.δ_linear hf hg).map s.les.right r l

end DG.Triangle
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
