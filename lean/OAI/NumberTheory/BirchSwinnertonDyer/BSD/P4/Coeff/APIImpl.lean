module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Census.Census
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss

/-!
# Primary alphabet closure and countability

Low systems: closure follows separately for the two components: by local stability,
and by geometric realization identities. Countability is inherited from
countability up to isomorphism of the geometric generators, because at each
shape a system is determined by its Gaussian restriction and its integer
matrix for conjugation. For general primaries we use the inductive
criterion and `Census`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff

open Common

variable {A B C : Coeff}

private theorem geometric_of_kIso (h : A.Geometric) (e : A.KIso B) : B.Geometric := by
  obtain ⟨Y, a, M, hY, ⟨f⟩⟩ := h
  exact ⟨Y, a, M, hY, ⟨e.symm.trans f⟩⟩

private theorem geometric_sum (h : A.Geometric) (k : B.Geometric) :
    (A.sum B).Geometric := by
  obtain ⟨Y, a, M, hY, ⟨f⟩⟩ := h
  obtain ⟨Z, b, N, hZ, ⟨g⟩⟩ := k
  obtain ⟨W, c, P, hW, ⟨e⟩⟩ := M.cof_sum N
  exact ⟨W, c, P, hW, ⟨(f.sum g).trans (.ofIso e)⟩⟩

private theorem geometric_cartier (h : A.Geometric) : A.cartier.Geometric := by
  obtain ⟨Y, a, M, hY, ⟨f⟩⟩ := h
  obtain ⟨Z, b, N, hZ, ⟨e⟩⟩ := M.cof_cartier
  exact ⟨Z, b, N, hZ, ⟨f.cartier.trans (.ofIso e)⟩⟩

private theorem geometric_triv (ι : Shape) : (triv ι).Geometric := by
  obtain ⟨Y, M, hY, ⟨e⟩⟩ := OneMotive.cof_triv ι
  exact ⟨Y, ι, M, hY, ⟨.ofIso e⟩⟩

private def key (e : A.KIso C) :
    Σ s : Shape, Matrix s s ℤ × Matrix C.ι s ℤ :=
  ⟨A.ι, A.conj, e.matrix.val⟩

private theorem deter (e : A.KIso C) (f : B.KIso C) (h : key e = key f) : A = B := by
  obtain ⟨s, c, a, ha, ea⟩ := A
  obtain ⟨s', c', b, hb, eb⟩ := B
  obtain ⟨he, hh⟩ := Sigma.mk.inj h
  cases he
  obtain ⟨hc, hv⟩ := Prod.mk.inj (eq_of_heq hh)
  cases hc
  let A := mk s c a ha ea
  let B := mk s c b hb eb
  have heqv : A.IsEquivariant B 1 := by
    refine isEquivariant_iff.mpr ⟨?_, ?_⟩
    · rw [← f.matrix.inv_val, ← hv]
      exact f.inv.mul e.isKEquivariant
    · change c * 1 = 1 * c
      simp
  change A = B
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  have hv := (heqv ℓ g).symm
  rwa [Matrix.castInt_one, Matrix.one_mul, Matrix.mul_one] at hv

private theorem countable_kIso (C : Coeff) :
    Set.Countable { A : Coeff | Nonempty (A.KIso C) } := by
  let S := { A : Coeff // Nonempty (A.KIso C) }
  let f (X : S) := key (Classical.choice X.2)
  exact Function.Injective.countable (f := f) (fun _ _ h => Subtype.ext (deter _ _ h))

private theorem countable_geometric : Set.Countable { A : Coeff | A.Geometric } := by
  obtain ⟨S, hS, h⟩ := OneMotive.cof_countable
  refine (hS.biUnion (fun C _ => countable_kIso C)).mono ?_
  rintro A ⟨Y, a, M, hY, ⟨f⟩⟩
  obtain ⟨C, hC, ⟨e⟩⟩ := h Y a M hY
  exact Set.mem_biUnion hC ⟨f.trans (.ofIso e)⟩

namespace LowImpl

public theorem of_iso (h : A.IsLow) (f : A ≅ B) : B.IsLow :=
  isLow_iff.mpr ⟨h.effective.of_iso f, geometric_of_kIso h.geometric (.ofIso f)⟩

public theorem sum (h : A.IsLow) (k : B.IsLow) : (A.sum B).IsLow :=
  isLow_iff.mpr ⟨h.effective.sum k.effective, geometric_sum h.geometric k.geometric⟩

public theorem cartier (h : A.IsLow) : A.cartier.IsLow :=
  isLow_iff.mpr ⟨h.effective.cartier, geometric_cartier h.geometric⟩

public theorem triv (ι : Shape) : (Coeff.triv ι).IsLow :=
  isLow_iff.mpr ⟨.trivial _, geometric_triv _⟩

public theorem tate : Coeff.tate.IsLow := by
  rw [← cartier_unit]
  exact cartier (triv _)

end LowImpl

namespace APIImpl

public theorem of_iso (h : A.IsPrimary) (f : A ≅ B) : B.IsPrimary :=
  isPrimary_open.mpr (.iso (isPrimary_open.mp h) f)

public theorem sum (h : A.IsPrimary) (k : B.IsPrimary) : (A.sum B).IsPrimary :=
  isPrimary_open.mpr (.sum (isPrimary_open.mp h) (isPrimary_open.mp k))

public theorem triv (ι : Shape) : (Coeff.triv ι).IsPrimary :=
  (LowImpl.triv _).isPrimary

public theorem tate : Coeff.tate.IsPrimary := by
  exact LowImpl.tate.isPrimary

public theorem countable : Countable Primary := by
  have : Countable { A // PrimImpl.IsPrimary A } :=
    Census.count (countable_geometric.mono fun _ h => IsLow.geometric h) countable_kIso
  let f : Primary → { A // PrimImpl.IsPrimary A } := fun V =>
    ⟨V.obj, isPrimary_open.mp V.property⟩
  exact Function.Injective.countable (f := f) (fun _ _ h =>
    ObjectProperty.FullSubcategory.ext (congrArg Subtype.val h))

end BSD.P4.Coeff.APIImpl

end OAI.NumberTheory.BirchSwinnertonDyer
