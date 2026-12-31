module

public import OAI.NumberTheory.Langlands.AF.AbelCarries
public import OAI.NumberTheory.Langlands.MonoidalStructure
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Transport up to isomorphism by tensor functors. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

section

variable {C D : Ac} [SemTensor C] [SemTensor D] {F : AF C D} (s : F.SemMonoidal)
  {X Y Z A B : C} {X' Y' Z' A' B' : D}

/-- Comparison at a tensor product. -/
def SemMonoidal.cmul (i : IsoA (F X) X') (j : IsoA (F Y) Y') :
    IsoA (F (X ⊗ₒ Y)) (X' ⊗ₒ Y') :=
  (s.mul X Y).symm.trans (i.tensor j)

lemma Carries.tensor {i : IsoA (F X) X'} {j : IsoA (F Y) Y'}
    {k : IsoA (F A) A'} {l : IsoA (F B) B'}
    {f : Mor X Y} {g : Mor A B} {f' : Mor X' Y'} {g' : Mor A' B'}
    (hf : F.Carries i j f f') (hg : F.Carries k l g g') :
    F.Carries (s.cmul i k) (s.cmul j l) (f ⊗ₐ g) (f' ⊗ₐ g') := by
  change F.map _ ≫ₐ (s.mul ..).inv ≫ₐ j.hom ⊗ₐ l.hom =
    ((s.mul ..).inv ≫ₐ i.hom ⊗ₐ k.hom) ≫ₐ _
  rw [← Mor.seq_assoc, IsoA.inv_natural (s.mul_nat f g), Mor.seq_assoc, Mor.seq_assoc,
    tMap_seq_tMap, hf.comm, hg.comm, tMap_seq]

namespace SemMonoidal

variable (i : IsoA (F X) X') (j : IsoA (F Y) Y') (k : IsoA (F Z) Z')

omit [SemTensor C] [SemTensor D] in
private lemma carries_iff (f : Mor X Y) (f' : Mor X' Y') :
    F.Carries i j f f' ↔ f' ≫ₐ j.inv = i.inv ≫ₐ F.map f :=
  ⟨Carries.inv_comm, IsoA.inv_natural (e := i.symm) (e' := j.symm)⟩

lemma carries_assoc :
    F.Carries (s.cmul (s.cmul i j) k) (s.cmul i (s.cmul j k))
      (tAssoc ..).hom (tAssoc ..).hom := by
  rw [carries_iff]
  simp only [cmul, IsoA.trans_inv, IsoA.tensor_inv, IsoA.symm_inv]
  rw [show i.inv ⊗ₐ (j.inv ⊗ₐ k.inv ≫ₐ _) =
        i.inv ⊗ₐ j.inv ⊗ₐ k.inv ≫ₐ F X ◁ₐ (s.mul Y Z).hom by rw [tMap_seq_tMap, Mor.seq_aid],
      show (i.inv ⊗ₐ j.inv ≫ₐ _) ⊗ₐ k.inv =
        (i.inv ⊗ₐ j.inv) ⊗ₐ k.inv ≫ₐ (s.mul X Y).hom ▷ₐ F Z by rw [tMap_seq_tMap, Mor.seq_aid]]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc, s.assoc]

lemma carries_braid :
    F.Carries (s.cmul i j) (s.cmul j i) (tBraid ..).hom (tBraid ..).hom := by
  rw [carries_iff]
  simp only [cmul, IsoA.trans_inv, IsoA.tensor_inv, IsoA.symm_inv]
  rw [← Mor.seq_assoc, ← tBraid_nat, Mor.seq_assoc, Mor.seq_assoc, s.braid]

end SemMonoidal
end

namespace Monoidal

variable {C D : Ac} [Tensor C] [Tensor D] {F : AF C D} (s : F.Monoidal)
  {X : C} {X' : D} (i : IsoA (F X) X')

lemma carries_lunit :
    F.Carries (s.cmul s.unit.symm i) i (tLUnit _).hom (tLUnit _).hom := by
  rw [SemMonoidal.carries_iff]
  change _ = (s.unit.hom ⊗ₐ i.inv ≫ₐ (s.mul ..).hom) ≫ₐ _
  rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, s.lunit, tLUnit_nat]

lemma carries_runit :
    F.Carries (s.cmul i s.unit.symm) i (tRUnit _).hom (tRUnit _).hom := by
  rw [SemMonoidal.carries_iff]
  change _ = (i.inv ⊗ₐ s.unit.hom ≫ₐ (s.mul ..).hom) ≫ₐ _
  rw [← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, s.runit, tRUnit_nat]

end Monoidal
end OAI.NumberTheory.Langlands.AF
