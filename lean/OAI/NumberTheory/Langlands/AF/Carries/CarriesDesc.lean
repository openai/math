module

public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.AFBasic

/-! Carrying a square over an epimorphism. -/

public section

namespace OAI.NumberTheory.Langlands.AF.Carries

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}
  {X Y Z : C} {X' Y' Z' : D}
  {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'}
  {p : Mor X Y} {p' : Mor X' Y'} {q : Mor X Z} {q' : Mor X' Z'}
  {f : Mor Y Z} {f' : Mor Y' Z'}

omit [Abel C] in
lemma desc (hp : F.Carries i j p p') (hq : F.Carries i k q q')
    (hpe : (F.map p).Epic) (hf : p ≫ₐ f = q) (hf' : p' ≫ₐ f' = q') :
    F.Carries j k f f' := by
  rw [Carries, ← hpe.cancel, ← Mor.seq_assoc, ← map_seq, hf,
    ← Mor.seq_assoc, hp.comm, Mor.seq_assoc, hf', hq.comm]

lemma desc_exists_iff (hp : F.Carries i j p p') (hq : F.Carries i k q q')
    (he : F.Exact) (hf : F.Faithful) (hpe : p.Epic) (hpe' : p'.Epic) :
    (∃ f, p ≫ₐ f = q) ↔ (∃ f', p' ≫ₐ f' = q') := by
  constructor
  · rintro ⟨f, rfl⟩
    apply hpe'.exists_desc
    rw [← hp.subVia_ker he, ← hq.subVia_ker he, hf.subVia_le_iff]
    exact Mor.ker_le_seq ..
  · rintro ⟨f', rfl⟩
    apply hpe.exists_desc
    rw [← hf.subVia_le_iff i, hp.subVia_ker he, hq.subVia_ker he]
    exact Mor.ker_le_seq ..

end OAI.NumberTheory.Langlands.AF.Carries
