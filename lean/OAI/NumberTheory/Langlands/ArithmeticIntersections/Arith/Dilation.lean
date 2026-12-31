module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor
public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Additive maps scaling degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

open scoped Ac

variable {R S : Arith} (m : AddMap R S)

/-- Subobject map, given volume comparison isomorphism. -/
abbrev subCmp (A : R.Bundle) (B : S.Bundle) (i : IsoA (m.c A.obj) B.obj) :
    A.Cut → B.Cut :=
  m.g.subVia (m.cmp A B i)

namespace Dilates

variable {m} {r : ℝ} (h : m.Dilates r)
include h

lemma rank_sub {X : R.G} {Y : S.G} (i : IsoA (m.g X) Y) (U : Sb X) :
    S.rank (m.g.subVia i U).obj = r * R.rank U.obj := by
  obtain ⟨j, _⟩ := m.exactG.carries_incl (rfl : m.g.subVia i U = _)
  exact (S.rank_iso j).symm.trans (h.rank _)

lemma deg_sub {X : R.C} {Y : S.C} (i : IsoA (m.c X) Y) (U : Sb X) :
    S.deg (m.c.subVia i U).obj = r * R.deg U.obj := by
  obtain ⟨j, _⟩ := m.exactC.carries_incl (rfl : m.c.subVia i U = _)
  exact (S.deg_iso j).symm.trans (h.deg _)

variable (A : R.Bundle) (B : S.Bundle) (i : IsoA (m.c A.obj) B.obj)
include i

lemma cmp_rank : B.rank = r * A.rank :=
  (S.rank_iso (m.cmp A B i)).symm.trans (h.rank _)

lemma cmp_deg : B.deg = r * A.deg :=
  (S.deg_iso i).symm.trans (h.deg _)

lemma of_neutral (hn : B.Neutral) : A.Neutral := by
  rw [Bundle.neutral_iff]
  refine ⟨(mul_eq_zero.mp ((h.cmp_deg A B i).symm.trans hn.deg)).resolve_left h.pos.ne', ?_⟩
  intro U
  have hx := hn.obj.nonpos (m.c.subVia i U)
  rw [h.deg_sub] at hx
  exact nonpos_of_mul_nonpos_right hx h.pos


/-- The generic comparison as a ranked-lattice homomorphism. -/
def hom : RankHom A.Cut B.Cut where
  toFun := m.subCmp A B i
  map_sup' := m.exactG.subVia_sup _
  map_inf' := m.exactG.subVia_inf _
  map_top' := m.g.subVia_top _
  map_bot' := m.g.subVia_bot _
  scale := r
  scale_nonneg := h.pos.le
  rk_apply' := h.rank_sub _

end Dilates
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

/-!
## Tensoring as additive map
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle)

lemma cmp_tensorLeft (B : R.Bundle) :
    A.tensorLeft.cmp B (A.tensor B) (.refl _) = .refl _ := by
  have eq : (A.tensorLeft.bundle B).iso = (A.tensor B).iso := IsoA.ext <| by
    change ((R.ηT.mul ..).inv ≫ₐ A.iso.hom ▷ₐ _) ≫ₐ A.gen ◁ₐ B.iso.hom =
      (R.ηT.mul ..).inv ≫ₐ A.iso.hom ⊗ₐ B.iso.hom
    rw [Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  apply IsoA.ext
  change (A.tensorLeft.bundle B).iso.inv ≫ₐ R.η.map (aid _) ≫ₐ _ = _
  rw [AF.map_aid, Mor.aid_seq, eq, IsoA.inv_hom]
  rfl

lemma dilates_tensorLeft (hn : A.Neutral) (hp : 0 < A.rank) :
    A.tensorLeft.Dilates A.rank where
  pos := hp
  rank X := R.rank_tensor _ _
  deg X := by
    change R.deg (A.obj ⊗ₒ X) = R.rank A.gen * _
    rw [R.deg_tensor, show R.rk A.obj = R.rank A.gen from R.rank_iso A.iso,
      show R.deg A.obj = 0 from hn.deg, zero_mul, add_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
