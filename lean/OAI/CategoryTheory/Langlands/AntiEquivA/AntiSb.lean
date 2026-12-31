module

public import OAI.CategoryTheory.Langlands.ContraOp
public import OAI.NumberTheory.Langlands.EquivExact
public import OAI.NumberTheory.Langlands.OpSb
import OAI.NumberTheory.Langlands.AbelOp

/-!
# Subobjects under an anti-equivalence
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.AntiEquivA

open NumberTheory.Langlands

variable {C : Ac} {D : Ac} [Abel C] [Abel D]
  (e : AntiEquivA C D) {X Y Z : C}

open scoped Ac

/-- Annihilator. -/
def cut (S : Sb X) : Sb (e.f X) := (e.f.map S.proj).range

theorem cut_eq_sub [Abel C.op] (S : Sb X) : e.cut S = e.f.fromOp.sub S.op := by
  rw [S.op_eq_range]
  exact (e.fromOp.exact.sub_range S.proj.op).symm

theorem cut_ker (f : Mor X Y) : e.cut f.ker = (e.f.map f).range := by
  rw [cut_eq_sub, Sb.op_ker]
  exact e.fromOp.exact.sub_range f.op

theorem cut_range (f : Mor X Y) : e.cut f.range = (e.f.map f).ker := by
  rw [cut_eq_sub, Sb.op_range]
  exact e.fromOp.exact.sub_ker f.op

theorem cut_push (f : Mor X Y) (S : Sb X) :
    e.cut (f.push S) = (e.f.map f).pull (e.cut S) := by
  rw [cut_eq_sub, cut_eq_sub, Sb.op_push]
  exact e.fromOp.exact.sub_pull f.op S.op

theorem cut_pull (f : Mor X Y) (S : Sb Y) :
    e.cut (f.pull S) = (e.f.map f).push (e.cut S) := by
  rw [cut_eq_sub, cut_eq_sub, Sb.op_pull]
  exact e.fromOp.exact.sub_push f.op S.op

theorem cut_le_cut {S T : Sb X} : e.cut S ≤ e.cut T ↔ T ≤ S := by
  rw [cut_eq_sub, cut_eq_sub]
  exact (e.fromOp.faithful.sub_le_sub).trans Sb.op_le_op

theorem symm_cut_cut (S : Sb X) :
    e.symm.cut (e.cut S) = (e.fg.app X).hom.push S := by
  rw [← S.range_incl, cut_range, cut_ker, ← Mor.range_seq, e.fg.natural,
    (e.fg.app S.obj).hom_epic.range_seq]
  rfl

theorem cut_surjective : Function.Surjective (e.cut (X := X)) := by
  intro T
  obtain ⟨S, h⟩ := (e.fromOp.sub X.op).surjective T
  refine ⟨S.unop, ?_⟩
  erw [cut_eq_sub]
  exact (congrArg (e.f.fromOp.sub (X := X.op)) S.op_unop).trans h

def cutEquiv (X : C) : Sb X ≃o (Sb (e.f X))ᵒᵈ where
  toFun S := e.cut S
  invFun T := (e.fg.app X).hom.pull (e.symm.cut T)
  left_inv S := by
    dsimp only
    rw [symm_cut_cut, (e.fg.app X).hom_monic.pull_push]
  right_inv := by
    intro T
    obtain ⟨S, h⟩ := e.cut_surjective T
    subst T
    dsimp only
    rw [symm_cut_cut, (e.fg.app X).hom_monic.pull_push]
  map_rel_iff' := e.cut_le_cut

theorem cut_injective : Function.Injective (e.cut (X := X)) :=
  (e.cutEquiv X).injective

@[simp] theorem cut_bot : e.cut (⊥ : Sb X) = ⊤ :=
  (e.cutEquiv X).map_bot

@[simp] theorem cut_top : e.cut (⊤ : Sb X) = ⊥ :=
  (e.cutEquiv X).map_top

@[simp] theorem cut_inf (S T : Sb X) : e.cut (S ⊓ T) = e.cut S ⊔ e.cut T :=
  (e.cutEquiv X).map_inf S T

@[simp] theorem cut_sup (S T : Sb X) : e.cut (S ⊔ T) = e.cut S ⊓ e.cut T :=
  (e.cutEquiv X).map_sup S T

theorem exact_iff {f : Mor X Y} {g : Mor Y Z} :
    ExactA (e.f.map g) (e.f.map f) ↔ ExactA f g := by
  rw [← ExactA.op_iff (f := f)]
  exact ⟨e.fromOp.faithful.of_map_exact, e.fromOp.exact.map_exact⟩

theorem short_iff {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA (e.f.map g) (e.f.map f) ↔ ShortExactA f g := by
  rw [← ShortExactA.op_iff (f := f)]
  exact ⟨e.fromOp.faithful.of_map_shortExact, fun h => e.fromOp.exact h⟩

theorem monic_iff {f : Mor X Y} : (e.f.map f).Monic ↔ f.Epic := by
  rw [← f.monic_op]
  exact ⟨e.fromOp.faithful.of_map_monic, e.fromOp.exact.map_monic⟩

theorem epic_iff {f : Mor X Y} : (e.f.map f).Epic ↔ f.Monic := by
  rw [← f.epic_op]
  exact ⟨e.fromOp.faithful.of_map_epic, e.fromOp.exact.map_epic⟩

theorem cut_eq_ker (S : Sb X) : e.cut S = (e.f.map S.incl).ker := by
  rw [← cut_range, S.range_incl]

def cutObjIso (S : Sb X) : IsoA (e.f S.quot) (e.cut S).obj :=
  (e.monic_iff.mpr S.proj_epic).iso (e.cut S).incl_monic
    (by rw [Sb.range_incl]; rfl)

@[simp] theorem cutObjIso_incl (S : Sb X) :
    (e.cutObjIso S).hom ≫ₐ (e.cut S).incl = e.f.map S.proj := Mor.Monic.iso_hom ..

def cutQuotIso (S : Sb X) : IsoA (e.f S.obj) (e.cut S).quot :=
  (e.epic_iff.mpr S.incl_monic).iso (e.cut S).proj_epic
    (by rw [Sb.ker_proj, ← cut_eq_ker])

@[simp] theorem incl_cutQuotIso (S : Sb X) :
    e.f.map S.incl ≫ₐ (e.cutQuotIso S).hom = (e.cut S).proj := Mor.Epic.iso_hom ..

end OAI.CategoryTheory.Langlands.AntiEquivA
