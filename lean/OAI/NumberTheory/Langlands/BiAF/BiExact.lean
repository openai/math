module

public import OAI.NumberTheory.Langlands.BiAF
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFBasic

/-! # Exact bifunctors and rectangles -/

public section

namespace OAI.NumberTheory.Langlands.BiAF

open scoped Ac

variable {C D E : Ac} {X X' : C} {Y Y' : D}

lemma right_left_map (F : BiAF C D E) (f : Mor X X') (g : Mor Y Y') :
    (F.right Y).map f ≫ₐ (F.left X').map g = F.map f g := by
  change F.map f (aid Y) ≫ₐ F.map (aid X') g = _
  rw [← F.map_seq, Mor.seq_aid, Mor.aid_seq]

lemma left_right_map (F : BiAF C D E) (f : Mor X X') (g : Mor Y Y') :
    (F.left X).map g ≫ₐ (F.right Y').map f = F.map f g :=
  F.flip.right_left_map g f

variable [Abel C] [Abel D] [Abel E]

structure Exact (F : BiAF C D E) : Prop where
  left : ∀ X, (F.left X).Exact
  right : ∀ Y, (F.right Y).Exact

namespace Exact

variable {F : BiAF C D E} (h : F.Exact)
include h

lemma flip : F.flip.Exact :=
  ⟨h.right, h.left⟩

lemma map_epic {f : Mor X X'} {g : Mor Y Y'} (hf : f.Epic) (hg : g.Epic) :
    (F.map f g).Epic := by
  rw [← F.right_left_map]
  exact ((h.right _).map_epic hf).seq ((h.left _).map_epic hg)

lemma map_monic {f : Mor X X'} {g : Mor Y Y'} (hf : f.Monic) (hg : g.Monic) :
    (F.map f g).Monic := by
  rw [← F.right_left_map]
  exact ((h.right _).map_monic hf).seq ((h.left _).map_monic hg)

lemma push_left_of_epic {f : Mor X X'} (hf : f.Epic) (T : Sb Y) :
    ((F.right Y).map f).push ((F.left X).sub T) = (F.left X').sub T := by
  rw [← T.range_incl, (h.left _).sub_range, (h.left _).sub_range,
    ← Mor.range_seq, F.left_right_map, ← F.right_left_map,
    ((h.right _).map_epic hf).range_seq]

lemma pull_left_of_monic {f : Mor X X'} (hf : f.Monic) (T : Sb Y) :
    ((F.right Y).map f).pull ((F.left X').sub T) = (F.left X).sub T := by
  rw [← T.ker_proj, (h.left _).sub_ker, (h.left _).sub_ker,
    ← Mor.ker_seq, F.right_left_map, ← F.left_right_map,
    ((h.right _).map_monic hf).ker_seq]

lemma pull_left (f : Mor X X') (T : Sb Y) :
    ((F.right Y).map f).pull ((F.left X').sub T) =
      (F.right Y).sub f.ker ⊔ (F.left X).sub T := by
  rw [← f.factor_incl, AF.map_seq, Mor.seq_pull, h.pull_left_of_monic (Sb.incl_monic _),
    ← h.push_left_of_epic f.factor_epic, Mor.pull_push, (Sb.incl_monic _).ker_seq,
    (h.right _).sub_ker, sup_comm]

lemma push_left (f : Mor X X') (T : Sb Y) :
    ((F.right Y).map f).push ((F.left X).sub T) =
      (F.right Y).sub f.range ⊓ (F.left X').sub T := by
  rw [← f.factor_incl, AF.map_seq, Mor.seq_push, h.push_left_of_epic f.factor_epic,
    ← h.pull_left_of_monic f.range.incl_monic, Mor.push_pull, f.factor_epic.range_seq,
    (h.right _).sub_range, inf_comm]

lemma pull_right (g : Mor Y Y') (S : Sb X) :
    ((F.left X).map g).pull ((F.right Y').sub S) =
      (F.left X).sub g.ker ⊔ (F.right Y).sub S :=
  h.flip.pull_left g S

lemma push_right (g : Mor Y Y') (S : Sb X) :
    ((F.left X).map g).push ((F.right Y).sub S) =
      (F.left X).sub g.range ⊓ (F.right Y').sub S :=
  h.flip.push_left g S

lemma ker_map (f : Mor X X') (g : Mor Y Y') :
    (F.map f g).ker = (F.right Y).sub f.ker ⊔ (F.left X).sub g.ker := by
  rw [← F.right_left_map, Mor.ker_seq, ← (h.left _).sub_ker, h.pull_left]

lemma range_map (f : Mor X X') (g : Mor Y Y') :
    (F.map f g).range = (F.right Y').sub f.range ⊓ (F.left X').sub g.range := by
  rw [← F.left_right_map, Mor.range_seq, ← (h.left _).sub_range, h.push_left]

lemma pull_sup (f : Mor X X') (g : Mor Y Y') (S : Sb X') (T : Sb Y') :
    (F.map f g).pull ((F.right Y').sub S ⊔ (F.left X').sub T) =
      (F.right Y).sub (f.pull S) ⊔ (F.left X).sub (g.pull T) := by
  rw [← S.ker_proj, ← T.ker_proj, ← h.ker_map, ← Mor.ker_seq,
    ← F.map_seq, h.ker_map, Mor.ker_seq, Mor.ker_seq]

lemma push_inf (f : Mor X X') (g : Mor Y Y') (S : Sb X) (T : Sb Y) :
    (F.map f g).push ((F.right Y).sub S ⊓ (F.left X).sub T) =
      (F.right Y').sub (f.push S) ⊓ (F.left X').sub (g.push T) := by
  rw [← S.range_incl, ← T.range_incl, ← h.range_map, ← Mor.range_seq,
    ← F.map_seq, h.range_map, Mor.range_seq, Mor.range_seq]

lemma push_map_right (f : Mor X X') {g : Mor Y Y'} (hg : g.Epic) (S : Sb X) :
    (F.map f g).push ((F.right Y).sub S) = (F.right Y').sub (f.push S) := by
  rw [← F.right_left_map, Mor.seq_push, ← (h.right _).sub_push]
  exact h.flip.push_left_of_epic hg _

end Exact

end OAI.NumberTheory.Langlands.BiAF
