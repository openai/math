module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Projection of a star

Difference of section lengths computes intersection length of an exit
image with a target. The target need not itself be a template.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (s : Kit) {ι I : Type} [Fintype ι] [Fintype I] {P : Pins I} {Y : s.N.Ob}
  (v : Ind I) (k : ℕ) (p : Pens ι (Term s P Y)) (lo : ι → ℝ) (l r : ℝ)

/-- Image at a designated window. -/
def starImage : Term s P (Y * s.window v k l r) :=
  (s.star v k p lo).map _ (Y.id * s.project v k l r)


lemma len_map_inf {C : Sheet} [C.Length] (f : C.Arr) (U B : C.Cut) :
    len (f.map U ⊓ B) = len (U ⊓ f.comap B) - len (U ⊓ f.comap ⊥) := by
  rw [← f.map_inf_comap, eq_sub_iff_add_eq, f.comap_bot]
  have h := f.len_map_add (U := U ⊓ f.comap B)
    (inf_le_right.trans (f.comap_le_full B))
  rwa [inf_assoc, inf_eq_right.mpr (f.ker_le_comap B)] at h

lemma len_starImage_inf
    (hw : s.project v k l r :ₒ s.full v k ⟶ s.window v k l r)
    (c : Ctx P) (B : s.N.Cut) :
    let f := (c.board s).id * (Y.id * s.project v k l r)
    len ((s.starImage v k p lo l r).eval c ⊓ B) =
      len ((s.star v k p lo).eval c ⊓ f.comap B) -
      len ((s.star v k p lo).eval c ⊓ f.comap ⊥) := by
  have hid : Y.id :ₒ Y ⟶ Y := ⟨rfl, rfl⟩
  dsimp only
  rw [starImage, Term.eval_map _ _ (hid.mul hw), len_map_inf]


lemma star_push (mass : ℝ) (T : Term s P Y) :
    s.star v k (p.push mass T) (Sum.elim lo (fun _ => l)) =
      s.star v k p lo ⊓ s.constraint v k l (l + mass) T := by
  rw [star, star, inf_assoc]
  congr 1
  apply eq_of_forall_le_iff
  intro U
  simp [Finset.le_inf_iff, Sum.forall, Pens.push, Pens.append, Pens.single]

lemma eval_star_push {mass : ℝ} (hr : l + mass = r)
    (hw : s.project v k l r :ₒ s.full v k ⟶ s.window v k l r)
    (T : Term s P Y) (c : Ctx P) :
    (s.star v k (p.push mass T) (Sum.elim lo (fun _ => l))).eval c =
      (s.star v k p lo).eval c ⊓ ((c.board s).id * (Y.id * s.project v k l r)).comap
        (T.eval c * (s.window v k l r).full) := by
  have hid : Y.id :ₒ Y ⟶ Y := ⟨rfl, rfl⟩
  rw [star_push, hr, constraint, Term.eval_inf, Term.eval_comap _ _ (hid.mul hw),
    Term.eval_amp, ← inf_assoc, inf_eq_left.mpr (Term.eval_le _ _)]


lemma len_starImage_inf_amp {mass : ℝ} (hr : l + mass = r)
    (hw : s.project v k l r :ₒ s.full v k ⟶ s.window v k l r)
    (T : Term s P Y) (c : Ctx P) :
    len (((s.starImage v k p lo l r) ⊓ (T.amp (s.window v k l r))).eval c) =
      len ((s.star v k (p.push mass T) (Sum.elim lo (fun _ => l))).eval c) -
      len ((s.star v k (p.push mass ⊥) (Sum.elim lo (fun _ => l))).eval c) := by
  rw [Term.eval_inf, Term.eval_amp, s.eval_star_push v k p lo l r hr hw,
    s.eval_star_push v k p lo l r hr hw, Term.eval_bot, Rectangle.bot_mul]
  exact s.len_starImage_inf v k p lo l r hw _ _

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
