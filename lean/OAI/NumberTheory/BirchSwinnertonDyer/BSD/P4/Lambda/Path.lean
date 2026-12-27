module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Arithmetic keys

Words in the determinant of rational forms (`QForm`), paired with vectors of
real numbers indexed by places. The relation allows crossing any SES of
rational forms, with placewise effect on volumes paid into the vector.

The numerical class of the vector is invariant by the product formula. But
we also want to account for paths before taking numerical classes: equality
of keys amounts to the existence of an actual arithmetic path (finite
concatenation of SES steps) witnessing the transformation exactly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Limits P3.Vol SharedCat

namespace Key

variable (P : Probe) [P.Saturated]

abbrev Word := FreeAbelianGroup (QForm P) × (Place ℚ → ℝ)

def steps : AddSubgroup (Word P) :=
  .closure {w | ∃ (X Y Z : QForm P) (f : X ⟶ Y) (g : Y ⟶ Z),
    IsSES f g ∧ w =
      (FreeAbelianGroup.of Y - .of X - .of Z, fun v => (QForm.haar P v).ses f g)}

end Key

abbrev Key (P : Probe) [P.Saturated] := Key.Word P ⧸ Key.steps P

variable {P : Probe} [P.Saturated]

namespace Key

def pair : Word P →+ Key P :=
  QuotientAddGroup.mk' _

def mark (X : QForm P) : Key P :=
  pair (FreeAbelianGroup.of X, 0)

def entry : (Place ℚ → ℝ) →+ Key P :=
  pair.comp (.inr _ _)

theorem pair_zero_iff (w : Word P) : pair w = 0 ↔ w ∈ steps P :=
  QuotientAddGroup.eq_zero_iff _

variable {X Y Z : QForm P}

theorem rel {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    mark Y - mark X - mark Z + entry (fun v => (QForm.haar P v).ses f g) = 0 := by
  unfold mark
  change _ + pair (0, _) = 0
  rw [← map_sub, ← map_sub, ← map_add, pair_zero_iff]
  exact AddSubgroup.subset_closure ⟨X, Y, Z, f, g, h, by simp⟩

private theorem rel' (f : X ⟶ Y) [IsIso f] (h : IsZero Z) :
    mark Y - mark X + entry (fun v => (QForm.haar P v).iso f) =
      mark Z + entry (fun v => QForm.origin v Z) := by
  have s : IsSES f (0 : Y ⟶ Z) :=
    ⟨⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr (inferInstanceAs (Epi f))⟩,
      inferInstance, h.epi _⟩
  rw [show (fun v => (QForm.haar P v).iso f) =
    (fun v => (QForm.haar P v).ses f (0 : Y ⟶ Z)) + fun v => QForm.origin v Z from
    funext fun v => QForm.haar_iso_left v s (QForm.dim_zero h)]
  rw [map_add, ← add_assoc]
  congr 1
  rw [← sub_eq_zero, add_sub_right_comm]
  exact rel s

theorem rel_zero (h : IsZero X) : mark X + entry (fun v => QForm.origin v X) = 0 := by
  rw [← rel' (𝟙 X) h, sub_self, zero_add,
    show (fun v => (QForm.haar P v).iso (𝟙 X)) = 0 from
      funext fun v => (QForm.haar P v).iso_id trivial, map_zero]

theorem rel_iso (f : X ⟶ Y) [IsIso f] :
    mark Y - mark X + entry (fun v => (QForm.haar P v).iso f) = 0 := by
  rw [rel' f (isZero_zero _), rel_zero (isZero_zero _)]

end Key

/-- Forget the formal symbols and work modulo summable sum-zero vectors. -/
def reduce : Key P →+ Class :=
  QuotientAddGroup.lift (Key.steps P) (cl.toAddMonoidHom.comp (.snd _ _)) <| by
    rw [Key.steps, AddSubgroup.closure_le]
    rintro _ ⟨X, Y, Z, f, g, h, rfl⟩
    exact cl_zero_iff.mpr (QForm.sum_ses h)

lemma reduce_pair (w : Key.Word P) : reduce (Key.pair w) = cl w.2 :=
  rfl

lemma reduce_mark (X : QForm P) : reduce (Key.mark X) = 0 :=
  map_zero cl

lemma reduce_entry (a : Place ℚ → ℝ) : reduce (Key.entry (P := P) a) = cl a :=
  rfl

end BSD.P4.Lambda

/-!
## Path keys
-/

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Limits P3.Vol SharedCat

variable {P : Probe} [P.Saturated]

/-- A local identification at every place (not assumed to come from any
global map). -/
abbrev Path (X Y : QForm P) := ∀ v : Place ℚ, X.realize v ≅ Y.realize v

namespace Path

variable {X Y Z : QForm P}

/-- Target log-Haar origin minus transported source origin, i.e. the shift on
negative Haar lines (or shift **backwards** on positive Haar lines). -/
def shift (p : Path X Y) (v : Place ℚ) : ℝ :=
  logDet (p v).hom + QForm.origin v Y - QForm.origin v X

def key (p : Path X Y) : Key P :=
  Key.mark Y - Key.mark X + Key.entry p.shift

def val (p : Path X Y) : Class :=
  reduce p.key

lemma val_eq (p : Path X Y) : p.val = cl p.shift := by
  simp [val, key, reduce_mark, reduce_entry]

def refl (X : QForm P) : Path X X :=
  fun _ => Iso.refl _

def trans (p : Path X Y) (q : Path Y Z) : Path X Z :=
  fun v => p v ≪≫ q v

def symm (p : Path X Y) : Path Y X :=
  fun v => (p v).symm

def ofIso (e : X ≅ Y) : Path X Y :=
  fun v => (QForm.realizeFunctor P v).mapIso e

@[reassoc] lemma trans_hom (p : Path X Y) (q : Path Y Z) (v) :
    (p.trans q v).hom = (p v).hom ≫ (q v).hom := rfl

@[reassoc] lemma symm_hom (p : Path X Y) (v) :
    (p.symm v).hom = (p v).inv := rfl

@[reassoc] lemma ofIso_hom (e : X ≅ Y) (v) :
    (ofIso e v).hom = QForm.realizeMap v e.hom := rfl

lemma shift_refl : (refl X).shift = 0 := by
  funext v
  simp [shift, refl, (X.lc_realize v).logDet_id]

lemma shift_trans (p : Path X Y) (q : Path Y Z) :
    (p.trans q).shift = p.shift + q.shift := by
  funext v
  simp only [Pi.add_apply, shift, trans_hom, (X.lc_realize v).logDet_comp]
  ring

lemma shift_symm (p : Path X Y) : p.symm.shift = -p.shift := by
  rw [eq_neg_iff_add_eq_zero, ← shift_trans,
    show p.symm.trans p = refl Y from funext fun v => Iso.ext (p v).inv_hom_id,
    shift_refl]

lemma shift_ofIso (e : X ≅ Y) (v) :
    (ofIso e).shift v = (QForm.haar P v).iso e.hom :=
  (QForm.haar_iso _ _).symm

lemma key_refl : (refl X).key = 0 := by
  simp [key, shift_refl]

lemma key_trans (p : Path X Y) (q : Path Y Z) :
    (p.trans q).key = p.key + q.key := by
  rw [key, key, key, shift_trans, map_add]
  abel

lemma key_symm (p : Path X Y) : p.symm.key = -p.key := by
  rw [key, key, shift_symm, map_neg]
  abel

lemma key_ofIso (e : X ≅ Y) : (ofIso e).key = 0 := by
  rw [key, funext (shift_ofIso e)]
  exact Key.rel_iso _

variable {X' Y' Z' : QForm P}

/-- The key is invariant under rational change of both ends. -/
lemma key_eq (p : Path X Y) (q : Path X' Y') (a : X ≅ X') (b : Y ≅ Y')
    (h : ∀ v, (p v).hom ≫ QForm.realizeMap v b.hom =
      QForm.realizeMap v a.hom ≫ (q v).hom) :
    p.key = q.key := by
  rw [← add_zero p.key, ← key_ofIso b, ← key_trans,
    show p.trans (ofIso b) = (ofIso a).trans q from funext fun v => Iso.ext (h v),
    key_trans, key_ofIso, zero_add]

lemma key_eq_source (p : Path X Y) (q : Path X' Y) (a : X ≅ X')
    (h : ∀ v, QForm.realizeMap v a.hom ≫ (q v).hom = (p v).hom) :
    p.key = q.key := by
  rw [show p = (ofIso a).trans q from funext fun v => Iso.ext (h v).symm,
    key_trans, key_ofIso, zero_add]

variable (p : Path X X') (q : Path Y Y') (r : Path Z Z')
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
  (s : IsSES f g) (s' : IsSES f' g')

include s s'

theorem shift_ses (v)
    (hf : (p v).hom ≫ QForm.realizeMap v f' = QForm.realizeMap v f ≫ (q v).hom)
    (hg : (q v).hom ≫ QForm.realizeMap v g' = QForm.realizeMap v g ≫ (r v).hom) :
    q.shift v = p.shift v + r.shift v +
      (QForm.haar P v).ses f' g' - (QForm.haar P v).ses f g := by
  simp only [QForm.haar_ses, shift]
  linear_combination - (QForm.lc_ses P v s).defect_naturality
    (QForm.lc_ses P v s') _ _ _ hf hg

theorem key_ses
    (hf : ∀ v, (p v).hom ≫ QForm.realizeMap v f' = QForm.realizeMap v f ≫ (q v).hom)
    (hg : ∀ v, (q v).hom ≫ QForm.realizeMap v g' = QForm.realizeMap v g ≫ (r v).hom) :
    q.key = p.key + r.key := by
  have e : q.shift = p.shift + r.shift +
    (fun v => (QForm.haar P v).ses f' g') - (fun v => (QForm.haar P v).ses f g) :=
    funext fun v => shift_ses _ _ _ s s' v (hf v) (hg v)
  rw [key, key, key, e, map_sub, map_add, map_add]
  linear_combination (norm := abel) Key.rel s' - Key.rel s

end Path

end BSD.P4.Lambda

end OAI.NumberTheory.BirchSwinnertonDyer
