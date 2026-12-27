module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Length below a finite ceiling

In a category with extended length, we often need ordinary length or
gap topology on subobjects of a finite-length object. To realize them
transparently in a common, possibly infinite-length ambient, use
`UnderRoof R`, where `R : Roof X` bundles the finite subobject `R.cut`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

universe v u

namespace BSD.SharedCat
variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X Y : C}

/-- A finite-length subobject. -/
@[ext (flat := false)]
structure Roof (X : C) where
  cut : Subobject X
  finite : esize cut ≠ ∞

/-- Subobjects below a finite roof, as a type in its own right. -/
def UnderRoof (R : Roof X) := ↥(Set.Iic R.cut)

namespace UnderRoof

variable {R : Roof X}

def cut (x : UnderRoof R) : Subobject X := x.1

lemma below (x : UnderRoof R) : x.cut ≤ R.cut := x.2

variable [SubobjectComplete C]

instance (R : Roof X) : CompleteLattice (UnderRoof R) :=
  inferInstanceAs (CompleteLattice ↥(Set.Iic R.cut))

omit [SubobjectComplete C] in
@[ext]
lemma ext {x y : UnderRoof R} (h : x.cut = y.cut) : x = y := Subtype.ext h

omit [SubobjectComplete C] in
@[simp] lemma cut_mk (S : Subobject X) (h : S ≤ R.cut) :
    cut (R := R) ⟨S,h⟩ = S := rfl

lemma le_iff {x y : UnderRoof R} : x ≤ y ↔ x.cut ≤ y.cut := Iff.rfl

@[simp] lemma cut_bot : (⊥ : UnderRoof R).cut = ⊥ := rfl
@[simp] lemma cut_top : (⊤ : UnderRoof R).cut = R.cut := rfl
@[simp] lemma cut_inf (x y : UnderRoof R) : (x ⊓ y).cut = x.cut ⊓ y.cut := rfl
@[simp] lemma cut_sup (x y : UnderRoof R) : (x ⊔ y).cut = x.cut ⊔ y.cut := rfl

variable {ι : Sort*}

@[simp] lemma cut_iSup (f : ι → UnderRoof R) :
    (⨆ i, f i).cut = ⨆ i, (f i).cut :=
  Set.Iic.coe_iSup f

lemma cut_iInf' (f : ι → UnderRoof R) :
    (⨅ i, f i).cut = R.cut ⊓ ⨅ i, (f i).cut :=
  Set.Iic.coe_iInf f

@[simp] lemma cut_iInf [h : Nonempty ι] (f : ι → UnderRoof R) :
    (⨅ i, f i).cut = ⨅ i, (f i).cut := by
  rw [cut_iInf']
  obtain ⟨i⟩ := h
  exact inf_eq_right.mpr ((iInf_le _ i).trans (f i).below)

end UnderRoof

/-- Ordinary-real value of extended size (use on finite subobjects). -/
def rsize (S : Subobject X) : ℝ := (esize S).toReal

variable {S T : Subobject X}

lemma rsize_nonneg (S : Subobject X) : 0 ≤ rsize S := ENNReal.toReal_nonneg

lemma ofReal_rsize (h : esize S ≠ ∞) : ENNReal.ofReal (rsize S) = esize S :=
  ENNReal.ofReal_toReal h

open Subobject CategoryTheory.Limits

-- Minimal modular identity from image and kernel lengths.
private lemma mono_push_size (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    esize (push f S) = esize S :=
  erk_of_mono (S.arrow ≫ f)

private lemma proj_split (S T : Subobject X) :
    esize (S ⊓ T) + esize (push T.proj S) = esize S := by
  have h := esize_kernel_add_erk (S.arrow ≫ T.proj)
  rw [← mono_push_size S.arrow, ← pull_bot, pull_comp, pull_proj_bot, push_pull,
    ← push_top, push_arrow_top] at h
  exact h

private lemma modular_aux (S T : Subobject X) :
    esize (S ⊓ T) + esize (S ⊔ T) = esize S + esize T := by
  have : push T.proj T = ⊥ := by rw [← le_bot_iff, push_le_iff_le_pull, pull_proj_bot]
  rw [← proj_split (S ⊔ T) T, inf_eq_right.mpr (le_sup_right : T ≤ S ⊔ T), push_sup, this, sup_bot_eq,
    add_comm (esize T), ← add_assoc, proj_split]

lemma roof_down (h : S ≤ T) (ht : esize T ≠ ∞) : esize S ≠ ∞ :=
  ne_top_of_le_ne_top ht (esize_mono h)

lemma roof_sup (hs : esize S ≠ ∞) (ht : esize T ≠ ∞) :
    esize (S ⊔ T) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs,ht⟩)
    (by rw [← modular_aux]; exact le_add_self)

lemma roof_bot (X : C) : esize (⊥ : Subobject X) ≠ ∞ := by simp

@[simp] lemma rsize_bot (X : C) : rsize (⊥ : Subobject X) = 0 := by simp [rsize]

lemma rsize_mono (h : S ≤ T) (ht : esize T ≠ ∞) : rsize S ≤ rsize T :=
  ENNReal.toReal_mono ht (esize_mono h)

lemma rsize_lt (h : S < T) (ht : esize T ≠ ∞) : rsize S < rsize T :=
  (ENNReal.toReal_lt_toReal (roof_down h.le ht) ht).mpr (lt_of_not_ge fun g =>
    h.ne (eq_of_le_of_esize_le h.le g (roof_down h.le ht)))

lemma eq_of_rsize (h : S ≤ T) (ht : esize T ≠ ∞) (e : rsize T ≤ rsize S) : S = T :=
  h.eq_or_lt.resolve_right fun g => (rsize_lt g ht).not_ge e

lemma rsize_modular (hs : esize S ≠ ∞) (ht : esize T ≠ ∞) :
    rsize (S ⊓ T) + rsize (S ⊔ T) = rsize S + rsize T := by
  rw [rsize, rsize, ← ENNReal.toReal_add (roof_down inf_le_left hs) (roof_sup hs ht),
    modular_aux, ENNReal.toReal_add hs ht]; rfl

lemma roof_push (f : X ⟶ Y) (hs : esize S ≠ ∞) : esize (push f S) ≠ ∞ :=
  ne_top_of_le_ne_top hs (erk_le_elen_source (S.arrow ≫ f))

lemma rsize_push_le (f : X ⟶ Y) (hs : esize S ≠ ∞) :
    rsize (push f S) ≤ rsize S :=
  ENNReal.toReal_mono hs (erk_le_elen_source (S.arrow ≫ f))

lemma rsize_push_of_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    rsize (push f S) = rsize S :=
  congrArg _ (mono_push_size f S)

namespace UnderRoof

lemma finite {R : Roof X} (x : UnderRoof R) : esize x.cut ≠ ∞ :=
  roof_down x.below R.finite

variable [SubobjectComplete C] (R : Roof X)

lemma isSize : IsSize (fun x : UnderRoof R => rsize x.cut) where
  bot := rsize_bot X
  strictMono := fun _ y h => rsize_lt h y.finite
  modular x y := rsize_modular x.finite y.finite

instance : MetricSpace (UnderRoof R) := (isSize R).metricSpace
instance : LengthLattice (UnderRoof R) := (isSize R).lengthLattice

lemma size_eq {R : Roof X} (x : UnderRoof R) :
    size x = rsize x.cut := rfl

end UnderRoof

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
