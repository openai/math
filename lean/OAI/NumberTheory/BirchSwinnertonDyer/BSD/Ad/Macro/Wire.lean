module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Morphisms of label families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Function

namespace BSD.Ad.Macro

variable {I : Type}

abbrev Pair (X Y : I → Type) := fun i => X i × Y i

abbrev Wire (X Y : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] :=
  ∀ i, X i →+ Y i

variable {X Y Z V : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (V i)]

namespace Wire

def id (X : I → Type) [∀ i, AddCommGroup (X i)] : Wire X X :=
  fun _ => AddMonoidHom.id _

def comp (g : Wire Y Z) (f : Wire X Y) : Wire X Z :=
  fun i => (g i).comp (f i)

def fst : Wire (Pair X Y) X := fun _ => AddMonoidHom.fst _ _
def snd : Wire (Pair X Y) Y := fun _ => AddMonoidHom.snd _ _
def inl : Wire X (Pair X Y) := fun _ => AddMonoidHom.inl _ _
def inr : Wire Y (Pair X Y) := fun _ => AddMonoidHom.inr _ _

def pair (f : Wire X Y) (g : Wire X Z) : Wire X (Pair Y Z) :=
  fun i => (f i).prod (g i)

def diag : Wire X (Pair X X) := pair (id X) (id X)
def diff : Wire (Pair X X) X := fst - snd

def prod (f : Wire X Y) (g : Wire Z V) : Wire (Pair X Z) (Pair Y V) :=
  pair (f.comp fst) (g.comp snd)

variable (i : I)

@[simp] lemma id_apply (x : X i) : id X i x = x := rfl
@[simp] lemma comp_apply (g : Wire Y Z) (f : Wire X Y) (x : X i) :
    g.comp f i x = g i (f i x) := rfl

@[simp] lemma fst_apply (x : Pair X Y i) : fst i x = x.1 := rfl
@[simp] lemma snd_apply (x : Pair X Y i) : snd i x = x.2 := rfl
@[simp] lemma inl_apply (x : X i) : (inl i x : Pair X Y i) = (x,0) := rfl
@[simp] lemma inr_apply (y : Y i) : (inr i y : Pair X Y i) = (0,y) := rfl

@[simp] lemma pair_apply (f : Wire X Y) (g : Wire X Z) (x : X i) :
    f.pair g i x = (f i x, g i x) := rfl

@[simp] lemma diag_apply (x : X i) : diag i x = (x,x) := rfl
@[simp] lemma diff_apply (x : Pair X X i) : diff i x = x.1 - x.2 := rfl

@[simp] lemma prod_apply (f : Wire X Y) (g : Wire Z V) (x : Pair X Z i) :
    f.prod g i x = (f i x.1, g i x.2) := rfl

lemma comp_assoc (h : Wire Z V) (g : Wire Y Z) (f : Wire X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma comp_id (f : Wire X Y) : f.comp (id X) = f := rfl
@[simp] lemma id_comp (f : Wire X Y) : (id Y).comp f = f := rfl

lemma ext {f g : Wire X Y} (h : ∀ i x, f i x = g i x) : f = g :=
  funext fun i => AddMonoidHom.ext (h i)

end Wire

variable (e : Macro I)

/-- Equivalent wires: agreeing on a large set. -/
abbrev Same (f g : Wire X Y) : Prop := ∀ᶠ i in e.filter, f i = g i

abbrev Inj (f : Wire X Y) : Prop := ∀ᶠ i in e.filter, Injective (f i)
abbrev Surj (f : Wire X Y) : Prop := ∀ᶠ i in e.filter, Surjective (f i)
abbrev Bij (f : Wire X Y) : Prop := ∀ᶠ i in e.filter, Bijective (f i)

structure SES (j : Wire X Y) (q : Wire Y Z) : Prop where
  inj : e.Inj j
  surj : e.Surj q
  exact : ∀ᶠ i in e.filter, ∀ y, q i y = 0 ↔ ∃ x, j i x = y

lemma inj_id : e.Inj (Wire.id X) :=
  Eventually.of_forall fun _ _ _ h => h

lemma surj_id : e.Surj (Wire.id X) :=
  Eventually.of_forall fun _ x => ⟨x,rfl⟩

lemma bij_id : e.Bij (Wire.id X) :=
  e.inj_id.and e.surj_id

lemma ses_diag : e.SES (Wire.diag (X := X)) Wire.diff where
  inj := Eventually.of_forall fun _ _ _ h => congrArg Prod.fst h
  surj := Eventually.of_forall fun _ x => ⟨(x,0), by simp⟩
  exact := Eventually.of_forall fun i => by
    rintro ⟨x,y⟩
    simp [sub_eq_zero]

variable {e}
variable {f f' : Wire X Y} {g g' : Wire Y Z}

lemma Same.refl (f : Wire X Y) : e.Same f f := Eventually.of_forall fun _ => rfl

lemma Same.of_eq (h : f = f') : e.Same f f' := by cases h; exact .refl _

lemma Same.ext (h : ∀ i x, f i x = f' i x) : e.Same f f' := .of_eq (Wire.ext h)

lemma Same.symm (h : e.Same f f') : e.Same f' f := h.mono fun _ hi => hi.symm

lemma Same.trans {f'' : Wire X Y} (h : e.Same f f') (k : e.Same f' f'') :
    e.Same f f'' := (h.and k).mono fun _ hi => hi.1.trans hi.2

lemma Same.comp_wire (h : e.Same g g') (k : e.Same f f') :
    e.Same (g.comp f) (g'.comp f') :=
  (h.and k).mono fun _ hi => congrArg₂ AddMonoidHom.comp hi.1 hi.2

lemma Inj.comp (hg : e.Inj g) (hf : e.Inj f) : e.Inj (g.comp f) :=
  (hg.and hf).mono fun _ hi => hi.1.comp hi.2

lemma Surj.comp (hg : e.Surj g) (hf : e.Surj f) : e.Surj (g.comp f) :=
  (hg.and hf).mono fun _ hi => hi.1.comp hi.2

lemma Bij.inj (hf : e.Bij f) : e.Inj f := hf.mono fun _ hi => hi.1
lemma Bij.surj (hf : e.Bij f) : e.Surj f := hf.mono fun _ hi => hi.2
lemma Bij.comp (hg : e.Bij g) (hf : e.Bij f) : e.Bij (g.comp f) :=
  (hg.and hf).mono fun _ hi => hi.1.comp hi.2

/-- A family of label subgroups. -/
abbrev Subwire (X : I → Type) [∀ i, AddCommGroup (X i)] :=
  ∀ i, AddSubgroup (X i)

namespace Subwire

variable (H : Subwire X)

abbrev Sub : I → Type := fun i => H i
abbrev Quo : I → Type := fun i => X i ⧸ H i

def inc : Wire H.Sub X := fun i => (H i).subtype
def quo : Wire X H.Quo := fun i => QuotientAddGroup.mk' (H i)

@[simp] lemma inc_apply (i) (x) : H.inc i x = x := rfl
@[simp] lemma quo_apply (i) (x) : H.quo i x = (x : X i ⧸ H i) := rfl

lemma ses : e.SES H.inc H.quo where
  inj := Eventually.of_forall fun _ _ _ h => Subtype.ext h
  surj := Eventually.of_forall fun _ => QuotientAddGroup.mk'_surjective _
  exact := Eventually.of_forall fun i x =>
    (QuotientAddGroup.eq_zero_iff x).trans ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

end Subwire

abbrev Wire.range (f : Wire X Y) : Subwire Y := fun i => (f i).range
abbrev Wire.ker (f : Wire X Y) : Subwire X := fun i => (f i).ker

lemma Inj.ses (hf : e.Inj f) : e.SES f f.range.quo where
  inj := hf
  surj := f.range.ses.surj
  exact := Eventually.of_forall fun _ y => (QuotientAddGroup.eq_zero_iff y).trans AddMonoidHom.mem_range

lemma Surj.ses (hf : e.Surj f) : e.SES f.ker.inc f where
  inj := f.ker.ses.inj
  surj := hf
  exact := Eventually.of_forall fun _ x =>
    ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

namespace Wire

open Classical in
def inv (f : Wire X Y) : Wire Y X := fun i =>
  if h : Bijective (f i) then
    (AddEquiv.ofBijective (f i) h).symm.toAddMonoidHom
  else 0

lemma inv_apply_of_bijective (i) (h : Bijective (f i)) :
    f.inv i = (AddEquiv.ofBijective (f i) h).symm.toAddMonoidHom := _root_.dite_eq_left h

end Wire

lemma Bij.inv (hf : e.Bij f) : e.Bij f.inv := by
  filter_upwards [hf] with i hi
  rw [Wire.inv_apply_of_bijective _ hi]
  exact (AddEquiv.ofBijective (f i) hi).symm.bijective

lemma Bij.inv_comp (hf : e.Bij f) : e.Same (f.inv.comp f) (Wire.id X) := by
  filter_upwards [hf] with i hi
  apply AddMonoidHom.ext
  intro x
  rw [Wire.comp_apply, Wire.inv_apply_of_bijective _ hi]
  exact (AddEquiv.ofBijective (f i) hi).symm_apply_apply _

lemma Bij.comp_inv (hf : e.Bij f) : e.Same (f.comp f.inv) (Wire.id Y) := by
  filter_upwards [hf] with i hi
  apply AddMonoidHom.ext
  intro y
  rw [Wire.comp_apply, Wire.inv_apply_of_bijective _ hi]
  exact (AddEquiv.ofBijective (f i) hi).apply_symm_apply _

/-- Total dimension, in normalized nats. -/
def span (e : Macro I) (X : I → Type) : Dim e.u :=
  e.scale (fun i => Real.log (Nat.card (X i)))

lemma span_nonneg (e : Macro I) (X : I → Type) : 0 ≤ e.span X := by
  apply e.scale_nonneg (Eventually.of_forall ?_)
  intro i
  rcases Nat.eq_zero_or_pos (Nat.card (X i)) with h|h
  · simp [h]
  · apply Real.log_nonneg
    exact_mod_cast show 1 ≤ Nat.card (X i) from h

lemma Bij.span_eq (hf : e.Bij f) : e.span X = e.span Y := by
  apply e.scale_congr
  filter_upwards [hf] with i hi
  rw [Nat.card_congr (Equiv.ofBijective _ hi)]

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
