module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bundle

/-!
# Coincidences of bundles after pulling

`Coinc P Q X Y` identifies `P.u.obj X.obj` with `Q.u.obj Y.obj`.
It restricts slotwise to `.slot` if both pulls freeze those cuts.
`.slot_comm`, `.slot_sq`: commute with further restriction.

Also predicates `Rigid` (all internal cuts in a list fixed) and
`Slot` (all cuts in a slot fixed).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C D V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* V] [Abelian V]
  {S : Scene ι T} {P : Pull T C V} {Q : Pull T D V}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

namespace Pull

def Rigid [LinearOrder ι] (P : Pull T C V) (S : Scene ι T) (K : Finset ι) : Prop :=
  ∀ ⦃i j⦄, i ∈ K → j ∈ K → i < j → P.Fixes (S.cut (i,j))

def Slot (P : Pull T C V) (S : Scene ι T) (F : List (Edge ι)) : Prop :=
  ∀ e ∈ F, P.Fixes (S.cut e)

lemma Slot.nil : P.Slot S [] := by simp [Slot]

lemma Slot.singleton {e} (h : P.Fixes (S.cut e)) : P.Slot S [e] := by
  simpa [Slot]

lemma Slot.frozen (h : P.Slot S F) : P.Frozen (S.cuts F) := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact h _ he

lemma Slot.quotient (h : P.Slot S F) (X : Bundle S C) :
    QSlot.IsQuotient (P.u.obj X.obj) (S.cuts F) (P.u.map (X.π F)) :=
  h.frozen.quotient X.obj

def Slot.iso (h : P.Slot S F) (X : Bundle S C) :
    P.u.obj (X.slot F) ≅ QSlot (P.u.obj X.obj) (S.cuts F) :=
  h.frozen.iso X.obj

@[reassoc (attr := simp)]
lemma Slot.π_iso_hom (h : P.Slot S F) (X : Bundle S C) :
    P.u.map (X.π F) ≫ (h.iso X).hom = QSlot.π (P.u.obj X.obj) (S.cuts F) :=
  h.frozen.π_iso_hom X.obj

@[reassoc (attr := simp)]
lemma Slot.π_iso_inv (h : P.Slot S F) (X : Bundle S C) :
    QSlot.π (P.u.obj X.obj) (S.cuts F) ≫ (h.iso X).inv = P.u.map (X.π F) :=
  h.frozen.π_iso_inv X.obj

variable [LinearOrder ι]

lemma Rigid.sub (r : P.Rigid S K) (s : L ⊆ K) : P.Rigid S L :=
  fun _ _ hi hj => r (s hi) (s hj)

lemma Rigid.slot (r : P.Rigid S K) (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    P.Slot S [(i,j)] :=
  .singleton (r hi hj lt)

/-- Freeze cuts on arms of a pair. -/
def Pins (P : Pull T C V) (S : Scene ι T) (K : Finset ι) (j : ι) : Prop :=
  ∀ ⦃i⦄, i ∈ K → P.Fixes (S.cut (i,j))

lemma Pins.star (pin : P.Pins S K j) : P.Slot S (arms K j) := by
  rintro ⟨x,y⟩ h
  simp only [mem_arms] at h
  obtain ⟨hx,rfl⟩ := h
  exact pin hx

lemma Pins.div (pin : P.Pins S K j) : P.Fixes (S.div K j) :=
  pin.star.frozen.sum

omit [LinearOrder ι] in
lemma Pins.slot (pin : P.Pins S K j) (hi : i ∈ K) : P.Slot S [(i,j)] :=
  .singleton (pin hi)

end Pull

/-- Internal regularity on a list's individual cuts.
Sufficient for ext on negative tuples. -/
def Stiff [LinearOrder ι] (S : Scene ι T) (K : Finset ι) (X : T ⥤ C) : Prop :=
  ∀ ⦃i j⦄, i ∈ K → j ∈ K → i < j → QSlot.Reg X (S.cut (i,j))

namespace Stiff

variable [LinearOrder ι]

omit [Abelian C] in
lemma sub {X : T ⥤ C} (h : Stiff S K X) (s : L ⊆ K) :
    Stiff S L X :=
  fun _ _ hi hj => h (s hi) (s hj)

omit [Abelian C] in
lemma iso {X Y : T ⥤ C} (h : Stiff S K X) (e : X ≅ Y) : Stiff S K Y :=
  fun _ _ hi hj lt => (h hi hj lt).of_iso e

lemma slot (r : P.Rigid S K) (out : Outside K F) (X : Bundle S C) :
    Stiff S K (P.u.obj (X.slot F)) := by
  intro i j hi hj lt
  apply (r hi hj lt).reg
  have g : Forest ([(i,j)] ++ F) := out.append (by simp) (by simpa)
  exact (X.slot_regular g).reg (by simp [Scene.cuts])

lemma pull (r : P.Rigid S K) (X : Bundle S C) :
    Stiff S K (P.u.obj X.obj) :=
  slot r .nil X

end Stiff

/-- A coincidence of pulled bundles. -/
structure Coinc (P : Pull T C V) (Q : Pull T D V)
    (X : Bundle S C) (Y : Bundle S D) extends P.u.obj X.obj ≅ Q.u.obj Y.obj

namespace Coinc

variable {X X' : Bundle S C} {Y Y' : Bundle S D} (e : Coinc P Q X Y)

@[simps! hom inv]
def symm : Coinc Q P Y X := ⟨e.toIso.symm⟩

/-- Coincidence on frozen slots. -/
def slot (p : P.Slot S F) (q : Q.Slot S F) :
    P.u.obj (X.slot F) ≅ Q.u.obj (Y.slot F) :=
  p.iso X ≪≫ QSlot.mapIso (S.cuts F) e.toIso ≪≫ (q.iso Y).symm

section

variable (p : P.Slot S F) (q : Q.Slot S F)

@[reassoc (attr := simp)]
lemma π_slot :
    P.u.map (X.π F) ≫ (e.slot p q).hom = e.hom ≫ Q.u.map (Y.π F) := by
  simp [slot]

@[reassoc (attr := simp)]
lemma π_slot_inv :
    Q.u.map (Y.π F) ≫ (e.slot p q).inv = e.inv ≫ P.u.map (X.π F) := by
  simp [slot, Category.assoc]

@[reassoc]
lemma slot_comm (p' : P.Slot S G) (q' : Q.Slot S G) (h : S.Covers G F) :
    P.u.map (X.res h) ≫ (e.slot p' q').hom =
      (e.slot p q).hom ≫ Q.u.map (Y.res h) := by
  rw [← cancel_epi (P.u.map (X.π F)), ← Functor.map_comp_assoc, Bundle.π_res,
    π_slot, π_slot_assoc, ← Functor.map_comp, Bundle.π_res]

@[reassoc]
lemma slot_sq (d : Coinc P Q X' Y') (f : On [] X X') (g : On [] Y Y')
    (sq : P.u.map f.hom ≫ d.hom = e.hom ≫ Q.u.map g.hom) :
    P.u.map (f.ar F .nil) ≫ (d.slot p q).hom =
      (e.slot p q).hom ≫ Q.u.map (g.ar F .nil) := by
  rw [← cancel_epi (P.u.map (X.π F)), ← Functor.map_comp_assoc, On.π_ar,
    Functor.map_comp, Category.assoc, π_slot, π_slot_assoc,
    ← Functor.map_comp, On.π_ar, Functor.map_comp, ← Category.assoc, sq, Category.assoc]

@[reassoc]
lemma more_sq (d : Coinc P Q X' Y') (f : On F X X') (g : On F Y Y')
    (sq : P.u.map (f.ar F .refl) ≫ (d.slot p q).hom =
      (e.slot p q).hom ≫ Q.u.map (g.ar F .refl))
    (p' : P.Slot S G) (q' : Q.Slot S G) (h : S.Covers G F) :
    P.u.map (f.ar G h) ≫ (d.slot p' q').hom =
      (e.slot p' q').hom ≫ Q.u.map (g.ar G h) := by
  rw [← cancel_epi (P.u.map (X.res h)), ← Functor.map_comp_assoc, f.res .refl,
    Functor.map_comp, Category.assoc, d.slot_comm p q, e.slot_comm_assoc p q,
    ← Functor.map_comp, g.res .refl, Functor.map_comp, ← Category.assoc, sq, Category.assoc]

@[simp]
lemma symm_slot : e.symm.slot q p = (e.slot p q).symm := by
  ext1
  rw [← cancel_epi (Q.u.map (Y.π F))]
  simp

end

end Coinc

/-- Twist an iso. -/
@[simps]
def twIso {X Y : T ⥤ C} (e : X ≅ Y) (d : T) :
    tw X d ≅ tw Y d where
  hom := twMap e.hom d
  inv := twMap e.inv d
  hom_inv_id := by ext; exact e.hom_inv_id_app _
  inv_hom_id := by ext; exact e.inv_hom_id_app _

namespace Coinc

variable {X : Bundle S C} {Y : Bundle S D} (e : Coinc P Q X Y)
  {p : Cut T} (h : P.Fixes p) (k : Q.Fixes p)

/-- Coincidence of negative twists. -/
def dip : P.u.obj (tw X.obj (-(p : T))) ≅ Q.u.obj (tw Y.obj (-(p : T))) :=
  (h.dip X.obj).symm ≪≫ twIso e.toIso _ ≪≫ k.dip Y.obj

/-- Coincidence of positive twists. -/
def rise : P.u.obj (tw X.obj p) ≅ Q.u.obj (tw Y.obj p) :=
  h.rise X.obj ≪≫ twIso e.toIso _ ≪≫ (k.rise Y.obj).symm

@[reassoc]
lemma dip_in : P.u.map (inMul X.obj p) ≫ e.hom =
    (e.dip h k).hom ≫ Q.u.map (inMul Y.obj p) := by
  rw [← cancel_epi (h.dip X.obj).hom, h.dip_in_assoc]
  simp [dip, k.dip_in]
  ext
  exact e.hom.naturality _

@[reassoc]
lemma rise_out : P.u.map (outMul X.obj p) ≫ (e.rise h k).hom =
    e.hom ≫ Q.u.map (outMul Y.obj p) := by
  rw [← cancel_mono (k.rise Y.obj).hom]
  simp [rise, h.out_rise_assoc, k.out_rise]
  ext
  exact e.hom.naturality _

end Coinc

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
