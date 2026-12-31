module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.Wall

/-!
# Diagonal row functor for fabrics

The diagonal assigns to each object in C a sequence, the same object everywhere.
This object needs to be given the extra label defining objects of W C.
We construct suitable labels (for which all morphisms between them are allowed)
inductively on the source formal construction of objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Rows C]

def Const (g : ℕ → Rows.Grade C) : Prop := ∀ i j, g i = g j

inductive Hall : W C → Prop
  | row (A : Row (W C)) (h : Const (C := C) A.grade) : Hall A.obj
  | zero {X} : IsZeroA X → Hall X
  | iso {X Y} : Hall X → IsoA X Y → Hall Y
  | bip {X Y} : Hall X → Hall Y → Hall (bip X Y)

namespace Hall
variable {X Y : W C}

lemma unit : Hall (tUnit (W C)) := Hall.row 1 (fun _ _ => rfl)

lemma map (G : AF (W C) (W C))
    (bases : ∀ A : Row (W C), Const (C := C) A.grade → Hall (G A.obj)) (h : Hall X) :
    Hall (G X) := by
  induction h with
  | row A k => exact bases A k
  | zero k => exact .zero (G.map_isZero k)
  | iso _ e ih => exact .iso ih (G.iso e)
  | bip _ _ i j => exact .iso (.bip i j) (G.bipIso ..).symm

lemma mul (h : Hall X) (k : Hall Y) : Hall (X ⊗ₒ Y) :=
  map (tRight Y) (fun A a =>
    map (tLeft A.obj) (fun B b => row (A * B) (fun i j =>
      congrArg₂ (· * ·) (a i j) (b i j))) k) h

variable [Rows.Mixable C]

lemma leaf {A B : Row (P C)} (hb : Const (C := C) B.grade) (f : Mor A.obj B.obj) :
    (¬ A.Same B → f = 0) ↔ (¬ Const (C := C) A.grade → f = 0) := by
  constructor
  · intro h ha
    exact h fun s => ha (s.grade_eq.symm ▸ hb)
  intro h hs
  by_cases ha : Const (C := C) A.grade
  · refine Mor.pi_ext fun i => Rows.Mixable.orthog (C := C)
      (A := ⟨_, _, A.active.1 i⟩) (B := ⟨_, _, B.active.1 i⟩) (fun e => ?_) (f.coord i)
    exact hs (funext fun j => (ha j i).trans (e.grade_eq.trans (hb i j)))
  · exact h ha

lemma criterion (h : Hall X) {A : Row (P C)} (x : (ortho C).State A)
    (f : Mor A.obj X.1.obj) :
    X.1.input x f ↔ (¬ Const (C := C) A.grade → f = 0) := by
  induction h with
  | zero k =>
    rw [((ortho C).forget.map_isZero k).eq_to f]
    exact ⟨fun _ _ => rfl, fun _ => Fabric.Label.zero ..⟩
  | row B k =>
    rw [B.obj.1.pure B.active.1]
    rw [← (ortho C).grade_drop] at k
    exact leaf (B := (ortho C).drop B) k _
  | iso _ e ih =>
    have hf : (f ≫ₐ e.inv.1) ≫ₐ e.hom.1 = f := by
      rw [Mor.seq_assoc, show e.inv.1 ≫ₐ e.hom.1 = aid _ from congrArg Subtype.val e.inv_hom,
        Mor.seq_aid]
    constructor
    · intro h ha
      rw [← hf, (ih _).mp (e.inv.2 h) ha, Mor.zero_seq]
    · intro h
      rw [← hf]
      exact e.hom.2 ((ih _).mpr fun ha => by rw [h ha, Mor.zero_seq])
  | bip _ _ i j =>
    constructor
    · intro h ha
      exact _root_.OAI.NumberTheory.Langlands.bip.ext_in ((i _).mp h.1 ha |>.trans (Mor.zero_seq ..).symm)
        ((j _).mp h.2 ha |>.trans (Mor.zero_seq ..).symm)
    · intro h
      exact ⟨(i _).mpr (fun ha => by rw [h ha, Mor.zero_seq]),
        (j _).mpr (fun ha => by rw [h ha, Mor.zero_seq])⟩

lemma allows (h : Hall X) (k : Hall Y) (f : Mor X.1.obj Y.1.obj) :
    X.1.Allows Y.1 f :=
  fun _ x _ hi => (k.criterion x _).mpr (fun ha => by
    rw [(h.criterion _ _).mp hi ha, Mor.zero_seq])

end Hall

class Fits (C : Ac.{0}) [Tensor C] [Rows C] : Prop where
  lift (X : C) : ∃ Y : W C, Hall Y ∧ Y.1.obj = (fun _ => X) ∧
    ∀ g, Rows.Active g X → Rows.Active (fun _ => g) Y

lemma diagRow (A : Row C) : ∃ Y : W C, Hall Y ∧ Y.1.obj = (fun _ => A.obj) ∧
    Rows.Active (fun _ => A.grade) Y :=
  let B : Row (P C) := ⟨_, _, fun _ => A.active, fun _ => rfl⟩
  let D := (ortho C).pack (A := B) ()
  ⟨D.obj, .row D (fun _ _ => rfl), rfl, D.active⟩

lemma any (F : Fabric C) (X : F.C) :
    ∃ Y : W F.C, Hall Y ∧ Y.1.obj = (fun _ => X) := by
  obtain ⟨X,h⟩ := X
  induction h with
  | nil => exact ⟨_, .zero (IsZeroA.zero _), rfl⟩
  | leaf x =>
    obtain ⟨_, hall, eq, _⟩ := diagRow (F.pack x)
    exact ⟨_, hall, eq⟩
  | plus _ _ i j =>
    obtain ⟨A,h,e⟩ := i
    obtain ⟨B,k,f⟩ := j
    exact ⟨_, Hall.bip h k, congrArg₂ bip e f⟩
  | product _ _ i j =>
    obtain ⟨A,h,e⟩ := i
    obtain ⟨B,k,f⟩ := j
    exact ⟨_, h.mul k, congrArg₂ (· ⊗ₒ ·) e f⟩

instance (F : Fabric C) : Fits F.C where
  lift X := by
    by_cases h : X.1.valid
    · obtain ⟨_, hall, e, a⟩ := diagRow (⟨X, _, h, rfl⟩ : Row F.C)
      exact ⟨_, hall, e, fun _ k => by rw [← k.2]; exact a⟩
    · obtain ⟨_, hall, e⟩ := any F X
      exact ⟨_, hall, e, fun _ k => (h k.1).elim⟩

@[implicit_reducible] def copy (Y : W C) {Z} (h : Y.1.obj = Z) : W C :=
  ⟨{
    obj := Z
    grade := Y.1.grade
    valid := Y.1.valid
    active := h ▸ Y.1.active
    state _ := ()
    input := h ▸ Y.1.input
    zero := by subst Z; exact Y.1.zero
    add := by subst Z; exact Y.1.add
    pre := by subst Z; exact Y.1.pre
    pure := by subst Z; exact Y.1.pure
  }, by subst Z; exact Y.2⟩

lemma copy_eq (Y : W C) {Z} (h : Y.1.obj = Z) : copy Y h = Y := by subst Z; rfl

variable [Fits C]

@[implicit_reducible] def label (X : C) :=
  copy _ (Fits.lift X).choose_spec.2.1

lemma hall (X : C) : Hall (label X) := by
  erw [label, copy_eq]
  exact (Fits.lift X).choose_spec.1

lemma active (A : Row C) : Rows.Active (fun _ => A.grade) (label A.obj) := by
  erw [label, copy_eq]
  exact (Fits.lift A.obj).choose_spec.2.2 _ A.active

omit [Fits C] in
lemma ext {X Y : W C} {f g : Mor X Y}
    (h : ∀ i, (ev C i).map f = (ev C i).map g) : f = g :=
  Subtype.ext (Mor.pi_ext h)

variable (C) [Rows.Mixable C]

def Hall.liftIso {X Y : W C} (h : Hall X) (k : Hall Y)
    (e : IsoA X.1.obj Y.1.obj) : IsoA X Y :=
  (ortho C).iso e (h.allows k _) (k.allows h _)

@[implicit_reducible] def diag : RowFun C (W C) where
  obj := label
  map f := ⟨Ac.piMor (fun _ => f), (hall _).allows (hall _) _⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := Hall.liftIso C ((hall _).mul (hall _)) (hall _) (.refl _)
  unit := Hall.liftIso C Hall.unit (hall _) (.refl _)
  grade := ⟨⟨fun g _ => g, rfl⟩, fun _ _ => rfl⟩
  active := active
  dim A := ((ev C 0).dim ⟨_, _, active A⟩).symm
  mul_nat f g := ext fun _ => StrictTFun.mul_nat (Eq.refl (f ⊗ₐ g))
  assoc X Y Z := ext fun _ => StrictTFun.assoc (Eq.refl (tAssoc X Y Z).hom)
  braid X Y := ext fun _ => StrictTFun.braid (Eq.refl (tBraid X Y).hom)
  lunit X := ext fun _ => StrictTFun.lunit (Eq.refl (tLUnit X).hom)
  runit X := ext fun _ => StrictTFun.runit (Eq.refl (tRUnit X).hom)

omit [Fits C] [Rows.Mixable C] in
lemma ev_sum (n) {A B : Row (W C)} (h : A.Same B) :
    (ev C n).sumIso h = Row.Iso.refl ((ev C n).row h.sum) :=
  Row.Iso.ext (bip.total ((ev C n).row A).obj ((ev C n).row B).obj)

lemma ev_diag_sum (n) {A B : Row C} (h : A.Same B) :
    (ev C n).rowIso ((diag C).sumIso h) = Row.Iso.refl h.sum :=
  Row.Iso.ext (bip.total A.obj B.obj)

lemma ev_diag_mul (n) (A B : Row C) :
    (ev C n).rowIso ((diag C).mulIso A B) = Row.Iso.refl (A * B) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
