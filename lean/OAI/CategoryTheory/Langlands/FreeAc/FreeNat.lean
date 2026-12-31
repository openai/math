module

public import OAI.CategoryTheory.Langlands.FreeAc.FreeBasic
public import OAI.NumberTheory.Langlands.ATBasic

/-! Extending natural transformations by generators. -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.FreeAc

open NumberTheory.Langlands

open scoped Ac

variable {V : Type*} {G : Signature V} {E : Equations G} {C : Ac}
  {F H : AF (cat E) C}

theorem at_ext {a b : AT F H} (h : ∀ v, a.app (leaf E v) = b.app (leaf E v)) :
    a = b := by
  apply AT.ext
  intro X
  induction X using obj_induction with
  | zero =>
    have z := F.map_isZero (IsZeroA.zero _)
    rw [z.eq_from (a.app 0), z.eq_from (b.app 0)]
  | leaf v => exact h v
  | pair X Y x y =>
    apply (H.bipIso X Y).hom_isIso.cancel_right.mp
    rw [a.app_bip, b.app_bip, x, y]

theorem isIso_induction (a : AT F H) (h : ∀ v, (a.app (leaf E v)).IsIso)
    (X : cat E) : (a.app X).IsIso := by
  induction X using obj_induction with
  | zero =>
    have z := F.map_isZero (IsZeroA.zero _)
    rw [z.eq_from (a.app 0)]
    exact (z.iso (H.map_isZero (IsZeroA.zero _))).hom_isIso
  | leaf v => exact h v
  | pair X Y x y =>
    refine Mor.IsIso.of_seq_left ?_ (H.bipIso X Y).hom_isIso
    rw [a.app_bip]
    exact (F.bipIso X Y).hom_isIso.seq (bip.iso x.iso y.iso).hom_isIso

variable (F H) (p : ∀ v, Mor (F (leaf E v)) (H (leaf E v)))

/-- Components of the candidate extension. -/
def extendApp (X : cat E) : Mor (F X) (H X) :=
  Word.rec (motive := fun X => Mor (F (obj E X)) (H (obj E X))) 0 p
    (fun X Y a b =>
      (F.bipIso (obj E X) (obj E Y)).hom ≫ₐ bip.map a b ≫ₐ (H.bipIso _ _).inv) X

theorem extendApp_bip (X Y : cat E) :
    extendApp F H p (bip X Y) = (F.bipIso X Y).hom ≫ₐ
      bip.map (extendApp F H p X) (extendApp F H p Y) ≫ₐ (H.bipIso X Y).inv :=
  rfl

def Respects : Prop :=
  ∀ {X Y} (g : G X Y),
    F.map (gen E g) ≫ₐ extendApp F H p _ = extendApp F H p _ ≫ₐ H.map (gen E g)

theorem extendApp_natural (h : Respects F H p) {X Y : cat E} (f : Mor X Y) :
    F.map f ≫ₐ extendApp F H p Y = extendApp F H p X ≫ₐ H.map f := by
  induction f using mor_induction with
  | gen g => exact h g
  | id => simp only [AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  | seq f g u v =>
    rw [F.map_seq, H.map_seq, Mor.seq_assoc, v, ← Mor.seq_assoc, u, Mor.seq_assoc]
  | zero => simp only [AF.map_zero, Mor.zero_seq, Mor.seq_zero]
  | add f g u v =>
    rw [F.map_add, H.map_add, Mor.add_seq, Mor.seq_add, u, v]
  | neg f u =>
    rw [F.map_neg, H.map_neg, Mor.neg_seq, Mor.seq_neg, u]
  | fst | snd | inl | inr => simp [extendApp_bip]

/-- Extend a component family respecting generators. -/
def extend (h : Respects F H p) : AT F H :=
  ⟨extendApp F H p, extendApp_natural F H p h⟩

@[simp] theorem extend_leaf (h : Respects F H p) (v : V) :
    (extend F H p h).app (leaf E v) = p v := rfl

/-- Extend an iso family respecting generators. -/
def extendIso (q : ∀ v, IsoA (F (leaf E v)) (H (leaf E v)))
    (h : Respects F H (fun v => (q v).hom)) : AI F H :=
  (extend F H _ h).iso (isIso_induction _ (fun v => (q v).hom_isIso))

@[simp] theorem extendIso_leaf (q : ∀ v, IsoA (F (leaf E v)) (H (leaf E v)))
    (h : Respects F H (fun v => (q v).hom)) (v : V) :
    (extendIso F H q h).app (leaf E v) = q v :=
  IsoA.ext rfl

end OAI.CategoryTheory.Langlands.FreeAc
