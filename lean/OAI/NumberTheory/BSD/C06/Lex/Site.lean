module
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import OAI.NumberTheory.BSD.AG.VB.Exact
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.VB.Triv
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.Cat.ExactIso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage AG

variable {X : Space} {C : Stage} {S : LexChart}

namespace AG.Line.Pencil

variable {L : Line X} (p : Pencil L) {A B : VB X}

def stepS (e : A.twist L ≃ᵥ B) : A ⟶ᵥ B := e.hom.comp (p.hs.act A)
def stepT (e : A.twist L ≃ᵥ B) : A ⟶ᵥ B := e.hom.comp (p.ht.act A)

end AG.Line.Pencil

namespace SecData

variable {I : Type*} {B : I → VB X} (T : SecData B C)
variable {L : Line X}

def pencilCol (p : Line.Pencil L) (i j : I) (e : (B i).twist L ≃ᵥ B j) :
    T.obj i ⟶ₒ T.obj j ×ₒ T.obj j :=
  (T.map i j (p.stepS e)).prod (T.map i j (p.stepT e))

def pencilRow (p : Line.Pencil L) (j k : I) (e : (B j).twist L ≃ᵥ B k) :
    T.obj j ×ₒ T.obj j ⟶ₒ T.obj k :=
  (- T.map j k (p.stepT e)).desc (T.map j k (p.stepS e))

variable {P : Type}

def PencilLex (s : Line.Setup X P) : Prop :=
  ∀ i p, ∃ j k e g,
    (T.pencilCol (s.pen p) i j e).LExact (T.pencilRow (s.pen p) j k g)

def PencilFull (s : Line.Setup X P) : Prop :=
  ∀ i p, ∃ j k e g,
    (T.pencilCol (s.pen p) i j e).Short (T.pencilRow (s.pen p) j k g)

end SecData

/-- Site theorem and acyclicity closure properties. -/
class LexSiteAPI : Prop where
  extension {S : LexChart} {C : Stage} {F : LexMod S C}
    {A B D : VB S.X} {f : A ⟶ᵥ B} {g : B ⟶ᵥ D} :
    VB.SES f g → F.Acyclic A → F.Acyclic D → F.Acyclic B
  retract {S : LexChart} {C : Stage} {F : LexMod S C}
    {A B : VB S.X} (i : A ⟶ᵥ B) (p : B ⟶ᵥ A) :
    p.comp i = A.id → F.Acyclic B → F.Acyclic A
  realize {S : LexChart} {C : Stage} {I P : Type} {L : I → Line S.X}
    {s : Line.Setup S.X P} (U : I → S.Obj)
    {T : SecData (fun i => (U i).vb) C} :
    s.IsSite L → (∀ i, (L i).vb ≃ᵥ (U i).vb) → T.PencilLex s →
    ∃ F : LexMod S C, Nonempty ((F.restrict U).Iso T)
  acyclic {S : LexChart} {C : Stage} (F : LexMod S C) {I P : Type}
    {L : I → Line S.X} {s : Line.Setup S.X P} (U : I → S.Obj) :
    s.IsSite L → (∀ i, (L i).vb ≃ᵥ (U i).vb) → (F.restrict U).PencilFull s →
    ∀ i, F.Acyclic (U i).vb

/-! ## Step operations -/

namespace AG.VB

variable {L : Line X} {A B A' B' : VB X}

/-- Advance a morphism along two steps. -/
def Hom.advance (f : A ⟶ᵥ A') (e : A.twist L ≃ᵥ B) (e' : A'.twist L ≃ᵥ B') :
    B ⟶ᵥ B' :=
  e'.hom.comp ((f.twist L).comp e.inv)

def Iso.advance (a : A ≃ᵥ A') (e : A.twist L ≃ᵥ B) (e' : A'.twist L ≃ᵥ B') :
    B ≃ᵥ B' :=
  (e.symm.trans (a.twist L)).trans e'

theorem Iso.advance_hom (a : A ≃ᵥ A') (e : A.twist L ≃ᵥ B) (e' : A'.twist L ≃ᵥ B') :
    (a.advance e e').hom = a.hom.advance e e' :=
  rfl

theorem Hom.advance_stepS (f : A ⟶ᵥ A') (e : A.twist L ≃ᵥ B) (e' : A'.twist L ≃ᵥ B')
    (p : Line.Pencil L) :
    (f.advance e e').comp (p.stepS e) = (p.stepS e').comp f := by
  rw [advance, Line.Pencil.stepS, assoc, assoc, ← assoc e.inv, e.inv_hom, id_comp,
    Line.Section.act_naturality, ← assoc]
  rfl

theorem Hom.advance_stepT (f : A ⟶ᵥ A') (e : A.twist L ≃ᵥ B) (e' : A'.twist L ≃ᵥ B')
    (p : Line.Pencil L) :
    (f.advance e e').comp (p.stepT e) = (p.stepT e').comp f := by
  rw [advance, Line.Pencil.stepT, assoc, assoc, ← assoc e.inv, e.inv_hom, id_comp,
    Line.Section.act_naturality, ← assoc]
  rfl

end AG.VB

namespace SecData

variable {I : Type*} {B : I → VB X} (T : SecData B C)

section advance

variable {L : Line X} (p : Line.Pencil L) (i j i' j' : I)
variable (e : (B i).twist L ≃ᵥ B j) (e' : (B i').twist L ≃ᵥ B j')
variable (f : B i ⟶ᵥ B i')

theorem advance_pencilCol :
    let g := T.map j j' (f.advance e e')
    (g.prodMap g).comp (T.pencilCol p i j e) = (T.pencilCol p i' j' e').comp (T.map i i' f) := by
  intro g
  apply Obj.Hom.ext; intro x
  apply Prod.ext
  · change T.map _ _ (f.advance e e') (T.map i j (p.stepS e) x) =
      T.map i' j' (p.stepS e') (T.map i i' f x)
    rw [← map_comp_apply, VB.Hom.advance_stepS, ← map_comp_apply]
  · change T.map _ _ (f.advance e e') (T.map i j (p.stepT e) x) =
      T.map i' j' (p.stepT e') (T.map i i' f x)
    rw [← map_comp_apply, VB.Hom.advance_stepT, ← map_comp_apply]

theorem advance_pencilRow :
    (T.map j j' (f.advance e e')).comp (T.pencilRow p i j e) =
      (T.pencilRow p i' j' e').comp ((T.map i i' f).prodMap (T.map i i' f)) := by
  apply Obj.Hom.ext; intro x
  change T.map j j' _ (- T.map i j (p.stepT e) x.1 + T.map i j (p.stepS e) x.2) =
    - T.map i' j' (p.stepT e') (T.map i i' f x.1) +
      T.map i' j' (p.stepS e') (T.map i i' f x.2)
  rw [_root_.map_add, _root_.map_neg]
  simp_rw [← map_comp_apply, VB.Hom.advance_stepS, VB.Hom.advance_stepT]

end advance

variable {T} {P : Type} {s : Line.Setup X P}

theorem PencilFull.pencilLex (h : T.PencilFull s) : T.PencilLex s :=
  fun i p =>
    let ⟨j, k, e, g, he⟩ := h i p
    ⟨j, k, e, g, he.1, he.2.1⟩

theorem PencilLex.lexact (h : T.PencilLex s) (p : P) (i j k : I)
    (e : (B i).twist (s.d p) ≃ᵥ B j) (g : (B j).twist (s.d p) ≃ᵥ B k) :
    (T.pencilCol (s.pen p) i j e).LExact (T.pencilRow (s.pen p) j k g) := by
  obtain ⟨j', k', e', g', he⟩ := h i p
  let a := VB.Iso.refl (B i)
  let b := a.advance e' e
  let c := b.advance g' g
  let eb := T.mapIso j' j b
  exact he.transport (T.mapIso i i a) (eb.prod eb) (T.mapIso k' k c)
    (T.advance_pencilCol (s.pen p) i j' i j e' e a.hom)
    (T.advance_pencilRow (s.pen p) j' k' j k g' g b.hom)

theorem PencilFull.short (h : T.PencilFull s) (p : P) (i j k : I)
    (e : (B i).twist (s.d p) ≃ᵥ B j) (g : (B j).twist (s.d p) ≃ᵥ B k) :
    (T.pencilCol (s.pen p) i j e).Short (T.pencilRow (s.pen p) j k g) := by
  obtain ⟨j', k', e', g', he⟩ := h i p
  let a := VB.Iso.refl (B i)
  let b := a.advance e' e
  let c := b.advance g' g
  let eb := T.mapIso j' j b
  exact he.transport (T.mapIso i i a) (eb.prod eb) (T.mapIso k' k c)
    (T.advance_pencilCol (s.pen p) i j' i j e' e a.hom)
    (T.advance_pencilRow (s.pen p) j' k' j k g' g b.hom)

variable {T' : SecData B C}

section naturality
variable {L : Line X} (p : Line.Pencil L)

theorem Hom.naturality_pencilCol (t : T.Hom T') (i j : I)
    (e : (B i).twist L ≃ᵥ B j) :
    ((t.app j).prodMap (t.app j)).comp (T.pencilCol p i j e) =
      (T'.pencilCol p i j e).comp (t.app i) :=
  Obj.Hom.ext fun x => Prod.ext
    (t.naturality_apply i j (p.stepS e) x) (t.naturality_apply i j (p.stepT e) x)

theorem Hom.naturality_pencilRow (t : T.Hom T') (i j : I)
    (e : (B i).twist L ≃ᵥ B j) :
    (t.app j).comp (T.pencilRow p i j e) =
      (T'.pencilRow p i j e).comp ((t.app i).prodMap (t.app i)) := by
  apply Obj.Hom.ext; intro x
  change t.app j (- T.map i j (p.stepT e) x.1 + T.map i j (p.stepS e) x.2) = _
  rw [_root_.map_add, _root_.map_neg, naturality_apply, naturality_apply]
  rfl

end naturality

theorem PencilLex.iso (h : T.PencilLex s) (t : T.Iso T') : T'.PencilLex s := by
  intro i p
  obtain ⟨j, k, e, g, he⟩ := h i p
  exact ⟨j, k, e, g, he.transport (t.app i) ((t.app j).prod (t.app j)) (t.app k)
    (t.hom.naturality_pencilCol _ _ _ e) (t.hom.naturality_pencilRow _ _ _ g)⟩

theorem PencilFull.iso (h : T.PencilFull s) (t : T.Iso T') : T'.PencilFull s := by
  intro i p
  obtain ⟨j, k, e, g, he⟩ := h i p
  exact ⟨j, k, e, g, he.transport (t.app i) ((t.app j).prod (t.app j)) (t.app k)
    (t.hom.naturality_pencilCol _ _ _ e) (t.hom.naturality_pencilRow _ _ _ g)⟩

end SecData

namespace LexMod

variable {I P : Type} (U : I → S.Obj)
variable {L : I → Line S.X} {s : Line.Setup S.X P}

theorem cogen_of_site (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb) :
    Cogen U :=
  VB.Cogen.iso hs.embed e

theorem step_of_stable (hs : s.Stable L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (i : I) (p : P) :
    ∃ j, Nonempty ((U i).vb.twist (s.d p) ≃ᵥ (U j).vb) := by
  obtain ⟨j, ⟨a⟩⟩ := hs.add i p
  exact ⟨j, ⟨((e i).symm.twist _).trans
    ((VB.isoLineTwist _ _).trans (a.vb.trans (e j)))⟩⟩

variable (F : LexMod S C)

section Pencil

variable {K : Line S.X} (p : Line.Pencil K)

theorem lexact_pencilCol (i j k : I) (e : (U i).vb.twist K ≃ᵥ (U j).vb)
    (g : (U j).vb.twist K ≃ᵥ (U k).vb) :
    ((F.restrict U).pencilCol p i j e).LExact ((F.restrict U).pencilRow p j k g) := by
  have h := F.map_prod_ses (U i) (U j) (U j) (U k) (p.ses_link e g)
  rw [map_neg] at h
  exact h

theorem short_pencilCol (i j k : I) (e : (U i).vb.twist K ≃ᵥ (U j).vb)
    (g : (U j).vb.twist K ≃ᵥ (U k).vb) (ha : F.Acyclic (U i).vb) :
    ((F.restrict U).pencilCol p i j e).Short ((F.restrict U).pencilRow p j k g) := by
  have h := ha.map_prod_ses (U i) (U j) (U j) (U k) (p.ses_link e g)
  rw [map_neg] at h
  exact h

end Pencil

theorem pencilLex_of_step
    (hs : ∀ i p, ∃ j, Nonempty ((U i).vb.twist (s.d p) ≃ᵥ (U j).vb)) :
    (F.restrict U).PencilLex s := by
  intro i p
  obtain ⟨j, ⟨e⟩⟩ := hs i p
  obtain ⟨k, ⟨g⟩⟩ := hs j p
  exact ⟨j, k, e, g, F.lexact_pencilCol U (s.pen p) i j k e g⟩

theorem pencilFull_of_step
    (hs : ∀ i p, ∃ j, Nonempty ((U i).vb.twist (s.d p) ≃ᵥ (U j).vb))
    (ha : ∀ i, F.Acyclic (U i).vb) :
    (F.restrict U).PencilFull s := by
  intro i p
  obtain ⟨j, ⟨e⟩⟩ := hs i p
  obtain ⟨k, ⟨g⟩⟩ := hs j p
  exact ⟨j, k, e, g, F.short_pencilCol U (s.pen p) i j k e g (ha i)⟩

theorem pencilLex (hs : s.Stable L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb) :
    (F.restrict U).PencilLex s :=
  F.pencilLex_of_step U (step_of_stable U hs e)

theorem pencilFull (hs : s.Stable L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (ha : ∀ i, F.Acyclic (U i).vb) :
    (F.restrict U).PencilFull s :=
  F.pencilFull_of_step U (step_of_stable U hs e) ha

theorem acyclic_of_isZero {A : VB S.X} (ha : A.IsZero) :
    F.Acyclic A := by
  apply acyclic_of_surj
  intro B D f g s x
  have s' : VB.SES g (0 : D ⟶ᵥ A) :=
    ha.right_iff.mpr (ha.left_iff.mp s)
  have he : (F.hom g).range = (F.hom (0 : D ⟶ᵥ A)).ker := (F.hom_ses s').2
  rw [← Obj.Hom.mem_range, he, Obj.Hom.mem_ker, hom_zero, Obj.Hom.zero_apply]

variable [LexSiteAPI]

theorem acyclic_of_pencilFull (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (h : (F.restrict U).PencilFull s) (i : I) :
    F.Acyclic (U i).vb :=
  LexSiteAPI.acyclic F U hs e h i

theorem pencilFull_iff (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb) :
    (F.restrict U).PencilFull s ↔ ∀ i, F.Acyclic (U i).vb :=
  ⟨F.acyclic_of_pencilFull U hs e, F.pencilFull U hs.toStable e⟩

variable {T : SecData (fun i => (U i).vb) C}

theorem exists_of_pencilLex (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (h : T.PencilLex s) :
    ∃ F : LexMod S C, Nonempty ((F.restrict U).Iso T) :=
  LexSiteAPI.realize U hs e h

theorem exists_of_pencilFull (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
    (h : T.PencilFull s) :
    ∃ F : LexMod S C, Nonempty ((F.restrict U).Iso T) ∧ ∀ i, F.Acyclic (U i).vb := by
  obtain ⟨F, ⟨t⟩⟩ := exists_of_pencilLex U hs e h.pencilLex
  exact ⟨F, ⟨t⟩, F.acyclic_of_pencilFull U hs e (h.iso t.symm)⟩

variable {F} {A B D : VB S.X}

theorem Acyclic.extension {f : A ⟶ᵥ B} {g : B ⟶ᵥ D}
    (h : VB.SES f g) (ha : F.Acyclic A) (hd : F.Acyclic D) :
    F.Acyclic B :=
  LexSiteAPI.extension h ha hd

theorem Acyclic.retract (i : A ⟶ᵥ B) (p : B ⟶ᵥ A) (e : p.comp i = A.id)
    (hb : F.Acyclic B) :
    F.Acyclic A :=
  LexSiteAPI.retract i p e hb

theorem Acyclic.prod_vb (ha : F.Acyclic A) (hb : F.Acyclic B) :
    F.Acyclic (A.prod B) :=
  ha.extension (VB.ses_inl_snd ..) hb

theorem acyclic_prod_vb_iff : F.Acyclic (A.prod B) ↔ F.Acyclic A ∧ F.Acyclic B :=
  ⟨fun h => ⟨h.retract _ _ VB.fst_inl, h.retract _ _ VB.snd_inr⟩,
    fun h => h.1.prod_vb h.2⟩

theorem Acyclic.pi_vb {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → VB S.X}
    (ha : ∀ i, F.Acyclic (M i)) :
    F.Acyclic (VB.pi M) :=
  VB.pi_of_retract ⟨_, F.acyclic_of_isZero (VB.isZero_zero _)⟩
    (fun _ _ => retract) prod_vb ha

theorem acyclic_pi_vb_iff {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → VB S.X) :
    F.Acyclic (VB.pi M) ↔ ∀ i, F.Acyclic (M i) :=
  ⟨fun h i => h.retract _ _ (VB.proj_single M i), Acyclic.pi_vb⟩

variable (F)

theorem acyclic_positive {J : Type*} {M : J → Line S.X}
    (hm : ∀ j, F.Acyclic (M j).vb) (h : A.Positive M) :
    F.Acyclic A := by
  induction h with
  | line j => exact hm j
  | extension s _ _ ha hb => exact ha.extension s hb
  | retract i p e _ hb => exact hb.retract i p e

theorem exact_of_site (hs : s.IsSite L)
    (back : ∀ i p, ∃ j, Nonempty (Line.Iso (L i - s.d p) (L j)))
    (h : ∀ i, F.Acyclic (L i).vb) :
    F.Exact :=
  fun _ => F.acyclic_positive h (hs.all back _)

end LexMod
end OAI.NumberTheory.BSD
