module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic

/-!
# Operations on quiver representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

variable {Q : Shape} {C D : Sheet} {X Y Z : Tree Q}

namespace Rep
variable {a b c : Rep Q C} {m n : Q.Lane → C.Arr}


@[simp] theorem map_ob (e : Rep Q C) (F : C.Map D) (x) :
    (e.map F).ob x = F.ob (e.ob x) := rfl
@[simp] theorem map_arr (e : Rep Q C) (F : C.Map D) {x y} (p : Q.Edge x y) :
    (e.map F).arr p = F.arr (e.arr p) := rfl
@[simp] theorem plus_ob (a b : Rep Q C) (x) :
    (a ⊞ b).ob x = a.ob x ⊞ b.ob x := rfl
@[simp] theorem plus_arr (a b : Rep Q C) {x y} (p : Q.Edge x y) :
    (a ⊞ b).arr p = a.arr p ⊞ b.arr p := rfl

theorem Valid.map (ha : a.Valid) (F : C.Map D) : (a.map F).Valid := by
  intro x y p
  simp [(ha p).src, (ha p).tgt]

theorem Valid.plus (ha : a.Valid) (hb : b.Valid) : (a ⊞ b).Valid :=
  fun _ _ p => (ha p).plus (hb p)

attribute [simp] obj eval

theorem Valid.eval (ha : a.Valid) (w : Wire X Y) :
    a.eval w :ₒ a.obj X ⟶ a.obj Y := by
  induction w with
  | edge p => simpa using ha p
  | neg _ ih => simpa using ih.neg
  | add _ _ ih => simpa using ih
  | comp _ _ ih jh => simpa using ih.comp jh
  | _ => simp

/-- Extend components additively over sum trees. -/
def extend (m : Q.Lane → C.Arr) : Tree Q → C.Arr
  | .leaf x => m x
  | .plus X Y => extend m X ⊞ extend m Y

attribute [simp] extend

theorem Hom.ext_on (h : a.Hom b m) (X : Tree Q) :
    extend m X :ₒ a.obj X ⟶ b.obj X := by
  induction X with
  | leaf x => simpa using h.on x
  | plus _ _ ih jh => simpa using ih.plus jh

theorem Hom.ext_nat (h : a.Hom b m) (ha : a.Valid) (hb : b.Valid)
    (w : Wire X Y) :
    b.eval w ⊚ extend m X = extend m Y ⊚ a.eval w := by
  induction w with
  | edge p => simpa using h.nat p
  | neg _ ih => rw [eval, eval, Arr.neg_comp, Arr.comp_neg, ih]
  | add _ _ ih jh =>
    rw [eval, eval, Arr.add_comp ((hb.eval _).par (hb.eval _)),
      Arr.comp_add _ ((ha.eval _).par (ha.eval _)), ih, jh]
  | comp _ _ ih jh => rw [eval, eval, Arr.comp_assoc, jh, ← Arr.comp_assoc, ih, Arr.comp_assoc]
  | _ =>
    simp [Arr.id_comp, Arr.comp_id, Arr.fst_plus, Arr.snd_plus, Arr.plus_inl,
      Arr.plus_inr, (h.ext_on _).src, (h.ext_on _).tgt]

theorem extend_iso (hm : ∀ x, (m x).Iso) (X : Tree Q) : (extend m X).Iso := by
  induction X with
  | leaf x => simpa using hm x
  | plus _ _ ih jh => simpa using ih.plus jh

theorem extend_shortExact (h : ∀ x, ShortExact (m x) (n x)) (X : Tree Q) :
    ShortExact (extend m X) (extend n X) := by
  induction X with
  | leaf x => simpa using h x
  | plus _ _ ih jh => simpa using ih.plus jh

theorem Valid.id (ha : a.Valid) : a.Hom a (fun x => (a.ob x).id) where
  on _ := ⟨rfl, rfl⟩
  nat _ _ _ := (Arr.comp_id (ha _).src).trans (Arr.id_comp (ha _).tgt).symm

theorem Hom.comp (h : b.Hom c n) (k : a.Hom b m) :
    a.Hom c (fun x => n x ⊚ m x) where
  on x := (h.on x).comp (k.on x)
  nat _ _ _ := by rw [← Arr.comp_assoc, h.nat, Arr.comp_assoc, k.nat, Arr.comp_assoc]

theorem Valid.inl (ha : a.Valid) (hb : b.Valid) :
    a.Hom (a ⊞ b) (fun x => (a.ob x).inl (b.ob x)) where
  on _ := ⟨rfl, rfl⟩
  nat _ _ _ := by rw [plus_arr, Arr.plus_inl (ha _).src (hb _).src, (ha _).tgt, (hb _).tgt]

theorem Valid.inr (ha : a.Valid) (hb : b.Valid) :
    b.Hom (a ⊞ b) (fun x => (a.ob x).inr (b.ob x)) where
  on _ := ⟨rfl, rfl⟩
  nat _ _ _ := by rw [plus_arr, Arr.plus_inr (ha _).src (hb _).src, (ha _).tgt, (hb _).tgt]

theorem Valid.fst (ha : a.Valid) (hb : b.Valid) :
    (a ⊞ b).Hom a (fun x => (a.ob x).fst (b.ob x)) where
  on _ := ⟨rfl, rfl⟩
  nat _ _ _ := by rw [plus_arr, Arr.fst_plus (ha _).tgt (hb _).tgt, (ha _).src, (hb _).src]

theorem Valid.snd (ha : a.Valid) (hb : b.Valid) :
    (a ⊞ b).Hom b (fun x => (a.ob x).snd (b.ob x)) where
  on _ := ⟨rfl, rfl⟩
  nat _ _ _ := by rw [plus_arr, Arr.snd_plus (ha _).tgt (hb _).tgt, (ha _).src, (hb _).src]

theorem Hom.copair (h : a.Hom c m) (k : b.Hom c n) (ha : a.Valid) (hb : b.Valid) :
    (a ⊞ b).Hom c (fun x => (m x).copair (n x)) where
  on x := (h.on x).copair (k.on x)
  nat _ _ _ := by
    rw [Arr.comp_copair, plus_arr, Arr.copair_plus, h.nat, k.nat] <;>
      simp [(ha _).tgt, (hb _).tgt, (h.on _).src, (k.on _).src, (h.on _).tgt, (k.on _).tgt]

theorem Hom.map (h : a.Hom b m) (ha : a.Valid) (hb : b.Valid)
    (F : C.Map D) [F.Total] :
    (a.map F).Hom (b.map F) (fun x => F.arr (m x)) where
  on x := by simp [(h.on x).src, (h.on x).tgt]
  nat _ _ _ := by
    rw [map_arr, map_arr, ← F.arr_comp, ← F.arr_comp, h.nat] <;>
      simp [(h.on _).src, (h.on _).tgt, (ha _).tgt, (hb _).src]

theorem Valid.trans (ha : a.Valid) {F G : C.Map D} [F.Total] (η : F.Trans G) :
    (a.map F).Hom (a.map G) (fun x => η.app (a.ob x)) where
  on x := η.on _
  nat _ _ p := by simpa [(ha _).src, (ha _).tgt] using η.natural' (a.arr p) (by simp) (by simp)

end Rep

end OAI.NumberTheory.BSD.RADCOM.C06.PP
