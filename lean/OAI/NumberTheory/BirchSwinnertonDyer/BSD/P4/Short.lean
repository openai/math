module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry

/-! # Short stars under finite-place guards -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open P3.Stars Wide Shore

namespace Pond

open Slice

variable {ι M : Type} [DecidableEq ι] {R : P2.Realization}
    {p : Aster ι Unit → Prop} {W : M → Window}
    (X Y : Pond p W (Shore R))

/-- Pond lies in restricted category (incl junk). -/
structure On (S : Set Nat.Primes) : Prop where
  arr {a b : Test p} (h : a ≤ b) : (X.arr h).In S
  cut a s : (X.cut a s).In S
  inv {a b : Test p} {s} (h : a.Clip b s) : (X.inv h).In S
  remove m {a b : Test p} {j r} (h : a.Cover b j r (W m)) : (X.remove m h).In S

namespace On

variable {X Y} {S : Set Nat.Primes}

lemma step (h : X.On S) {a b} (e : Step p W a b) : (X.step e).In S := by
  cases e with
  | arr _ => exact h.arr _
  | cut _ _ => exact h.cut _ _
  | inv _ _ => exact h.inv _
  | remove _ _ _ _ => exact h.remove _ _

@[instance_reducible]
def lift (h : X.On S) : Pond p W (Shore.Restrict R S) where
  obj a := (X.obj a).restrict S
  arr k := (h.arr k).restrict
  cut a s := (h.cut a s).restrict
  inv k := (h.inv k).restrict
  remove m _ _ _ _ k := (h.remove m k).restrict

lemma lift_forget (h : X.On S) : h.lift.map (Shore.Restrict.forget R S) = X := rfl

lemma lift_step (h : X.On S) {a b} (e : Step p W a b) :
    (h.lift.step e).under = X.step e := by cases e <;> rfl

lemma lift_laws (h : X.On S) (l : X.Laws) : h.lift.Laws where
  arr_refl a := Restrict.ext (l.arr_refl a)
  arr_trans f g := Restrict.ext (l.arr_trans f g)
  cut_empty a := Restrict.ext (l.cut_empty a)
  cut_univ a := Restrict.ext (l.cut_univ a)
  cut_inter f g := Restrict.ext (l.cut_inter f g)
  cut_compl f := Restrict.ext (by
    rw [Restrict.sub_under]; exact l.cut_compl f)
  support f g := Restrict.ext (l.support f g)
  arr_cut f _ g := Restrict.ext (l.arr_cut f g)
  arr_inv f := Restrict.ext (l.arr_inv f)
  inv_arr f := Restrict.ext (l.inv_arr f)
  section_remove m _ _ _ _ f := Restrict.ext (l.section_remove m f)
  remove_arr m _ _ _ _ _ _ a b f g := Restrict.ext (l.remove_arr m a b f g)
  remove_cut m _ _ _ _ f _ g := Restrict.ext (l.remove_cut m f g)
  remove_comm m n _ _ _ _ _ _ _ _ a b f g := Restrict.ext (l.remove_comm m n a b f g)


@[instance_reducible]
def liftHom (h : X.On S) (k : Y.On S) (f : X ⟶ Y)
    (hf : ∀ a, (f.app a).In S) :
    h.lift ⟶ k.lift where
  app a := (hf a).restrict
  naturality e := by
    apply Restrict.ext
    rw [Restrict.comp_under,Restrict.comp_under,lift_step,lift_step]
    exact f.naturality e

end On
end Pond

namespace Ribbon.Valid

variable {C : Context} {X Y : Ribbon}
variable (hx : X.Valid C) (hy : Y.Valid C)

lemma allows_zero_ferry (h : X.Via Y) {A : Primary} {p : Nat.Primes}
    (short : Y.ShortAt p) (good : A.obj.GoodAt p) :
    (hx.ferry hy h A).Allows p 0 0 := by
  have z := hx.allows_ferry hy h A p 0
  by_cases e : X.star.root = Y.star.root
  · simpa [Toll.edge,Aster.primaryFee,Aster.connector_same e] using z

  have pos : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have d := (short_iff hy.arithmetic pos).mp short _ (Y.mem_leaves.mpr
    ⟨h.star.1 X.star.root_mem,e⟩)
  have k := Spoke.cost_good A good d.le
  simpa [Toll.edge,Aster.primaryFee,Aster.connector_move e,k] using z

end Ribbon.Valid

namespace Context

variable (C : Context)

/-- Coast at a bounded span. -/
abbrev Beach (ℓ : ℝ) := Slice.Test (C.stars.Short ℓ)

lemma forget_short (ℓ : ℝ) : C.stars.Short ℓ ≤ C.stars.Valid :=
  fun _ h => h.1

variable {ℓ : ℝ}

/-- To all-valid coast. -/
abbrev bay (a : C.Beach ℓ) : C.Coast :=
  a.incl (C.forget_short ℓ)

lemma beach_short (a : C.Beach ℓ) :
    (C.rock (C.bay a)).Short ℓ := by
  intro i hi
  obtain ⟨x,y,d,h⟩ := a.property.2 i ((C.rock (C.bay a)).mem_leaves.mp hi)
  exact ⟨x,y,d,fun _ => h ()⟩

variable {S : Set Nat.Primes} {Y : Primary}

lemma pondCoeff_in {Z : Primary} (f : Y ⟶ Z) (a : C.Coast) :
    ((C.pondCoeff f).app a).In S :=
  (C.fits_cCoeff f a).strict_in

lemma pond_arr_in {a b : C.Coast} (h : a ≤ b) (e : a.center = b.center) :
    ((C.pond Y).arr h).In S := by
  rw [pond_arr_fixed _ _ h e]
  exact (C.fits_cArr Y h e).strict_in

lemma pond_remove_in {m : Paddle C.R.b} {a b : C.Coast} {j r}
    (h : a.Cover b j r m.w) (hm : m.Allowed S) :
    ((C.pond Y).remove m h).In S := by
  refine (C.fits_cRemove m Y h).carry_in ?_
  intro p hp
  apply le_of_eq
  apply Finsupp.single_eq_of_ne
  exact fun e => hp (hm p e.symm)

variable {M : Type} (p : M → Paddle C.R.b)

/-- Shore-level short restriction with chosen labels. -/
abbrev beach (ℓ : ℝ) (p : M → Paddle C.R.b) (Y : Primary) :=
  ((C.pond Y).restrict (C.forget_short ℓ)).relabel p

lemma beach_laws : (C.beach ℓ p Y).Laws :=
  ((C.pond_laws Y).restrict _).relabel _

@[instance_reducible]
def beaches (ℓ : ℝ) (p : M → Paddle C.R.b) :
    Primary ⥤ Pond (C.stars.Short ℓ) (C.oars ∘ p) (Shore C.R) where
  obj := C.beach ℓ p
  map f := ((C.pondCoeff f).restrict (C.forget_short ℓ)).relabel p

  map_id Y := Pond.hom_ext fun a =>
    congrArg (fun f => f.app (C.bay a)) (C.ponds.map_id Y)
  map_comp f g := Pond.hom_ext fun a =>
    congrArg (fun t => t.app (C.bay a)) (C.ponds.map_comp f g)


variable (sp : Spaced ℓ S) (ok : ∀ i, (p i).Allowed S)

include sp in
lemma bay_shortAt (a : C.Beach ℓ) {q : Nat.Primes} (hq : q ∉ S) :
    (C.rock (C.bay a)).ShortAt q :=
  (C.beach_short a).mono (sp q hq).le

include sp ok in
lemma beach_on (e : Entry S Y) : (C.beach ℓ p Y).On S where
  arr {_ b} h q hq :=
    (C.rock_valid _).allows_zero_ferry _ (C.rock_via h)
      (C.bay_shortAt sp b hq) (e q hq)
  cut a s _ hq :=
    (C.rock_valid _).allows_cut Y (C.bay_shortAt sp a hq) s 0
  inv {a _} _ h _ hq :=
    (C.rock_valid _).allows_unclip _ Y
      (C.rock_clip (h.incl (C.forget_short _))) (C.bay_shortAt sp a hq) 0
  remove m _ _ _ _ _ :=
    C.pond_remove_in _ (ok m)

/-- Restrict to category with S allowed. -/
abbrev shortPond (sp : Spaced ℓ S) (ok : ∀ i, (p i).Allowed S)
    (e : Entry S Y) : Pond (C.stars.Short ℓ) (C.oars ∘ p) (Shore.Restrict C.R S) :=
  (C.beach_on p sp ok e).lift

lemma shortPond_laws (e : Entry S Y) :
    (C.shortPond p sp ok e).Laws :=
  (C.beach_on p sp ok e).lift_laws (C.beach_laws p)

lemma shortPond_forget (e : Entry S Y) :
    (C.shortPond p sp ok e).map (Shore.Restrict.forget _ _) = C.beach ℓ p Y :=
  rfl

lemma shortPond_step (e : Entry S Y) {a b}
    (t : Pond.Step (C.stars.Short ℓ) (C.oars ∘ p) a b) :
    ((C.shortPond p sp ok e).step t).under = (C.beach ℓ p Y).step t :=
  (C.beach_on p sp ok e).lift_step t

@[instance_reducible] def shortCoeff (sp : Spaced ℓ S) (ok : ∀ i, (p i).Allowed S)
    {Y Z : Primary} (ey : Entry S Y) (ez : Entry S Z) (f : Y ⟶ Z) :
    C.shortPond p sp ok ey ⟶ C.shortPond p sp ok ez :=
  (C.beach_on p sp ok ey).liftHom _ ((C.beaches ℓ p).map f)
    (fun a => C.pondCoeff_in f (C.bay a))

lemma shortCoeff_under {Z : Primary} (ey : Entry S Y) (ez : Entry S Z)
    (f : Y ⟶ Z) (a) :
    ((C.shortCoeff p sp ok ey ez f).app a).under =
      (C.pondCoeff f).app (C.bay a) := rfl


@[instance_reducible]
def shortPonds (sp : Spaced ℓ S) (ok : ∀ i, (p i).Allowed S) :
    Entries S ⥤ Pond (C.stars.Short ℓ) (C.oars ∘ p) (Shore.Restrict C.R S) where
  obj Y := C.shortPond p sp ok Y.2
  map f := C.shortCoeff p sp ok _ _ f.hom
  map_id Y := Pond.hom_ext fun a => Restrict.ext
    (congrArg (fun f => f.app (C.bay a)) (C.ponds.map_id Y.1))
  map_comp f g := Pond.hom_ext fun a => Restrict.ext
    (congrArg (fun t => t.app (C.bay a)) (C.ponds.map_comp f.hom g.hom))

lemma shortPond_crest (e : Entry S Y) {a b : C.Beach ℓ} (h : a.Shrink b) :
    ((C.shortPond p sp ok e).arr h.le).under.Crest :=
  C.pond_crest Y (h.incl (C.forget_short _))

end Context
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
