module

public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
import OAI.NumberTheory.BSD.Cat.Henkin.Point
import OAI.NumberTheory.BSD.Cat.Henkin.Weight
import OAI.NumberTheory.BSD.Cat.Slice
import OAI.NumberTheory.BSD.Cat.Retain

/-!
# Realization theorem

Starting from a regular doctrine, we have constructed concrete
points (`Points`). We now assemble a Stage. Start with the category
of all abelian groups (length zero). Retain on generators exactly
the predicate subobjects; generate a Stage of subquotients. Finally
reweight, extending the prescribed length on predicates.

The proof keeps the concrete elements on generator objects, ensuring
principality and existence of generic elements for cuts.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Function
open AddSeed
open Stage.Obj (Cut)
open Stage.Obj.Hom

variable {S : AddSeed} {D : Doctrine S} {C : Stage}

/-! ## Generic elements in subquotients -/

namespace Stage.Obj

structure Rich (A : C.Obj) : Prop where
  least (x : A) : ∃ U : A.Cut, ∀ V : A.Cut, x ∈ V ↔ U ≤ V
  element (U : A.Cut) : ∃ x : A, ∀ V : A.Cut, x ∈ V ↔ U ≤ V

variable {A B : C.Obj}

theorem Rich.surj (h : A.Rich) (p : A ⟶ₒ B) (hp : Surjective p) : B.Rich where
  least y := by
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨U,k⟩ := h.least x
    exact ⟨p.map U, fun V => (k (p.comap V)).trans (p.gc ..).symm⟩
  element U := by
    obtain ⟨x,k⟩ := h.element (p.comap U)
    exact ⟨p x, fun V => by
      rw [← mem_comap, k, ← p.gc, map_comap_of_surjective hp]⟩

theorem Rich.inj (h : A.Rich) (i : B ⟶ₒ A) (hi : Injective i) : B.Rich where
  least y := by
    obtain ⟨U,k⟩ := h.least (i y)
    refine ⟨i.comap U, fun V => ⟨fun hy => ?_, fun e =>
      e (mem_comap.mpr ((k U).mpr le_rfl))⟩⟩
    exact (i.comap_mono ((k _).mp (i.map_mem hy))).trans_eq
      (comap_map_of_injective hi V)
  element U := by
    obtain ⟨x,k⟩ := h.element (i.map U)
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ((k _).mpr le_rfl)
    refine ⟨y, fun V => ⟨fun hv => ?_, fun e => e hy⟩⟩
    have t := (k _).mp (i.map_mem hv)
    rwa [i.gc, comap_map_of_injective hi] at t

theorem generic_of_rich (M : S.Model C) (gen : M.Generates)
    (h : ∀ X, (M.obj X).Rich) : C.Generic := by
  have k (A : C.Obj) : A.Rich := by
    obtain ⟨X,D,N,_,⟨i⟩⟩ := gen A
    exact ((h X).inj N.incl N.incl_injective).surj (i.hom.comp (D.cls N))
      (i.surjective.comp (D.cls_surjective _))
  exact ⟨fun x => (k _).least x, fun U => (k _).element U⟩

end Stage.Obj

namespace Doctrine

/-! ## Adding the length -/

structure Draft (D : Doctrine S) (C : Stage) extends S.Model C where
  cut {X} : D.Cut X → (obj X).Cut
  cut_le {X} {U V : D.Cut X} : cut U ≤ cut V ↔ U ≤ V
  surj (X) : Surjective (cut (X := X))
  bot (X) : cut (⊥ : D.Cut X) = ⊥
  inf {X} (U V : D.Cut X) : cut (U ⊓ V) = cut U ⊓ cut V
  pull {X Y : S.Obj} (f : X ⟶ₚ Y) (V : D.Cut Y) :
    cut (D.pull f V) = (map f).comap (cut V)
  push {X Y : S.Obj} (f : X ⟶ₚ Y) (U : D.Cut X) :
    cut (D.push f U) = (map f).map (cut U)
  least {X} (x : obj X) : ∃ U : D.Cut X, ∀ V : D.Cut X, x ∈ cut V ↔ U ≤ V
  attained {X} (U : D.Cut X) : ∃ x : obj X, ∀ V : D.Cut X, x ∈ cut V ↔ U ≤ V
  gen : toModel.Generates

namespace Draft

variable (M : D.Draft C) {X : S.Obj}

theorem rich (X) : (M.obj X).Rich where
  least x := by
    obtain ⟨U,k⟩ := M.least x
    refine ⟨M.cut U, fun V => ?_⟩
    obtain ⟨_,rfl⟩ := M.surj X V
    rw [k, M.cut_le]
  element U := by
    obtain ⟨U,rfl⟩ := M.surj X U
    obtain ⟨x,k⟩ := M.attained U
    refine ⟨x, fun V => ?_⟩
    obtain ⟨_,rfl⟩ := M.surj X V
    rw [k, M.cut_le]

def wt (U : (M.obj X).Cut) : ℝ := D.wt (M.surj X U).choose

theorem wt_cut (U : D.Cut X) : M.wt (M.cut U) = D.wt U :=
  let e := (M.surj X (M.cut U)).choose_spec
  le_antisymm (D.wt_mono (M.cut_le.mp e.le)) (D.wt_mono (M.cut_le.mp e.ge))

def pricing : M.toModel.Pricing where
  wt := M.wt
  bot X := by rw [← M.bot, wt_cut, D.wt_bot]
  mono := by
    intro X A B h
    obtain ⟨_,rfl⟩ := M.surj X A
    obtain ⟨_,rfl⟩ := M.surj X B
    rw [wt_cut, wt_cut]
    exact D.wt_mono (M.cut_le.mp h)
  rank f U := by
    obtain ⟨_,rfl⟩ := M.surj _ U
    rw [← (M.map f).comap_bot, ← M.bot, ← M.pull, ← M.push,
        ← M.inf, wt_cut, wt_cut, wt_cut]
    exact D.wt_push ..

variable (s : C.Slice) [s.Law]

theorem generic [C.Generic] : s.stage.Generic where
  least {A} x := by
    obtain ⟨U,h⟩ := Stage.Generic.least (X := s.forget.obj A) x
    exact ⟨s.cut.symm U, fun V => h (s.cut V)⟩
  element U := by
    obtain ⟨x,h⟩ := Stage.Generic.element (s.cut U)
    exact ⟨x, fun V => h (s.cut V)⟩

variable (allOk : ∀ A, s.ok A)

@[implicit_reducible]
def wrap (allOk : ∀ A, s.ok A) : S.Model s.stage where
  obj X := s.wrap (M.obj X) (allOk _)
  map f := s.wrapHom _ _ (M.map f)
  map_id _ := by rw [M.map_id]; rfl
  map_comp _ _ := by rw [M.map_comp]; rfl
  map_add _ _ := by rw [M.map_add]; rfl

theorem wrap_gen : (M.wrap s allOk).Generates := by
  intro A
  obtain ⟨X,B,T,h,⟨i⟩⟩ := M.gen (s.forget.obj A)
  exact ⟨X,s.wrapCut (allOk _) B, s.wrapCut (allOk _) T, h, ⟨s.preimageIso i⟩⟩

def realization (allOk : ∀ A, s.ok A)
    (h : ∀ X (U : D.Cut X), s.len (M.cut U) = D.wt U) :
    D.Realization s.stage where
  toModel := M.wrap s allOk
  cut U := s.wrapCut (allOk _) (M.cut U)
  cut_le := M.cut_le
  surj X := (s.wrapCut (allOk _)).surjective.comp (M.surj X)
  cut_pull f V := by rw [M.pull]; rfl
  cut_push f U := by rw [M.push]; rfl
  len_cut U := (s.len_wrapCut ..).trans (h _ U)
  gen := M.wrap_gen s allOk

include M in
theorem realize [C.Bounded] : D.Realizable := by
  obtain ⟨L,hL,hadd,hwt⟩ := M.pricing.extend M.gen
  let t : C.Slice := ⟨fun _ => True, L⟩
  let : t.Law := {
    ok_zero := fun _ => trivial
    ok_inj := fun _ _ _ => trivial
    ok_surj := fun _ _ _ => trivial
    ok_prod := fun _ _ => trivial
    wt_nonneg := fun _ => hL _
    wt_short := fun _ _ _ h => hadd h
  }
  have := Stage.Obj.generic_of_rich M.toModel M.gen M.rich
  exact ⟨t.stage, inferInstance, generic t,
    ⟨M.realization t (fun _ => trivial)
      (fun X U => (hwt X (M.cut U)).trans (M.wt_cut U))⟩⟩

end Draft

/-! ## Starting without length -/

namespace Points

@[implicit_reducible] def allGroups : Stage where
  Mark _ := PUnit
  adm _ _ := True
  wt _ _ := 0
  wire _ _ := ⊤
  mp _ _ := .unit
  mPi _ := .unit
  ms _ _ _ := .unit
  mq _ _ _ := .unit
  mt _ _ := .unit
  adm_bot _ := trivial
  adm_top _ := trivial
  adm_inf _ _ _ _ _ := trivial
  adm_sup _ _ _ _ _ := trivial
  wt_bot _ := rfl
  wt_mono _ _ _ _ _ _ := le_rfl
  wt_val _ _ _ _ _ := rfl
  adm_map _ _ := trivial
  adm_comap _ _ := trivial
  wt_map _ _ := add_zero _
  wid _ := trivial
  wcomp _ _ := trivial
  wpair _ _ := trivial
  wfst _ _ := trivial
  wsnd _ _ := trivial
  weval _ _ := trivial
  wincl _ _ _ := trivial
  wproj _ _ _ := trivial
  wtrans _ _ := trivial

variable (P : Points.{1} D)

@[implicit_reducible] def ambient : S.Model allGroups where
  obj X := ⟨P.α X, PUnit.unit⟩
  map f := ⟨P.map f, Stage.Obj.IsHom.wire trivial⟩
  map_id _ := Stage.Obj.Hom.ext (fun x => P.map_id x)
  map_comp g f := Stage.Obj.Hom.ext (P.map_comp g f)
  map_add f g := Stage.Obj.Hom.ext (P.map_add f g)

variable {X : S.Obj}

def pred (U : D.Cut X) : (P.ambient.obj X).Cut :=
  ⟨P.cut U,trivial⟩

@[implicit_reducible] def retain : P.ambient.Retain where
  ok _ V := ∃ U, P.pred U = V
  top X := ⟨⊤, Cut.sg_injective (P.cut_top X)⟩
  bot X := ⟨⊥, Cut.sg_injective (P.cut_bot X)⟩
  inf := by
    rintro X _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    exact ⟨U ⊓ V, Cut.sg_injective (P.cut_inf U V)⟩
  map := by
    rintro X Y f _ ⟨U,rfl⟩
    exact ⟨D.push f U, Cut.sg_injective (P.cut_push f U)⟩
  comap := by
    rintro X Y f _ ⟨U,rfl⟩
    exact ⟨D.pull f U, Cut.sg_injective (P.cut_pull f U)⟩

def liftCut [S.Sized] (U : D.Cut X) : (P.retain.model.obj X).Cut :=
  P.retain.liftCut (P.pred U) ⟨U,rfl⟩

def draft [S.Sized] : D.Draft P.retain.stage where
  toModel := P.retain.model
  cut := P.liftCut
  cut_le := P.cut_le
  surj _ V := by
    obtain ⟨U,h⟩ := P.retain.ok_cut V
    exact ⟨U, Cut.sg_injective (without_expected_type congrArg Stage.Obj.Cut.sg h)⟩
  bot X := Cut.sg_injective (P.cut_bot X)
  inf U V := Cut.sg_injective (P.cut_inf U V)
  pull f V := Cut.sg_injective (P.cut_pull f V)
  push f U := Cut.sg_injective (P.cut_push f U)
  least x := P.principal x
  attained U := P.attained U
  gen := P.retain.generates

end Points

/-- Realization of additive doctrines, preserving predicate structure
and weight. -/
public theorem realize (D : Doctrine S) (hr : D.Regular)
    (hs : S.EssSmall) (hc : D.Small) :
    ∃ C : Stage, C.Bounded ∧ C.Generic ∧ Nonempty (D.Realization C) := by
  obtain ⟨P⟩ := D.small_points hr hs hc
  have := hs.sized
  have := P.retain.bounded hs
  exact P.draft.realize

end ShaFiniteness.Doctrine
