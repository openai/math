module

public import OAI.NumberTheory.BSD.Cat.Retain.Ops
public import OAI.NumberTheory.BSD.Cat.FiberKit
import OAI.NumberTheory.BSD.Cat.SeedBounded
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

/-- Essentially Type 2 on objects. -/
class Sized (S : AddSeed) : Prop where
  skel : ∃ (ι : Type 2) (A : ι → S.Obj), ∀ a, ∃ i, Nonempty (a ≅ₚ A i)

universe v

instance sizedZero (S : AddSeed.{0,v}) : S.Sized :=
  ⟨ULift.{2} S.Obj, ULift.down, fun a => ⟨⟨a⟩,⟨.refl a⟩⟩⟩

instance sizedOne (S : AddSeed.{1,v}) : S.Sized :=
  ⟨ULift.{2} S.Obj, ULift.down, fun a => ⟨⟨a⟩,⟨.refl a⟩⟩⟩

instance sizedTwo (S : AddSeed.{2,v}) : S.Sized :=
  ⟨S.Obj, fun a => a, fun a => ⟨a,⟨.refl a⟩⟩⟩

theorem EssSmall.sized {S : AddSeed} (h : S.EssSmall) : S.Sized := by
  obtain ⟨ι,A,h⟩ := h
  refine ⟨ULift.{2} ι, fun i => A i.down, fun a => ?_⟩
  obtain ⟨i,e⟩ := h a
  exact ⟨⟨i⟩,e⟩

namespace Model.Retain
open Stage Stage.Obj

/-! ## Reindex presentations to a small skeleton -/

variable (S : AddSeed) [S.Sized]

def Idx : Type 2 := (Sized.skel (S := S)).choose

def label : Idx S → S.Obj := (Sized.skel (S := S)).choose_spec.choose

theorem exists_label (a : S.Obj) : ∃ i, Nonempty (a ≅ₚ label S i) :=
  (Sized.skel (S := S)).choose_spec.choose_spec a

def labelIso (a : S.Obj) : a ≅ₚ label S (exists_label S a).choose :=
  (exists_label S a).choose_spec.some

variable {S} {G : Stage} {M : S.Model G}
variable {a b : S.Obj} {X Y : G.Obj}

variable (R : M.Retain)

structure Mark (X : G.Obj) : Type 2 where
  idx : Idx S
  rep : R.Rep (label S idx) X

namespace Rep
variable {R}

def mark (x : R.Rep a X) : R.Mark X :=
  ⟨_, x.reindex (labelIso S a)⟩

theorem wire_mark (x : R.Rep a X) : x.Wire x.mark.rep X.id :=
  x.wire_reindex _

theorem wire_unmark (x : R.Rep a X) : x.mark.rep.Wire x X.id :=
  x.wire_reindex' _

theorem ok_mark (x : R.Rep a X) (U : X.Cut) : x.mark.rep.Ok U ↔ x.Ok U :=
  x.ok_reindex _ U

variable {x : R.Rep a X} {y : R.Rep b Y} {f : X ⟶ₒ Y}

theorem Wire.mark_src (h : x.Wire y f) : x.mark.rep.Wire y f :=
  h.comp x.wire_unmark
theorem Wire.mark_tgt (h : x.Wire y f) : x.Wire y.mark.rep f :=
  y.wire_mark.comp h

end Rep

theorem exists_pi {ι : Type} [Finite ι] {X : ι → G.Obj} (x : ∀ i, R.Mark (X i)) :
    ∃ z : R.Mark (G.pi X), ∀ i, z.rep.Wire (x i).rep (eval X i) := by
  obtain ⟨_,y,h⟩ := Rep.exists_pi (fun i => (x i).rep)
  exact ⟨y.mark, fun i => (h i).mark_src⟩

/-! ## The stage and model -/

@[implicit_reducible] def kit : G.FiberKit where
  Mark := R.Mark
  wire x y := x.rep.wires y.rep
  mp x y := (x.rep.prod y.rep).mark
  mPi x := (R.exists_pi x).choose
  mt x e := ⟨x.idx, x.rep.trans e⟩
  wid x := x.rep.wire_id
  wcomp := Rep.Wire.comp
  winv := Rep.Wire.symm
  wfst x y := (x.rep.wire_fst y.rep).mark_src
  wsnd x y := (x.rep.wire_snd y.rep).mark_src
  winl x y := (x.rep.wire_inl y.rep).mark_tgt
  winr x y := (x.rep.wire_inr y.rep).mark_tgt
  weval x := (R.exists_pi x).choose_spec
  wtrans x e := x.rep.wire_trans e
  ok x := x.rep.Ok
  ms x U h := ⟨x.idx, x.rep.sub U h⟩
  mq x U h := ⟨x.idx, x.rep.quot U h⟩
  ok_ker := Rep.Wire.ok_ker
  ok_range := Rep.Wire.ok_range
  wincl x := x.rep.wire_incl
  wproj x := x.rep.wire_proj

/-- The category of retained intervals. -/
abbrev stage : Stage := R.kit.stage

/-- Concrete exact inclusion. -/
abbrev forget : Stage.AddFun R.stage G := R.kit.forget

@[implicit_reducible] def model : S.Model R.stage where
  obj a := R.kit.obj (R.seed a).mark
  map α := R.kit.liftHom _ _ (M.map α) (R.wire_seed α).mark_src.mark_tgt
  map_id a := R.forget.injective_map (M.map_id a)
  map_comp f g := R.forget.injective_map (M.map_comp f g)
  map_add f g := R.forget.injective_map (M.map_add f g)

/-- Concrete cut map on seed objects. -/
@[implicit_reducible] def cut (U : (R.model.obj a).Cut) : (M.obj a).Cut :=
  R.kit.cut U

theorem forget_cut (U : (R.model.obj a).Cut) : R.forget.cut U = R.cut U :=
  R.kit.forget_cut U

theorem kit_ok_seed (U : (M.obj a).Cut) :
    R.kit.ok (R.kit.mark (R.model.obj a)) U ↔ R.ok a U :=
  ((R.seed a).ok_mark U).trans (R.ok_seed U)

theorem ok_cut (U : (R.model.obj a).Cut) : R.ok a (R.cut U) :=
  (R.kit_ok_seed _).mp (R.kit.ok_cut U)

@[implicit_reducible] def liftCut (U : (M.obj a).Cut) (h : R.ok a U) : (R.model.obj a).Cut :=
  R.kit.liftCut (R.model.obj a) U ((R.kit_ok_seed U).mpr h)

theorem ok_iff (U : (M.obj a).Cut) :
    R.ok a U ↔ ∃ V : (R.model.obj a).Cut, R.cut V = U := by
  constructor
  · exact fun h => ⟨R.liftCut U h, rfl⟩
  · rintro ⟨V,rfl⟩
    exact R.ok_cut V

theorem generates : R.model.Generates := by
  apply R.model.generates_of_span
  intro X
  let x : R.Mark (R.forget.obj X) := R.kit.mark X
  let a := label S x.idx
  let Z := R.kit.obj ⟨x.idx, x.rep.cover⟩
  exact ⟨a, Z,
    R.kit.liftHom Z (R.model.obj a) x.rep.i x.rep.wire_i.mark_tgt,
    R.kit.liftHom Z X x.rep.p x.rep.wire_p,
    x.rep.inj, x.rep.surj⟩

theorem bounded (hs : S.EssSmall) : R.stage.Bounded :=
  R.generates.bounded hs

theorem full [G.Full] (h : ∀ a, IsClosed {U | R.ok a U}) : R.stage.Full := by
  apply R.kit.full
  intro X x
  have hc : Continuous x.rep.pull :=
    x.rep.i.continuous_map.comp x.rep.p.continuous_comap
  exact (h _).preimage hc

omit [S.Sized] in
theorem sup {U V : (M.obj a).Cut} (hu : R.ok a U) (hv : R.ok a V) :
    R.ok a (U ⊔ V) := by
  refine Has.ok (((((R.has_mem hu).pull (S.fst a a)).and
    ((R.has_mem hv).pull (S.snd a a))).push (S.fst a a + S.snd a a)).congr (fun z => ?_))
  rw [M.map_add, Cut.mem_sup]
  constructor
  · rintro ⟨w,⟨h1,h2⟩,e⟩
    exact ⟨_,h1,_,h2,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨w,hw⟩ := (M.prodIso a a).surjective (x,y)
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hw
    exact ⟨w,⟨hx,hy⟩,e⟩

end Model.Retain
end OAI.NumberTheory.ShaFiniteness.AddSeed
