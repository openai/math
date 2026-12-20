module

public import OAI.NumberTheory.BSD.Cat.FunDefs
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

/-- Marked objects and allowed maps, with finite products. -/
structure WireKit (G : Stage) where
  Mark : G.Obj → Type 2
  wire {X Y} (x : Mark X) (y : Mark Y) : AddSubgroup (X ⟶ₒ Y)

  mp {X Y} (x : Mark X) (y : Mark Y) : Mark (X ×ₒ Y)
  mPi {ι : Type} [Finite ι] {X : ι → G.Obj} (x : ∀ i, Mark (X i)) : Mark (G.pi X)
  mt {X Y} (x : Mark X) (e : X ≅ₒ Y) : Mark Y

  wid {X} (x : Mark X) : X.id ∈ wire x x
  wcomp {X Y Z} {x : Mark X} {y : Mark Y} {z : Mark Z} {g f} :
    g ∈ wire y z → f ∈ wire x y → g.comp f ∈ wire x z
  winv {X Y} {x : Mark X} {y : Mark Y} (e : X ≅ₒ Y) :
    e.hom ∈ wire x y → e.symm.hom ∈ wire y x
  wfst {X Y} (x : Mark X) (y : Mark Y) : fst X Y ∈ wire (mp x y) x
  wsnd {X Y} (x : Mark X) (y : Mark Y) : snd X Y ∈ wire (mp x y) y
  winl {X Y} (x : Mark X) (y : Mark Y) : inl X Y ∈ wire x (mp x y)
  winr {X Y} (x : Mark X) (y : Mark Y) : inr X Y ∈ wire y (mp x y)
  weval {ι : Type} [Finite ι] {X : ι → G.Obj} (x : ∀ i, Mark (X i)) (i : ι) :
    eval X i ∈ wire (mPi x) (x i)
  wtrans {X Y} (x : Mark X) (e : X ≅ₒ Y) : e.hom ∈ wire x (mt x e)

/-- A substage construction over a fixed stage. -/
structure FiberKit (G : Stage) extends WireKit G where
  ok {X} (x : Mark X) : X.Cut → Prop
  ms {X} (x : Mark X) (U : X.Cut) : ok x U → Mark U.sub
  mq {X} (x : Mark X) (U : X.Cut) : ok x U → Mark U.quot

  ok_ker {X Y} {x : Mark X} {y : Mark Y} {f} : f ∈ wire x y → ok x f.ker
  ok_range {X Y} {x : Mark X} {y : Mark Y} {f} : f ∈ wire x y → ok y f.range
  wincl {X} (x : Mark X) (U : X.Cut) (h : ok x U) : U.incl ∈ wire (ms x U h) x
  wproj {X} (x : Mark X) (U : X.Cut) (h : ok x U) : U.proj ∈ wire x (mq x U h)

variable {G : Stage} {X Y Z : G.Obj}

namespace WireKit
variable (K : WireKit G)

structure Closed : Prop where
  kernel {X Y : G.Obj} {x : K.Mark X} {y : K.Mark Y} {f} : f ∈ K.wire x y →
    ∃ (Z : G.Obj) (z : K.Mark Z), ∃ g ∈ K.wire z x, Function.Injective g ∧ g.range = f.ker
  cokernel {X Y : G.Obj} {x : K.Mark X} {y : K.Mark Y} {f} : f ∈ K.wire x y →
    ∃ (Z : G.Obj) (z : K.Mark Z), ∃ g ∈ K.wire y z, Function.Surjective g ∧ g.ker = f.range

theorem wprod {x : K.Mark X} {y : K.Mark Y} {z : K.Mark Z}
    {f : X ⟶ₒ Y} {g : X ⟶ₒ Z} (hf : f ∈ K.wire x y) (hg : g ∈ K.wire x z) :
    f.prod g ∈ K.wire x (K.mp y z) := by
  have e : f.prod g = (inl ..).comp f + (inr ..).comp g := by
    ext
    simp
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [e]
  exact (K.wire ..).add_mem (K.wcomp (K.winl ..) hf) (K.wcomp (K.winr ..) hg)

def IsRange (x : K.Mark X) (U : X.Cut) : Prop :=
  ∃ (W : G.Obj) (w : K.Mark W), ∃ g ∈ K.wire w x, g.range = U

theorem exists_sub (h : K.Closed) (x : K.Mark X) (U : X.Cut) (hu : K.IsRange x U) :
    ∃ z, U.incl ∈ K.wire z x := by
  obtain ⟨_, _, _, ha, ea⟩ := hu
  obtain ⟨_, _, _, hb, _, eb⟩ := h.cokernel ha
  obtain ⟨W, w, g, hg, gi, eg⟩ := h.kernel hb
  have e : g.range = U := eg.trans (eb.trans ea)
  let s : W ≅ₒ U.sub := {
    hom := g.restrict U e.le
    bijective := by
      constructor
      · intro a b hab
        exact gi (congrArg U.incl hab)
      · intro u
        have hu : U.incl u ∈ g.range := e.symm ▸ U.incl_mem u
        obtain ⟨b, hb⟩ := Hom.mem_range.mp hu
        exact ⟨b, U.incl_injective hb⟩ }
  refine ⟨K.mt w s, ?_⟩
  have : U.incl = g.comp s.symm.hom :=
    Hom.ext fun u => congrArg U.incl (s.apply_symm_apply u).symm
  rw [this]
  exact K.wcomp hg (K.winv _ (K.wtrans w s))

theorem exists_quot (h : K.Closed) (x : K.Mark X) (U : X.Cut) (hu : K.IsRange x U) :
    ∃ z, U.proj ∈ K.wire x z := by
  obtain ⟨_, _, _, ha, ea⟩ := hu
  obtain ⟨W, w, g, hg, gs, eg⟩ := h.cokernel ha
  have e : g.ker = U := eg.trans ea
  let s : U.quot ≅ₒ W := {
    hom := g.descend U e.ge
    bijective := by
      constructor
      · intro a b
        obtain ⟨a, rfl⟩ := U.proj_surjective a
        obtain ⟨b, rfl⟩ := U.proj_surjective b
        simp only [Hom.descend_proj, U.proj_eq_proj]
        rw [← e, Hom.mem_ker, map_sub, sub_eq_zero]
        exact id
      · intro w
        obtain ⟨v, rfl⟩ := gs w
        exact ⟨U.proj v, rfl⟩ }
  refine ⟨K.mt w s.symm, ?_⟩
  have : U.proj = s.symm.hom.comp g :=
    Hom.ext fun v => (s.symm_apply_apply (U.proj v)).symm
  rw [this]
  exact K.wcomp (K.wtrans w s.symm) hg

/-- Fill in cuts and marks on subquotients, by existence of kernels/cokernels. -/
def finish (h : K.Closed) : FiberKit G where
  toWireKit := K
  ok := K.IsRange
  ms x U hu := (K.exists_sub h x U hu).choose
  mq x U hu := (K.exists_quot h x U hu).choose
  ok_ker hf := by
    obtain ⟨_, _, _, hg, _, e⟩ := h.kernel hf
    exact ⟨_, _, _, hg, e⟩
  ok_range hf := ⟨_, _, _, hf, rfl⟩
  wincl x U hu := (K.exists_sub h x U hu).choose_spec
  wproj x U hu := (K.exists_quot h x U hu).choose_spec

end WireKit

namespace FiberKit
variable (K : FiberKit G)
variable {x : K.Mark X} {y : K.Mark Y}

theorem ok_bot (x : K.Mark X) : K.ok x ⊥ :=
  K.ok_ker (K.wid x) -- kernel of identity

theorem ok_top (x : K.Mark X) : K.ok x ⊤ := by
  simpa only [(Hom.range_eq_top (f := X.id)).mpr Function.surjective_id]
    using K.ok_range (K.wid x)

theorem ok_map {U : X.Cut} {f : X ⟶ₒ Y}
    (hf : f ∈ K.wire x y) (hu : K.ok x U) : K.ok y (f.map U) := by
  have e := K.ok_range (K.wcomp hf (K.wincl _ _ hu))
  rwa [Hom.range, Hom.comp_map, Hom.map_top, Cut.range_incl] at e

theorem ok_comap {V : Y.Cut} {f : X ⟶ₒ Y}
    (hf : f ∈ K.wire x y) (hv : K.ok y V) : K.ok x (f.comap V) := by
  have e := K.ok_ker (K.wcomp (K.wproj _ _ hv) hf)
  rwa [Hom.ker, Hom.comp_comap, Hom.comap_bot, Cut.ker_proj] at e

theorem ok_inf {U V : X.Cut} (hu : K.ok x U) (hv : K.ok x V) :
    K.ok x (U ⊓ V) := by
  have he : (U.proj.prod V.proj).ker = U ⊓ V := by
    ext
    rw [Hom.mem_ker, Hom.prod_apply, Prod.ext_iff, Cut.mem_inf]
    rw [← U.proj_eq_zero, ← V.proj_eq_zero]
    rfl
  rw [← he]
  exact K.ok_ker (K.wprod (K.wproj x U hu) (K.wproj x V hv))

theorem ok_sup {U V : X.Cut} (hu : K.ok x U) (hv : K.ok x V) :
    K.ok x (U ⊔ V) := by
  have hp := K.wproj x U hu
  have e := K.ok_comap hp (K.ok_map hp hv)
  rwa [Hom.comap_map, Cut.ker_proj] at e

theorem wire_of_graph {f : X ⟶ₒ Y} (hg : K.ok (K.mp x y) f.graph) :
    f ∈ K.wire x y := by
  have hf := K.wcomp (K.wfst x y) (K.wincl _ _ hg)
  let s : f.graph.sub ≅ₒ X :=
    ⟨(fst ..).comp f.graph.incl, by
      constructor
      · rintro ⟨⟨a,b⟩,hb⟩ ⟨⟨c,d⟩,hd⟩ e
        change f a = b at hb
        change f c = d at hd
        change a = c at e
        cases e; cases hb; cases hd; rfl
      · intro a
        exact ⟨⟨(a, f a), f.graph_mem a⟩, rfl⟩⟩
  have e : f = (snd X Y).comp (f.graph.incl.comp s.symm.hom) :=
    Hom.ext fun a => (congrArg f (s.apply_symm_apply a).symm).trans (s.symm a).property
  exact e.symm ▸ K.wcomp (K.wsnd x y) (K.wcomp (K.wincl _ _ hg) (K.winv s hf))

/-- Mark a group by both its base-stage structure and the additional marking. -/
structure Stamp (α : Type 1) [AddCommGroup α] where
  base : G.Mark α
  mark : K.Mark ⟨α, base⟩

variable {α β : Type 1} [AddCommGroup α] [AddCommGroup β]

@[implicit_reducible] def stamp (x : K.Mark X) : K.Stamp X :=
  ⟨X.mark, x⟩

@[implicit_reducible] def Stamp.obj {K : FiberKit G} (s : K.Stamp α) : G.Obj :=
  ⟨α, s.base⟩

def Adm (s : K.Stamp α) (U : AddSubgroup α) : Prop :=
  ∃ h : G.adm s.base U, K.ok s.mark ⟨U, h⟩

def spool (s : K.Stamp α) (t : K.Stamp β) : AddSubgroup (α →+ β) where
  carrier := {f | ∃ h : IsHom s.obj t.obj f, (⟨f,h⟩ : s.obj ⟶ₒ t.obj) ∈ K.wire s.mark t.mark}
  zero_mem' := ⟨IsHom.zero, (K.wire _ _).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨h,a⟩ ⟨k,b⟩
    exact ⟨h.add k, (K.wire _ _).add_mem a b⟩
  neg_mem' := by
    rintro _ ⟨h,a⟩
    exact ⟨h.neg, (K.wire _ _).neg_mem a⟩

theorem admOf {s : K.Stamp α} {U : s.obj.Cut} (hu : K.ok s.mark U) :
    K.Adm s U.sg := ⟨U.adm, hu⟩

/-- Concrete stage of marked objects; see `forget` for its functor into `G`. -/
@[implicit_reducible] def stage : Stage where
  Mark := K.Stamp
  adm := K.Adm
  wt s := G.wt s.base
  wire := K.spool
  mp s t := K.stamp (K.mp s.mark t.mark)
  mPi s := K.stamp (K.mPi (fun i => (s i).mark))
  ms s _ h := K.stamp (K.ms s.mark _ h.choose_spec)
  mq s _ h := K.stamp (K.mq s.mark _ h.choose_spec)
  mt s e := K.stamp (K.mt s.mark (s.obj.transportIso e))
  adm_bot s := without_expected_type K.admOf (s := s) (K.ok_bot s.mark)
  adm_top s := without_expected_type K.admOf (s := s) (K.ok_top s.mark)
  adm_inf s _ _ a b := without_expected_type K.admOf (s := s) (K.ok_inf a.choose_spec b.choose_spec)
  adm_sup s _ _ a b := without_expected_type K.admOf (s := s) (K.ok_sup a.choose_spec b.choose_spec)
  wt_bot s := G.wt_bot s.base
  wt_mono s _ _ a b := G.wt_mono s.base a.choose b.choose
  wt_val s _ _ a b := G.wt_val s.base a.choose b.choose
  adm_map := by
    rintro _ _ _ _ _ s _ _ ⟨_,hf⟩ ⟨_,h⟩
    exact without_expected_type K.admOf (s := s) (K.ok_map hf h)
  adm_comap := by
    rintro _ _ _ _ s _ _ _ ⟨_,hf⟩ ⟨_,h⟩
    exact without_expected_type K.admOf (s := s) (K.ok_comap hf h)
  wt_map := by
    rintro _ _ _ _ s t f U ⟨hf,_⟩ ⟨h,_⟩
    exact (⟨f,hf⟩ : s.obj ⟶ₒ t.obj).rank ⟨U,h⟩
  wid s := ⟨IsHom.id s.obj, K.wid s.mark⟩
  wcomp := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨h,a⟩ ⟨k,b⟩
    exact ⟨h.comp k, K.wcomp a b⟩
  wpair := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨h,a⟩ ⟨k,b⟩
    exact ⟨h.prod k, K.wprod a b⟩
  wfst s t := ⟨IsHom.fst s.obj t.obj, K.wfst s.mark t.mark⟩
  wsnd s t := ⟨IsHom.snd s.obj t.obj, K.wsnd s.mark t.mark⟩
  weval s i := ⟨(eval (fun j => (s j).obj) i).ok, K.weval (fun j => (s j).mark) i⟩
  wincl s _ h :=
    ⟨(Cut.incl (X := s.obj) ⟨_,h.choose⟩).ok, K.wincl s.mark _ h.choose_spec⟩
  wproj s _ h :=
    ⟨(Cut.proj (X := s.obj) ⟨_,h.choose⟩).ok, K.wproj s.mark _ h.choose_spec⟩
  wtrans s e :=
    ⟨(s.obj.transportIso e).hom.ok, K.wtrans s.mark (s.obj.transportIso e)⟩

/-! ## Passing between objects, cuts and arrows -/

section
variable {P Q : K.stage.Obj}

/-- Concrete inclusion into the ambient stage. Exact and faithful, preserving
lengths; commutes definitionally with products, finite sums and subquotients
taken with the concrete cut map `K.cut`. -/
@[implicit_reducible] def forget : AddFun K.stage G where
  obj P := Stamp.obj P.mark
  map {P Q} f :=
    { toFun := f.toFun
      ok := by
        obtain ⟨U, h⟩ := f.ok
        exact ⟨⟨U.sg, U.adm.choose⟩, h⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

@[implicit_reducible] def obj (x : K.Mark X) : K.stage.Obj :=
  ⟨X, K.stamp x⟩

@[implicit_reducible] def mark (P : K.stage.Obj) : K.Mark (K.forget.obj P) :=
  Stamp.mark P.mark

theorem obj_mark (P : K.stage.Obj) : K.obj (K.mark P) = P := rfl
theorem mark_obj (x : K.Mark X) : K.mark (K.obj x) = x := rfl

@[implicit_reducible] def cut (U : P.Cut) : (K.forget.obj P).Cut := ⟨U.sg, U.adm.choose⟩

theorem ok_cut (U : P.Cut) : K.ok (K.mark P) (K.cut U) := U.adm.choose_spec

@[implicit_reducible] def liftCut (P : K.stage.Obj)
    (U : (K.forget.obj P).Cut) (h : K.ok (K.mark P) U) : P.Cut :=
  ⟨U.sg, U.adm, h⟩

theorem wire_map (f : P ⟶ₒ Q) : K.forget.map f ∈ K.wire (K.mark P) (K.mark Q) :=
  K.wire_of_graph (K.ok_cut f.graph)

@[implicit_reducible] def liftHom (P Q : K.stage.Obj)
    (f : K.forget.obj P ⟶ₒ K.forget.obj Q)
    (h : f ∈ K.wire (K.mark P) (K.mark Q)) : P ⟶ₒ Q :=
  ⟨f.toFun, IsHom.wire (X := P) (Y := Q) (f := f.toAdd) ⟨f.ok, h⟩⟩

@[implicit_reducible] def liftIso (P Q : K.stage.Obj)
    (e : K.forget.obj P ≅ₒ K.forget.obj Q)
    (h : e.hom ∈ K.wire (K.mark P) (K.mark Q)) : P ≅ₒ Q :=
  ⟨K.liftHom P Q e.hom h, e.bijective⟩

theorem forget_cut (U : P.Cut) : K.forget.cut U = K.cut U :=
  (K.cut U).range_incl

instance : K.forget.Exact where
  map_lexact h := ⟨h.1, congrArg K.cut h.2⟩
  map_rexact h := ⟨congrArg K.cut h.1, h.2⟩

instance : K.forget.Faithful where
  injective_map h := Hom.ext (without_expected_type DFunLike.congr_fun h)

theorem cut_injective : Function.Injective (K.cut (P := P)) :=
  fun _ _ h => Cut.sg_injective (without_expected_type congrArg Cut.sg h)

open HeckeWeil.AR

theorem len_cut (U : P.Cut) : len (K.cut U) = len U := rfl

instance [G.Strict] : K.stage.Strict where
  cuts P := by
    constructor
    intro U V h
    exact without_expected_type strictMono_len (show K.cut U < K.cut V from h)

theorem isometry_cut [G.Strict] : Isometry (K.cut (P := P)) :=
  fun _ _ => rfl

theorem full [G.Full]
    (h : ∀ (X : G.Obj) (x : K.Mark X), IsClosed {U | K.ok x U}) : K.stage.Full where
  complete P := by
    have e : Set.range (K.cut (P := P)) = {U | K.ok (K.mark P) U} := by
      ext U
      exact ⟨by rintro ⟨V,rfl⟩; exact K.ok_cut V, fun h => ⟨K.liftCut P U h, rfl⟩⟩
    have hc : IsClosed (Set.range (K.cut (P := P))) := e.symm ▸ h _ _
    exact (completeSpace_iff_isComplete_range K.isometry_cut.isUniformInducing).mpr hc.isComplete

end
end FiberKit
end OAI.NumberTheory.ShaFiniteness.Stage
