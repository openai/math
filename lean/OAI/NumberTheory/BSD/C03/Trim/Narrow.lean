module

public import OAI.NumberTheory.BSD.C03.Trim.Basic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Narrowing into the trimmed category

If the source is dense and trimmed (every generic object a subquotient of a
bundle fiber), any rank-scaling map into `B` lifts through `B.trim`.

See `Map.narrow` and `Map.Link.narrow`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage Obj Function

namespace TrimNarrow

/-! ## Carrying anchors to subquotients

An anchor for lifting `F` to `K.stage` identifies `F(X)` with the image of
some marked object `x`. The point is to have anchors such that all cuts
coming from the source are admissible. If this is true also on a binary
product of two anchors, the arrows between them can be lifted: consider
their graphs.

To obtain such anchors we begin with good ones on generators. Then pass
to subquotients, keeping a span from the generator anchor to the new
anchor. These spans are stable under direct products and tensor products
and let us transfer admissibility.
-/

section
variable {G H : Stage}

structure Anchor (F : AddFun G H) (K : FiberKit H) where
  X : G.Obj
  x : K.stage.Obj
  l : F.Link X (K.forget.obj x)

variable {F : AddFun G H} {K : FiberKit H}

namespace Anchor

def AllCuts (a : Anchor F K) : Prop :=
  ∀ U : a.X.Cut, K.ok (K.mark a.x) (a.l.cut U)

def prod (a b : Anchor F K) : Anchor F K :=
  ⟨a.X ×ₒ b.X, a.x ×ₒ b.x, a.l.prod b.l⟩

def rooted (F : AddFun G H) (K : FiberKit H) (X : G.Obj) (t : K.Mark (F.obj X)) :
    Anchor F K :=
  ⟨X, K.obj t, F.root X⟩

def Epi (a b : Anchor F K) : Prop :=
  ∃ (f : a.X ⟶ₒ b.X) (g : a.x ⟶ₒ b.x), Surjective f ∧ a.l.relHom b.l f (K.forget.map g)

def Mono (a b : Anchor F K) : Prop :=
  ∃ (f : a.X ⟶ₒ b.X) (g : a.x ⟶ₒ b.x), Injective f ∧ a.l.relHom b.l f (K.forget.map g)

/-- A span `a ↠ z ↩ b` of anchors. -/
def Spans (a b : Anchor F K) : Prop :=
  ∃ z, a.Epi z ∧ b.Mono z

variable {a b a' b' : Anchor F K}

theorem spans_self (a : Anchor F K) : a.Spans a :=
  ⟨a, ⟨a.X.id, a.x.id, surjective_id, a.l.rel_id⟩,
    ⟨a.X.id, a.x.id, injective_id, a.l.rel_id⟩⟩

theorem Spans.prod (h : a.Spans b) (h' : a'.Spans b') :
    (a.prod a').Spans (b.prod b') := by
  obtain ⟨z, ⟨p,q,hp,r⟩, ⟨i,j,hi,s⟩⟩ := h
  obtain ⟨z', ⟨p',q',hp',r'⟩, ⟨i',j',hi',s'⟩⟩ := h'
  exact ⟨z.prod z',
      ⟨p.prodMap p', q.prodMap q', hp.prodMap hp', r.prodMap r'⟩,
      ⟨i.prodMap i', j.prodMap j', hi.prodMap hi', s.prodMap s'⟩⟩

theorem wire (h : (a.prod b).AllCuts) {f : a.X ⟶ₒ b.X} {g}
    (r : a.l.relHom b.l f g) :
    g ∈ K.wire (K.mark a.x) (K.mark b.x) := by
  apply K.wire_of_graph
  rw [← r.graph.eq]
  exact h f.graph

section
variable [G.Tensor] [H.Tensor] [K.Tensor] [F.Monoidal]

def tens (a b : Anchor F K) : Anchor F K :=
  ⟨a.X ⊗ₒ b.X, a.x ⊗ₒ b.x, a.l.tens b.l⟩

def unit (F : AddFun G H) [F.Monoidal] (K : FiberKit H) [K.Tensor] : Anchor F K :=
  ⟨G.unit, K.stage.unit, F.unitLink⟩

theorem Spans.tens [G.TensorFlat] (h : a.Spans b) (h' : a'.Spans b') :
    (a.tens a').Spans (b.tens b') := by
  obtain ⟨z, ⟨p,q,hp,r⟩, ⟨i,j,hi,s⟩⟩ := h
  obtain ⟨z', ⟨p',q',hp',r'⟩, ⟨i',j',hi',s'⟩⟩ := h'
  exact ⟨z.tens z',
      ⟨p ⊗ₕ p', q ⊗ₕ q', Hom.tens_surjective hp hp', r.tens r'⟩,
      ⟨i ⊗ₕ i', j ⊗ₕ j', Hom.tens_injective hi hi', s.tens s'⟩⟩

end

variable [F.Exact]

theorem AllCuts.epi (h : a.AllCuts) (e : a.Epi b) : b.AllCuts := by
  obtain ⟨p,q,hp,r⟩ := e
  intro U
  rw [← Hom.map_comap_of_surjective hp U, (r.map (a.l.rel_cut _)).eq]
  exact K.ok_map (K.wire_map q) (h _)

theorem AllCuts.of_mono (h : b.AllCuts) (e : a.Mono b) : a.AllCuts := by
  obtain ⟨i,j,hi,s⟩ := e
  intro U
  rw [← Hom.comap_map_of_injective hi U, (s.comap (b.l.rel_cut _)).eq]
  exact K.ok_comap (K.wire_map j) (h _)

theorem AllCuts.spans (h : a.AllCuts) (s : a.Spans b) : b.AllCuts := by
  obtain ⟨z,p,i⟩ := s
  exact (h.epi p).of_mono i

/-- Create a rooted anchor on an arbitrary object isomorphic to a subobject. -/
theorem AllCuts.exists_mono (h : a.AllCuts) {X : G.Obj} (V : a.X.Cut)
    (e : V.sub ≅ₒ X) :
    ∃ t, (rooted F K X t).Mono a := by
  let v := K.liftCut a.x _ (h V)
  have r : a.l.relCut V (K.cut v) := rfl
  let p : K.forget.obj v.sub ≅ₒ F.obj X :=
    (a.l.sub r).iso.symm.trans (F.mapIso e)
  let t := K.mt (K.mark v.sub) p
  let q : v.sub ≅ₒ K.obj t := K.liftIso _ _ p (K.wtrans _ p)
  have rel : (a.l.sub r).relIso (F.root X) e p := by
    apply (AddFun.Link.relHom_iff ..).mpr
    change F.map e.hom = (_ ∘ₒ _) ∘ₒ _
    rw [Hom.assoc, Iso.symm_hom_comp]
    rfl
  exact ⟨t, V.incl ∘ₒ e.symm.hom, v.incl ∘ₒ q.symm.hom,
    V.incl_injective.comp e.symm.injective, (a.l.rel_incl r).comp rel.symm.hom⟩

theorem AllCuts.exists_rooted (h : a.AllCuts) {X : G.Obj} (U V : a.X.Cut)
    (e : U.interval V ≅ₒ X) :
    ∃ t, a.Spans (rooted F K X t) := by
  let u := K.liftCut a.x _ (h U)
  have r : a.l.relCut U (K.cut u) := rfl
  let z : Anchor F K := ⟨U.quot, u.quot, a.l.quot r⟩
  have p : a.Epi z :=
    ⟨U.proj, u.proj, U.proj_surjective, a.l.rel_proj r⟩
  obtain ⟨t,ht⟩ := (h.epi p).exists_mono (U.proj.map V) e
  exact ⟨t,z,p,ht⟩

end Anchor
end

variable {A B : AC} (F : Map A B)

/-! ## Basic anchors from the coherent stage -/

def Basic (a : Anchor F.G B.trimKit) : Prop :=
  ∃ (X : A.C.Obj) (x : B.trim.C.Obj) (l : A.η.Link X a.X)
    (r : B.trim.η.Link x a.x) (t : F.C.Link X x),
    F.sq.Compat l (B.untrimLink r) t a.l

def Usable (b : Anchor F.G B.trimKit) : Prop :=
  ∃ a, Basic F a ∧ a.Spans b

def coher (X : A.C.Obj) : Anchor F.G B.trimKit :=
  ⟨A.η.obj X, B.trim.η.obj (F.C.obj X), ⟨(F.sq.app X).symm⟩⟩

theorem basic_coher (X : A.C.Obj) : Basic F (coher F X) := by
  refine ⟨X, F.C.obj X, A.η.root _, B.trim.η.root _, F.C.root _, F.sq.compat_iff.mpr ?_⟩
  change _ ∘ₒ B.η.map (F.C.obj X).id =
    (F.sq.app X).symm.hom ∘ₒ F.G.map (A.η.obj X).id ∘ₒ _
  rw [B.η.map_id, F.G.map_id, Hom.id_comp, Iso.symm_hom_comp]
  rfl

variable {F} {a b : Anchor F.G B.trimKit}

theorem Basic.usable (h : Basic F a) : Usable F a := ⟨a, h, a.spans_self⟩

theorem Basic.prod (h : Basic F a) (k : Basic F b) : Basic F (a.prod b) := by
  obtain ⟨X,x,l,r,t,h⟩ := h
  obtain ⟨Y,y,m,s,u,k⟩ := k
  exact ⟨_, _, l.prod m, r.prod s, t.prod u, h.prod k⟩

theorem Usable.prod (h : Usable F a) (k : Usable F b) : Usable F (a.prod b) := by
  obtain ⟨_,h,i⟩ := h
  obtain ⟨_,k,j⟩ := k
  exact ⟨_, h.prod k, i.prod j⟩

section
variable [A.Tensor] [B.Tensor] [F.Monoidal]

theorem Basic.tens (h : Basic F a) (k : Basic F b) : Basic F (a.tens b) := by
  obtain ⟨X,x,l,r,t,h⟩ := h
  obtain ⟨Y,y,m,s,u,k⟩ := k
  exact ⟨_, _, l.tens m, r.tens s, t.tens u, h.tens k F.monoidal_sq⟩

theorem Usable.tens (h : Usable F a) (k : Usable F b) : Usable F (a.tens b) := by
  obtain ⟨_,h,i⟩ := h
  obtain ⟨_,k,j⟩ := k
  exact ⟨_, h.tens k, i.tens j⟩

variable (F) in
theorem basic_unit : Basic F (.unit F.G B.trimKit) :=
  ⟨_, _, A.η.unitLink, B.trim.η.unitLink, F.C.unitLink, F.sq.compat_unit F.monoidal_sq⟩

end

variable [F.G.Scaling] [A.Dense]

theorem Basic.allCuts (h : Basic F a) : a.AllCuts := by
  obtain ⟨_,_,l,r,_,h⟩ := h
  intro U
  rw [B.ok_untrimLink r]
  exact (FiberVisible.of_dense l U).map_cut h

theorem Usable.allCuts (h : Usable F a) : a.AllCuts := by
  obtain ⟨_,h,s⟩ := h
  exact h.allCuts.spans s

theorem Usable.wire (h : Usable F a) (k : Usable F b)
    {f : a.X ⟶ₒ b.X} {g} (r : a.l.relHom b.l f g) :
    g ∈ B.trimKit.wire (B.trimKit.mark a.x) (B.trimKit.mark b.x) :=
  Anchor.wire (h.prod k).allCuts r

variable [A.Trimmed] (F)

theorem exists_point (X : A.G.Obj) :
    ∃ t, Usable F (.rooted F.G B.trimKit X t) := by
  obtain ⟨D,U,V,h,⟨e⟩⟩ := Trimmed.subquot X
  let r := B.trim.η.root (F.C.obj D.obj)
  let t := F.C.root D.obj
  let a : Anchor F.G B.trimKit :=
    ⟨D.fiber, _, F.sq.bottom D.link (B.untrimLink r) t⟩
  have h : Basic F a := ⟨_, _, D.link, r, t, F.sq.compat_bottom ..⟩
  obtain ⟨p,hp⟩ := h.allCuts.exists_rooted U V e
  exact ⟨p, a, h, hp⟩

end TrimNarrow

namespace Map
open TrimNarrow

variable {A B : AC} (F : Map A B) [F.G.Scaling] [A.Dense] [A.Trimmed]

public def narrowCover : B.trimKit.Cover F.G where
  point X := (exists_point F X).choose
  wire {X Y} f :=
    (exists_point F X).choose_spec.wire (exists_point F Y).choose_spec
      (f := f) (F.G.root_map f)

private def base (X : A.G.Obj) : Anchor F.G B.trimKit :=
  .rooted _ _ X (F.narrowCover.point X)

private theorem usable_base (X : A.G.Obj) : Usable F (base F X) :=
  (exists_point F X).choose_spec

public theorem narrow_wire_sq (X : A.C.Obj) :
    (F.sq.app X).hom ∈ B.trimKit.wire (B.trimKit.mark (B.trim.η.obj (F.C.obj X)))
      (F.narrowCover.point (A.η.obj X)) := by
  refine (basic_coher F X).usable.wire (usable_base F _) (f := (A.η.obj X).id) ?_
  apply (AddFun.Link.relHom_iff ..).mpr
  exact (F.G.map_id _).trans (F.sq.app X).hom_symm_comp.symm

/-- Corestriction to the trimmed target. -/
@[implicit_reducible, expose] public def narrow : Map A B.trim where
  C := F.C
  G := F.narrowCover.lift
  sq := {
    app X := B.trimKit.liftIso _ _ (F.sq.app X) (narrow_wire_sq F X)
    naturality f := by
      apply B.trimKit.forget.injective_map
      exact F.sq.naturality f
  }
  free := F.free

public theorem trimMap_comp_narrow : B.trimMap.comp F.narrow = F := rfl


namespace Link
variable {F} {C : A.Bundle}

public theorem narrow_wire (D : B.trim.Bundle) (l : F.Link C D.untrim) :
    l.fiber.iso.hom ∈ B.trimKit.wire (F.narrowCover.point C.fiber) (B.trimKit.mark D.fiber) := by
  have h : Basic F ⟨C.fiber, D.fiber, l.fiber⟩ :=
    ⟨_, _, C.link, D.link, l.obj, l.comm⟩
  refine (usable_base F C.fiber).wire h.usable (f := C.fiber.id) ?_
  apply (AddFun.Link.relHom_iff ..).mpr
  exact congrArg (l.fiber.iso.hom ∘ₒ ·) (F.G.map_id _)

/-- Corestrict a link. -/
@[implicit_reducible, expose] public def narrow (D : B.trim.Bundle) (l : F.Link C D.untrim) :
    F.narrow.Link C D where
  obj := l.obj
  fiber := ⟨B.trimKit.liftIso _ _ l.fiber.iso (narrow_wire D l)⟩
  comm := by
    apply F.narrow.sq.compat_iff.mpr
    apply B.trimKit.forget.injective_map
    exact l.comm.comm

public theorem root_comp_narrow (D : B.trim.Bundle) (l : F.Link C D.untrim) :
    (B.trimMap.root D).comp (l.narrow D) = l := rfl

end Link

public instance [F.PresDegree] : F.narrow.PresDegree :=
  ⟨F.degree_obj⟩

public instance [F.G.Vol] : F.narrow.G.Vol :=
  ⟨F.G.vol_obj⟩

variable [A.Tensor] [B.Tensor] [F.Monoidal]

public theorem narrowCover_isMonoidal : F.narrowCover.IsMonoidal where
  unit := by
    refine (usable_base F _).wire (basic_unit F).usable (f := A.G.unit.id) ?_
    apply (AddFun.Link.relHom_iff ..).mpr
    exact congrArg (F.G.unitIso.hom ∘ₒ ·) (F.G.map_id _)
  tens X Y := by
    refine (usable_base F _).wire ((usable_base F X).tens (usable_base F Y))
      (f := (X ⊗ₒ Y).id) ?_
    apply (AddFun.Link.relHom_iff ..).mpr
    suffices ((F.G.obj X).id ⊗ₕ (F.G.obj Y).id ∘ₒ (F.G.tensIso X Y).hom)
      ∘ₒ F.G.map (X ⊗ₒ Y).id = (F.G.tensIso X Y).hom from this
    rw [F.G.map_id, Obj.id_tens_id]
    rfl

public instance : F.narrow.Monoidal :=
  letI : F.narrow.G.Monoidal := F.narrowCover.monoidal F.narrowCover_isMonoidal
  letI : F.narrow.C.Monoidal := show F.C.Monoidal from inferInstance
  { monoidalSq := {
      unit := ⟨by
        apply B.trimKit.forget.injective_map
        exact F.monoidal_sq.unit.w⟩
      tens X Y := ⟨by
        apply B.trimKit.forget.injective_map
        exact (F.monoidal_sq.tens X Y).w⟩
    } }

end Map

end OAI.NumberTheory.BSD.AC
