module
public import OAI.NumberTheory.BSD.Cat.Cyl.Gen
public import OAI.NumberTheory.BSD.Cat.Gen.API
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Cyl.Cone
import OAI.NumberTheory.BSD.Cat.SeedBounded
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Gen.Nat

/-!
# Lifting bi-transports

Key argument for cylinder reconstruction. Suppose we have two models,
on additive generators x and y respectively. We take:

* a bi-additive product (x,y) ↦ z to some third strict stage,
* transport operations extending cuts on x and cuts on y to cuts on z.

Impose naturality and a rectangle law: length of a rectangle = product of
lengths of its sides. This is called a *bi-transport*.

Main result (`BiTransport.extend`): we can enlarge such data from
the list x of additive generators to the entire corresponding stage
(for now leaving the y generators alone).

This result can be iterated, since a stage can be viewed also as its
own additive generator seed.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.AddSeed
open HeckeWeil.AR Stage

universe u v

@[expose] public section

/-- Bi-additive model. -/
structure BiModel (S T : AddSeed) (E : Stage) where
  right (y : T.Obj) : S.Model E
  lmap (x : S.Obj) {y y' : T.Obj} :
    (y ⟶ₚ y') → ((right y).obj x ⟶ₒ (right y').obj x)
  lmap_id (x y) : lmap x (T.id y) = ((right y).obj x).id
  lmap_comp (x) {y y' y'' : T.Obj} (g' : y' ⟶ₚ y'') (g : y ⟶ₚ y') :
    lmap x (g' ∘ₚ g) = lmap x g' ∘ₒ lmap x g
  lmap_add (x) {y y' : T.Obj} (g g' : y ⟶ₚ y') : lmap x (g + g') = lmap x g + lmap x g'
  naturality {x x' : S.Obj} {y y' : T.Obj} (f : x ⟶ₚ x') (g : y ⟶ₚ y') :
    lmap x' g ∘ₒ (right y).map f = (right y').map f ∘ₒ lmap x g

variable {S : AddSeed.{u,v}} {T : AddSeed} {C D E : Stage}

namespace BiModel
variable (b : BiModel S T E)

abbrev obj (x : S.Obj) (y : T.Obj) : E.Obj := (b.right y).obj x

@[implicit_reducible] def left (x : S.Obj) : T.Model E where
  obj := b.obj x
  map := b.lmap x
  map_id := b.lmap_id x
  map_comp := b.lmap_comp x
  map_add := b.lmap_add x

@[implicit_reducible] def flip : BiModel T S E where
  right := b.left
  lmap y := (b.right y).map
  lmap_id y := (b.right y).map_id
  lmap_comp y := (b.right y).map_comp
  lmap_add y := (b.right y).map_add
  naturality g f := (b.naturality f g).symm

end BiModel

namespace Model

/-- Bi-additive model with transports of cuts from both input models
satisfying naturality and the rectangle law. -/
structure BiTransport (M : S.Model C) (N : T.Model D) (E : Stage)
    extends BiModel S T E where
  cutR (y : T.Obj) {x} : (M.obj x).Cut → (toBiModel.obj x y).Cut
  cutL (x : S.Obj) {y} : (N.obj y).Cut → (toBiModel.obj x y).Cut
  transportR (y) : M.IsTransport (right y) (cutR y)
  transportL (x) : N.IsTransport (toBiModel.left x) (cutL x)
  naturalR {y y' : T.Obj} (g : y ⟶ₚ y') {x} (U : (M.obj x).Cut) :
    (lmap x g).map (cutR y U) ≤ cutR y' U
  naturalL {x x' : S.Obj} (f : x ⟶ₚ x') {y} (V : (N.obj y).Cut) :
    ((right y).map f).map (cutL x V) ≤ cutL x' V
  rectangle {x y} (U : (M.obj x).Cut) (V : (N.obj y).Cut) :
    len (cutR y U ⊓ cutL x V) = len U * len V

namespace BiTransport
variable {M : S.Model C} {N : T.Model D} (b : M.BiTransport N E)

@[implicit_reducible] def flip : N.BiTransport M E where
  toBiModel := b.toBiModel.flip
  cutR := b.cutL
  cutL := b.cutR
  transportR := b.transportL
  transportL := b.transportR
  naturalR := b.naturalL
  naturalL := b.naturalR
  rectangle V U := by rw [inf_comm, b.rectangle, mul_comm]

theorem vol (x : S.Obj) (y : T.Obj) :
    (b.obj x y).vol = (M.obj x).vol * (N.obj y).vol := by
  have h := b.rectangle (x := x) (y := y) ⊤ ⊤
  rw [(b.transportR y).top, (b.transportL x).top, inf_top_eq] at h
  exact h

/-- A comparison with a second bi-transport, whose list of additive
generators on the left is enlarged to the whole stage. -/
structure Comparison (d : (Model.id C).BiTransport N E) where
  iso (x y) : d.obj (M.obj x) y ≅ₒ b.obj x y
  naturalR (y) {x x' : S.Obj} (f : x ⟶ₚ x') :
    Sq (iso x y).hom (iso x' y).hom ((d.right y).map (M.map f)) ((b.right y).map f)
  naturalL (x) {y y' : T.Obj} (g : y ⟶ₚ y') :
    Sq (iso x y).hom (iso x y').hom (d.lmap (M.obj x) g) (b.lmap x g)
  cutR (y) {x} (U : (M.obj x).Cut) :
    (iso x y).hom.map (d.cutR y U) = b.cutR y U
  cutL (x) {y} (V : (N.obj y).Cut) :
    (iso x y).hom.map (d.cutL (M.obj x) V) = b.cutL x V

end Model.BiTransport
end

variable {S : AddSeed.{u,v}} {T : AddSeed} {C D E : Stage}

namespace Model.BiTransport
variable {M : S.Model C} {N : T.Model D} (b : M.BiTransport N E)

/-! ## Extend the bi-additive model

For each y extend the functor on the x generators, using the first
transport operation. Then use the extension theorem for natural
transformations to get the action on arrows on the y generators.
-/

structure Lift where
  gen : M.Generates
  F (y : T.Obj) : Stage.AddFun C E
  exact (y) : (F y).Exact
  iso (x y) : (F y).obj (M.obj x) ≅ₒ b.obj x y
  natural (y) {x x' : S.Obj} (f : x ⟶ₚ x') :
    Sq (iso x y).hom (iso x' y).hom ((F y).map (M.map f)) ((b.right y).map f)
  cut (y) {x} (U : (M.obj x).Cut) :
    (iso x y).hom.map ((F y).cut U) = b.cutR y U

theorem lift (gen : M.Generates) : Nonempty (Lift b) := by
  choose H he hc using fun y => (b.transportR y).extend gen
  exact ⟨{
    gen := gen
    F := fun y => (H y).F
    exact := he
    iso := fun x y => ((H y).link x).iso
    natural := fun y _ _ f => ((H y).rel f).sq
    cut := fun y x U => hc y x U
  }⟩

namespace Lift
variable {b} (L : Lift b) {y y' : T.Obj}
attribute [local instance] exact

section Arrow
variable [GenAPI.{u,v}]

theorem exists_arrow (g : y ⟶ₚ y') :
    ∃ a : (L.F y).NatTrans (L.F y'), ∀ x,
      Sq (L.iso x y).hom (L.iso x y').hom (a.app (M.obj x)) (b.lmap x g) := by
  let e (z : T.Obj) : (M.post (L.F z)).NatIso (b.right z) :=
    ⟨fun x => L.iso x z, fun f => (L.natural z f).w⟩
  let u : (b.right y).NatTrans (b.right y') :=
    ⟨fun x => b.lmap x g, fun f => b.naturality f g⟩
  let t := (e y').symm.hom.comp (u.comp (e y).hom)
  have sq (x) : Sq (L.iso x y).hom (L.iso x y').hom (t.app x) (b.lmap x g) :=
    Sq.of_apply fun _ => (L.iso x y').apply_symm_apply _
  have hc (x) (U : (M.obj x).Cut) : (t.app x).map ((L.F y).cut U) ≤ (L.F y').cut U := by
    apply (L.iso x y').hom_map_le_map.mp
    rw [(sq x).w_map, L.cut, L.cut]
    exact b.naturalR g U
  obtain ⟨a,ha⟩ := M.extend_natTrans (L.F y) (L.F y') (.inr ⟨L.gen,inferInstance⟩) t (.inr hc)
  exact ⟨a,fun x => by rw [ha]; exact sq x⟩

def arrow (g : y ⟶ₚ y') : (L.F y).NatTrans (L.F y') :=
  (L.exists_arrow g).choose

theorem sq (g : y ⟶ₚ y') (x) :
    Sq (L.iso x y).hom (L.iso x y').hom ((L.arrow g).app (M.obj x)) (b.lmap x g) :=
  (L.exists_arrow g).choose_spec x

theorem unique (g : y ⟶ₚ y') (a : (L.F y).NatTrans (L.F y')) (X)
    (h : ∀ x, Sq (L.iso x y).hom (L.iso x y').hom (a.app (M.obj x)) (b.lmap x g)) :
    (L.arrow g).app X = a.app X := by
  suffices L.arrow g = a by rw [this]
  refine M.natTrans_ext (.inr ⟨L.gen,inferInstance⟩) _ _ fun x => ?_
  exact Obj.Hom.ext fun z => (L.iso x y').injective
    (((L.sq g x).w_apply z).trans ((h x).w_apply z).symm)

@[implicit_reducible] def model : BiModel C.toAddSeed T E where
  right y := (L.F y).toModel
  lmap X _ _ g := (L.arrow g).app X
  lmap_id X y := L.unique _ (.id _) X fun x => by
    rw [b.lmap_id]
    exact Sq.hid _
  lmap_comp X _ _ _ g' g := L.unique _ ((L.arrow g').comp (L.arrow g)) X fun x => by
    rw [b.lmap_comp]
    exact (L.sq g x).horiz (L.sq g' x)
  lmap_add X _ _ g g' :=
    L.unique _ ⟨fun Y => (L.arrow g).app Y + (L.arrow g').app Y, fun f =>
      (((L.arrow g).sq f).flip.hadd ((L.arrow g').sq f).flip).flip.w⟩ X fun x => by
        rw [b.lmap_add]
        exact (L.sq g x).hadd (L.sq g' x)
  naturality f g := (L.arrow g).naturality f

end Arrow

/-! ## Extending the other transport

We now extend left transport. By cone extension, for each cut V of
a generator y we get a family K of cuts, extending cutL x V,
which is natural in the first variable and still satisfies
the rectangle law.
-/

variable [E.Strict]

theorem cone_exists (V : (N.obj y).Cut) :
    ∃ k : (L.F y).Cone (len V), ∀ x,
      (L.iso x y).hom.map (k.cut (M.obj x)) = b.cutL x V := by
  let q (x) := (L.iso x y).symm.hom.map (b.cutL x V)
  have h (x) : (L.iso x y).hom.map (q x) = b.cutL x V :=
    (L.iso x y).hom_map_eq_iff.mpr rfl
  have unif (x) : (L.F y).UniformCut (len V) (q x) := by
    intro U
    rw [← (L.iso x y).hom_len_map, Obj.Iso.hom_map_inf, L.cut, h, b.rectangle]
  have nat {x x' : S.Obj} (f : x ⟶ₚ x') :
      ((L.F y).map (M.map f)).map (q x) ≤ q x' := by
    apply (L.iso x' y).hom_map_le_map.mp
    rw [(L.natural y f).w_map, h, h]
    exact b.naturalL f V
  obtain ⟨k,hk⟩ := Stage.AddFun.Cone.extend L.gen q nat unif
  exact ⟨k,fun x => by rw [hk,h]⟩

def cone (V : (N.obj y).Cut) := (L.cone_exists V).choose

def K (X : C.Obj) {y} (V : (N.obj y).Cut) : ((L.F y).obj X).Cut :=
  (L.cone V).cut X

theorem K_gen (x : S.Obj) (V : (N.obj y).Cut) :
    (L.iso x y).hom.map (L.K (M.obj x) V) = b.cutL x V :=
  (L.cone_exists V).choose_spec x

theorem len_K (X : C.Obj) {y} (V : (N.obj y).Cut) :
    len (L.K X V) = X.vol * len V :=
  ((L.cone V).uniform X).length

end Lift

/-! Transport laws descend along mono or epi natural transformations,
provided we already know length scaling. -/
end Model.BiTransport

namespace Model.IsTransport
open Obj

variable [E.Strict] {N : T.Model D} {P Q : T.Model E} {c : ℝ}
  {p : ∀ {y}, (N.obj y).Cut → (P.obj y).Cut}
  {q : ∀ {y}, (N.obj y).Cut → (Q.obj y).Cut}

public theorem of_comap (hp : N.IsTransport P p)
    (scale : ∀ {y} (V : (N.obj y).Cut), len (q V) = c * len V)
    (i : ∀ y, Q.obj y ⟶ₒ P.obj y)
    (sq : ∀ {y y' : T.Obj} (g : y ⟶ₚ y'), Sq (i y) (i y') (Q.map g) (P.map g))
    (comp : ∀ {y} (V : (N.obj y).Cut), (i y).comap (p V) = q V) :
    N.IsTransport Q q :=
  of_inf scale
    (fun y => by rw [← comp, hp.top, Hom.comap_top])
    (fun V W => by rw [← comp, hp.inf, Hom.comap_inf, comp, comp])
    (fun g V => by rw [← comp, hp.pre, ← (sq g).w_comap, comp])

public theorem of_map (hp : N.IsTransport P p)
    (scale : ∀ {y} (V : (N.obj y).Cut), len (q V) = c * len V)
    (f : ∀ y, P.obj y ⟶ₒ Q.obj y) (epi : ∀ y, Function.Surjective (f y))
    (sq : ∀ {y y' : T.Obj} (g : y ⟶ₚ y'), Sq (f y) (f y') (P.map g) (Q.map g))
    (comp : ∀ {y} (V : (N.obj y).Cut), (f y).map (p V) = q V) :
    N.IsTransport Q q :=
  of_sup scale
    (fun y => by rw [← comp, hp.top, Hom.map_top, Hom.range_eq_top.mpr (epi y)])
    (fun V W => by rw [← comp, hp.sup, Hom.map_sup, comp, comp])
    (fun g V => by rw [← comp, hp.image, (sq g).w_map, comp])

end Model.IsTransport

namespace Model.BiTransport
variable {M : S.Model C} {N : T.Model D} [E.Strict] [GenAPI.{u,v}]

namespace Lift
variable {b : M.BiTransport N E} (L : Lift b)
attribute [local instance] exact

/-- K gives transport laws: descend along mono, then epi. -/
theorem transport (X : C.Obj) :
    N.IsTransport (L.model.left X) (L.K X) := by
  obtain ⟨x,A,i,f,hi,hf⟩ := L.gen.span X
  have h : N.IsTransport (L.model.left A) (L.K A) := by
    refine (b.transportL x).of_comap (L.len_K A)
      (fun y => (L.iso x y).hom ∘ₒ (L.F y).map i)
      (fun g => ((L.arrow g).sq i).flip.vert (L.sq g x)) ?_
    intro y V
    rw [Obj.Hom.comp_comap, ← L.K_gen x V,
      Obj.Hom.comap_map_of_injective (L.iso x y).injective]
    exact (L.cone V).comap hi
  exact h.of_map (L.len_K X) (fun y => (L.F y).map f)
    (fun y => (L.F y).map_surjective hf)
    (fun g => ((L.arrow g).sq f).flip)
    (fun V => (L.cone V).map hf)

@[implicit_reducible] def result : (Model.id C).BiTransport N E where
  toBiModel := L.model
  cutR y := (L.F y).cut
  cutL X := L.K X
  transportR y := {
    bot := fun _ => (L.F y).cut_bot
    top := fun _ => (L.F y).cut_top
    inf := (L.F y).cut_inf
    sup := (L.F y).cut_sup
    image := (L.F y).cut_map
    pre := (L.F y).cut_comap
  }
  transportL := L.transport
  naturalR g _ U := ((L.arrow g).sq U.incl).flip.map_range_le
  naturalL f _ V := (L.cone V).natural f
  rectangle U V := (L.cone V).uniform _ U

def comparison : b.Comparison L.result where
  iso := L.iso
  naturalR := L.natural
  naturalL x _ _ g := L.sq g x
  cutR := L.cut
  cutL x _ V := L.K_gen x V

end Lift

/-- Given a bi-transport, extend on the first list of generators to
a bi-transport with a comparison (natural isomorphism preserving
both unary transports). -/
public theorem extend (b : M.BiTransport N E) (hg : M.Generates) :
    ∃ d : (Model.id C).BiTransport N E, Nonempty (b.Comparison d) := by
  obtain ⟨L⟩ := b.lift hg
  exact ⟨L.result,⟨L.comparison⟩⟩

end ShaFiniteness.AddSeed.Model.BiTransport
