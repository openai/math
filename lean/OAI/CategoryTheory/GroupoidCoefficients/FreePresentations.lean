import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

/-!
A free groupoid presentation specifies edges whose images determine functors to any groupoid. Free
isotropy groups give rise to such presentations.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical

open _root_.CategoryTheory
open _root_.CategoryTheory.Category

variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y]

@[ext]
structure FunctorData (φ : X → Y) where
  map {x y : X} : (x ⟶ y) → (φ x ⟶ φ y)
  map_id (x : X) : map (𝟙 x) = 𝟙 (φ x)
  map_comp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : map (f ≫ g) = map f ≫ map g

def FunctorData.functor {φ : X → Y} (p : FunctorData φ) : X ⥤ Y where
  obj := φ
  map := p.map
  map_id := p.map_id
  map_comp := p.map_comp

def FunctorData.ofFunctor (F : X ⥤ Y) : FunctorData F.obj :=
  ⟨F.map, F.map_id, F.map_comp⟩

theorem FunctorData.map_inv {φ : X → Y} (p : FunctorData φ) {x y : X} (f : x ⟶ y) :
    p.map (inv f) = inv (p.map f) := p.functor.map_inv _

structure Generators (X : Type) [Groupoid.{0} X] where
  E : Type
  src : E → X
  tgt : E → X
  edge (e : E) : src e ⟶ tgt e

def Generators.Free (A : Generators X) : Prop :=
  ∀ (Y : Type) [Groupoid.{0} Y] (φ : X → Y)
    (edge : ∀ e : A.E, φ (A.src e) ⟶ φ (A.tgt e)),
      ∃! p : FunctorData φ, ∀ e, p.map (A.edge e) = edge e

structure PresentedGroupoid where
  V : Type
  [groupoid : Groupoid.{0} V]
  generators : Generators V
  free : generators.Free

attribute [instance] PresentedGroupoid.groupoid

namespace PresentedGroupoid

abbrev E (X : PresentedGroupoid) := X.generators.E

abbrev src (X : PresentedGroupoid) := X.generators.src

abbrev tgt (X : PresentedGroupoid) := X.generators.tgt

abbrev edge (X : PresentedGroupoid) := X.generators.edge

def functorData (X : PresentedGroupoid) (φ : X.V → Y)
    (edge : ∀ e : X.E, φ (X.src e) ⟶ φ (X.tgt e)) : FunctorData φ :=
  (X.free Y φ edge).exists.choose

theorem functorData_map (X : PresentedGroupoid) (φ : X.V → Y)
    (edge : ∀ e : X.E, φ (X.src e) ⟶ φ (X.tgt e)) (e : X.E) :
    (X.functorData φ edge).map (X.edge e) = edge e :=
  (X.free Y φ edge).exists.choose_spec e

theorem functorData_ext (X : PresentedGroupoid) {φ : X.V → Y} {p q : FunctorData φ}
    (h : ∀ e, p.map (X.edge e) = q.map (X.edge e)) : p = q :=
  (X.free Y φ fun e => q.map (X.edge e)).unique h fun _ => rfl

private structure VertexCopy (V : Type) where val : V

theorem induction (X : PresentedGroupoid) {P : ∀ {x y : X.V}, (x ⟶ y) → Prop}
    (id : ∀ x, P (𝟙 x)) (comp : ∀ {x y z : X.V} (f : x ⟶ y) (g : y ⟶ z),
      P f → P g → P (f ≫ g)) (inv : ∀ {x y : X.V} (f : x ⟶ y), P f → P (inv f))
    (edge : ∀ e, P (X.edge e)) {x y : X.V} (f : x ⟶ y) : P f := by
  let : Groupoid.{0} (VertexCopy X.V) := {
    Hom := fun x y => { f : x.val ⟶ y.val | P f }
    id := fun x => ⟨𝟙 _, id _⟩
    comp := fun f g => ⟨_, comp _ _ f.2 g.2⟩
    inv := fun f => ⟨_, inv _ f.2⟩
    id_comp := fun f => Subtype.ext (id_comp f.1)
    comp_id := fun f => Subtype.ext (comp_id f.1)
    assoc := fun f g h => Subtype.ext (assoc f.1 g.1 h.1)
    inv_comp := fun f => Subtype.ext (IsIso.inv_hom_id f.1)
    comp_inv := fun f => Subtype.ext (IsIso.hom_inv_id f.1)
  }
  let lift (e : X.E) : VertexCopy.mk (X.src e) ⟶ VertexCopy.mk (X.tgt e) := ⟨_, edge e⟩
  let p := X.functorData VertexCopy.mk lift
  let q : FunctorData (fun x : X.V => x) :=
    ⟨fun g => (p.map g).1, fun x => congrArg _ (p.map_id x), fun _ _ => congrArg _ (p.map_comp _ _)⟩
  have h : q = .ofFunctor (𝟭 X.V) := X.functorData_ext fun e => congrArg Subtype.val
    (X.functorData_map VertexCopy.mk lift e)
  have s : P (q.map f) := (p.map f).2
  rw [h] at s; exact s

theorem natural (X : PresentedGroupoid) {F G : X.V ⥤ Y} (a : ∀ x, F.obj x ⟶ G.obj x)
    (edge : ∀ e, F.map (X.edge e) ≫ a _ = a _ ≫ G.map (X.edge e))
    {x y : X.V} (f : x ⟶ y) : F.map f ≫ a y = a x ≫ G.map f := by
  induction f using X.induction with
  | id => simp
  | edge => exact edge _
  | comp f g hf hg => rw [F.map_comp, G.map_comp, assoc, hg, ← assoc, hf, assoc]
  | inv f hf =>
    rw [F.map_inv, G.map_inv]
    apply (cancel_epi (F.map f)).mp
    rw [IsIso.hom_inv_id_assoc, ← assoc, hf, assoc, IsIso.hom_inv_id, comp_id]

theorem functor_ext (X : PresentedGroupoid) {F G : X.V ⥤ Y} (obj : ∀ x, F.obj x = G.obj x)
    (edge : ∀ e, F.map (X.edge e) ≫ eqToHom (obj _) = eqToHom (obj _) ≫ G.map (X.edge e)) :
    F = G := by
  refine Functor.ext obj ?_
  intro x y f
  rw [← assoc, ← X.natural (fun x => eqToHom (obj x)) edge f, assoc, eqToHom_trans, eqToHom_refl,
      comp_id]

end PresentedGroupoid

/- Constructor on specified vertex set. We exhibit this concretely so vertices, source, target
in the applications do not depend even formally on choices of generating edges. -/

section
variable {V E : Type} (src tgt : E → V)

private def Quiv (_ : E → V) (_ : E → V) := V

private inductive QuivHom : Quiv src tgt → Quiv src tgt → Type
| edge (e : E) : QuivHom (src e) (tgt e)

private instance : Quiver.{0} (Quiv src tgt) where Hom := QuivHom src tgt

private abbrev FreeGroupoid := Quiver.FreeGroupoid (Quiv src tgt)

private abbrev quiverInclusion := Quiver.FreeGroupoid.of (Quiv src tgt)

def PresentedVertices (_ : E → V) (_ : E → V) := V

instance : Groupoid.{0} (PresentedVertices src tgt) where
  Hom x y := (quiverInclusion src tgt).obj x ⟶ (quiverInclusion src tgt).obj y
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  inv := Groupoid.inv
  inv_comp := Groupoid.inv_comp
  comp_inv := Groupoid.comp_inv

private def standardGenerators : Generators (PresentedVertices src tgt) where
  E := E
  src := src
  tgt := tgt
  edge e := (quiverInclusion src tgt).map (QuivHom.edge e)

/-- Freely generated groupoid on specified edges. -/
def freePresentation : PresentedGroupoid where
  V := PresentedVertices src tgt
  generators := standardGenerators src tgt
  free := by
    intro Y _ φ edge
    let p : Quiv src tgt ⥤q Y :=
      { obj := φ
        map := fun {x y} f => by
          change QuivHom src tgt x y at f
          cases f with | edge e => exact edge e }
    let F := Quiver.FreeGroupoid.lift p
    let Q := quiverInclusion src tgt
    let q : FunctorData φ := {
      map := fun {x y} f => F.map (show Q.obj x ⟶ Q.obj y from f)
      map_id := fun x => F.map_id (Q.obj x)
      map_comp := fun f g => F.map_comp f g
    }
    refine ⟨q, fun e => ?_, fun a h => ?_⟩
    · exact Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec p) (QuivHom.edge e)
    · let A : FreeGroupoid src tgt ⥤ Y := {
        obj := fun x => φ x.as
        map := fun {x y} f => a.map (x := x.as) (y := y.as) f
        map_id := fun x => a.map_id x.as
        map_comp := fun f g => a.map_comp f g
      }
      have hf : A = F := Quiver.FreeGroupoid.lift_unique p A (by
        refine Prefunctor.ext (fun _ => rfl) ?_
        intro x y f
        change QuivHom src tgt x y at f
        cases f with
        | edge e => exact h e)
      apply FunctorData.ext
      funext x y f
      have s : a.map f = 𝟙 _ ≫ q.map f ≫ 𝟙 _ :=
        Functor.congr_hom hf (show Q.obj x ⟶ Q.obj y from f)
      simpa using s

end

def bouquet (E : Type) : PresentedGroupoid := freePresentation (fun _ : E => ()) (fun _ => ())

instance (E : Type) : Unique (bouquet E).V :=
  inferInstanceAs (Unique Unit)

/-- Static vertices V, discrete groupoid. -/
def discretePresentation (V : Type) : PresentedGroupoid :=
  freePresentation (Empty.elim : Empty → V) Empty.elim

theorem discretePresentation_discrete {V : Type} {x y : (discretePresentation V).V} (f : x ⟶ y) :
    ∃ h : x = y, f = eqToHom h := by
  induction f using (discretePresentation V).induction with
  | id => exact ⟨rfl, rfl⟩
  | comp f g hf hg =>
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨rfl, by simp⟩
  | inv f hf =>
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, by simp⟩
  | edge e => exact Empty.elim e

end

end OAI.CategoryTheory.GroupoidCoefficients

/-!
## `LocallyFree` groupoids

If each component has free loop group then can choose generating edges. This test is
convenient as it respects equivalence of groupoids.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory Category

variable {X Y Z : Type} [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} Z]

/-- Universal property for a free basis. -/
def Freely {G I : Type} [Group G] (e : I → G) : Prop :=
  ∀ (H : Type) [Group H] (f : I → H), ∃! p : G →* H, ∀ i, p (e i) = f i

def FreeOnSome (G : Type) [Group G] : Prop :=
  ∃ (I : Type) (e : I → G), Freely e

def LocallyFree (X : Type) [Groupoid.{0} X] : Prop :=
  ∀ x : X, FreeOnSome (End x)

theorem Freely.equiv {G H I : Type} [Group G] [Group H] {e : I → G}
    (h : Freely e) (k : G ≃* H) :
    Freely (k ∘ e) := by
  intro A _ f
  obtain ⟨p, hp, u⟩ := h A f
  refine ⟨p.comp k.symm.toMonoidHom, fun i => ?_, ?_⟩
  · exact (congrArg p (k.symm_apply_apply _)).trans (hp i)
  · intro q hq
    rw [← u (q.comp k.toMonoidHom) hq]
    exact MonoidHom.ext fun a => congrArg q (k.apply_symm_apply _).symm

theorem FreeOnSome.equiv {G H : Type} [Group G] [Group H]
    (h : FreeOnSome G) (k : G ≃* H) :
    FreeOnSome H := by
  obtain ⟨I, e, h⟩ := h
  exact ⟨I, _, h.equiv k⟩

def conjugateEnd {x y : X} (p : x ⟶ y) : End x ≃* End y where
  toFun f := inv p ≫ f ≫ p
  invFun f := p ≫ f ≫ inv p
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f g := by simp

theorem FreeOnSome.ofArrow {x y : X} (h : FreeOnSome (End x)) (p : x ⟶ y) :
    FreeOnSome (End y) :=
  h.equiv (conjugateEnd p)

def mapEndEquiv (F : X ⥤ Y) [F.Full] [F.Faithful] (x : X) :
    End x ≃* End (F.obj x) :=
  MulEquiv.ofBijective (F.mapEnd (X := x)) ⟨F.map_injective, F.map_surjective⟩

theorem LocallyFree.ofFullyFaithful (h : LocallyFree Y) (F : X ⥤ Y) [F.Full] [F.Faithful] :
    LocallyFree X :=
  fun x => (h _).equiv (mapEndEquiv F x).symm

theorem LocallyFree.ofConnected {x : X} (h : FreeOnSome (End x))
    (c : ∀ y, Nonempty (x ⟶ y)) :
    LocallyFree X :=
  fun y => (c y).elim h.ofArrow

theorem LocallyFree.equivalence (h : LocallyFree X) (F : X ⥤ Y) [F.IsEquivalence] : LocallyFree Y :=
  h.ofFullyFaithful F.asEquivalence.inverse

theorem freelyEmpty {G : Type} [Group G] [Subsingleton G] :
    Freely (Empty.elim : Empty → G) := by
  intro H _ f
  refine ⟨1, fun i => i.elim, fun p _ => MonoidHom.ext fun x => ?_⟩
  rw [Subsingleton.elim x 1, map_one, map_one]

theorem LocallyFree.thin (h : Quiver.IsThin X) : LocallyFree X := by
  intro x
  have : Subsingleton (End x) := h x x
  exact ⟨_, _, freelyEmpty⟩

def liftLoops {I : Type} {x : X} (e : I → End x) : (bouquet I).V ⥤ X :=
  ((bouquet I).functorData (fun _ => x) e).functor

theorem liftLoops_edge {I : Type} {x : X} (e : I → End x) (i : I) :
    (liftLoops e).map ((bouquet I).edge i) = e i :=
  (bouquet I).functorData_map (fun _ => x) e i

theorem Freely.liftLoops_bijective {I : Type} {x : X} {e : I → End x}
    (h : Freely e) (a b : (bouquet I).V) :
    Bijective (fun f : a ⟶ b => (liftLoops e).map f) := by
  let p : End a →* End x := (liftLoops e).mapEnd a
  obtain ⟨q, hq, _⟩ := h (End a) (bouquet I).edge
  have right : p.comp q = MonoidHom.id _ :=
    (h _ e).unique (fun i => show p (q (e i)) = _ from by rw [hq]; exact liftLoops_edge e i)
      (fun _ => rfl)
  let r := q.comp p
  let P : FunctorData (fun v : (bouquet I).V => v) := {
    map := fun f => r f
    map_id := fun _ => r.map_one
    map_comp := fun f g => r.map_mul g f }
  have E : P = FunctorData.ofFunctor (𝟭 _) := by
    refine (bouquet I).functorData_ext fun i => ?_
    exact (congrArg q (liftLoops_edge e i)).trans (hq i)
  exact ⟨LeftInverse.injective (g := q)
    (fun f => congrArg (fun z => z.map f) E), RightInverse.surjective
    (g := q) (fun f => DFunLike.congr_fun right f)⟩

theorem Freely.liftLoops_equiv {I : Type} {x : X} {e : I → End x} (h : Freely e)
    (c : ∀ y, Nonempty (x ⟶ y)) :
    (liftLoops e).IsEquivalence :=
  ⟨⟨fun hf => (h.liftLoops_bijective _ _).1 hf⟩, ⟨(h.liftLoops_bijective _ _).2⟩,
    ⟨fun y => ⟨(), ⟨asIso (Classical.choice (c y))⟩⟩⟩⟩

/-! ## Adjoining leaves -/

/-- A leaf attached for each extra vertex of Y. -/
structure LeafVertices (F : X ⥤ Y) where
  L : Type
  outer : L → Y
  inner : L → X
  cover : Bijective (Sum.elim F.obj outer)
  leafEdge (l : L) : outer l ⟶ F.obj (inner l)

namespace LeafVertices
variable {F : X ⥤ Y}

def complement (F : X ⥤ Y) [F.EssSurj] (hi : Injective F.obj) : LeafVertices F where
  L := {y // y ∉ Set.range F.obj}
  outer := Subtype.val
  inner l := F.objPreimage l.val
  cover := by
    constructor
    · rintro (a|a) (b|b) e
      · rw [hi e]
      · exact (b.property ⟨a, e⟩).elim
      · exact (a.property ⟨b, e.symm⟩).elim
      · rw [Subtype.ext e]
    · intro y
      by_cases h : y ∈ Set.range F.obj
      · obtain ⟨x, rfl⟩ := h; exact ⟨.inl x, rfl⟩
      · exact ⟨.inr ⟨y, h⟩, rfl⟩
  leafEdge l := (F.objObjPreimageIso l.val).inv

variable (T : LeafVertices F)

def extend (A : Generators X) : Generators Y where
  E := A.E ⊕ T.L
  src := Sum.elim (F.obj ∘ A.src) T.outer
  tgt := Sum.elim (F.obj ∘ A.tgt) (F.obj ∘ T.inner)
  edge
    | .inl e => F.map (A.edge e)
    | .inr l => T.leafEdge l

theorem elim {P : Y → Type}
    (a : ∀ x, P (F.obj x)) (b : ∀ l, P (T.outer l)) :
    ∃ g : ∀ y, P y, (∀ x, g (F.obj x) = a x) ∧ (∀ l, g (T.outer l) = b l) := by
  let e := Equiv.ofBijective _ T.cover
  let r : ∀ i, P (e i)
    | .inl x => a x
    | .inr l => b l
  obtain ⟨g, hg⟩ := (Equiv.piCongrLeft P e).symm.surjective r
  exact ⟨g, fun x => congrFun hg (.inl x), fun l => congrFun hg (.inr l)⟩

theorem lift [F.IsEquivalence] (φ : Y → Z)
    (p : FunctorData (fun x => φ (F.obj x)))
    (s : ∀ l, φ (T.outer l) ⟶ φ (F.obj (T.inner l))) :
    ∃ q : FunctorData φ, (∀ ⦃x y⦄ (f : x ⟶ y), q.map (F.map f) = p.map f) ∧
      ∀ l, q.map (T.leafEdge l) = s l := by
  let G := F.asEquivalence.inverse ⋙ p.functor
  let u := F.asEquivalence.unit
  let a (x) : φ (F.obj x) ⟶ G.obj (F.obj x) := p.map (u.app x)
  obtain ⟨g, ha, hb⟩ := T.elim (P := fun y => φ y ⟶ G.obj y) a
    (fun l => s l ≫ a _ ≫ inv (G.map (T.leafEdge l)))
  refine ⟨⟨fun f => g _ ≫ G.map f ≫ inv (g _), ?_, ?_⟩, ?_, ?_⟩
  · simp
  · intros; simp
  · intro x y f
    suffices n : a x ≫ G.map (F.map f) = p.map f ≫ a y by
      dsimp only
      rw [ha, ha, ← assoc, n]
      simp
    exact (p.map_comp _ _).symm.trans
      ((congrArg p.map (u.naturality f).symm).trans (p.map_comp _ _))
  · intro l
    dsimp only
    rw [hb, ha]
    simp

theorem functorData_ext [F.Full] {φ : Y → Z} {q r : FunctorData φ}
    (h : ∀ ⦃x y⦄ (f : x ⟶ y), q.map (F.map f) = r.map (F.map f))
    (s : ∀ l, q.map (T.leafEdge l) = r.map (T.leafEdge l)) :
    q = r := by
  have anchor (y : Y) : ∃ (x : X), ∃ a : y ⟶ F.obj x, q.map a = r.map a := by
    obtain ⟨x|l,rfl⟩ := T.cover.surjective y
    · exact ⟨x, 𝟙 (F.obj x), (q.map_id _).trans (r.map_id _).symm⟩
    · exact ⟨_, _, s l⟩
  apply FunctorData.ext
  funext y y' f
  obtain ⟨x, a, ha⟩ := anchor y
  obtain ⟨x', b, hb⟩ := anchor y'
  obtain ⟨g, hg⟩ := F.map_surjective (inv a ≫ f ≫ b)
  have e : f = a ≫ F.map g ≫ inv b := by simp [hg]
  rw [e]
  simp only [q.map_comp, r.map_comp, q.map_inv, r.map_inv, ha, hb, h]

theorem extend_free [F.IsEquivalence] {A : Generators X} (h : A.Free) :
    (T.extend A).Free := by
  intro Z _ φ d
  obtain ⟨p, hp, u⟩ := h Z (fun x => φ (F.obj x)) fun e => d (.inl e)
  obtain ⟨q, hq, s⟩ := T.lift φ p fun l => d (.inr l)
  refine ⟨q, ?_, fun r hr => T.functorData_ext ?_ (fun l => (hr (.inr l)).trans (s l).symm)⟩
  · rintro (e|l)
    · exact (hq _).trans (hp e)
    · exact s l
  · intro x y f
    have E := u (FunctorData.ofFunctor (F ⋙ r.functor)) fun e => hr (.inl e)
    exact (congrArg (fun p => p.map f) E).trans (hq f).symm

end LeafVertices

def FreelyPresentable (X : Type) [Groupoid.{0} X] : Prop :=
  ∃ A : Generators X, A.Free

theorem FreelyPresentable.ofInj {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y]
    (h : FreelyPresentable X) (F : X ⥤ Y) [F.IsEquivalence] (hi : Injective F.obj) :
    FreelyPresentable Y := by
  obtain ⟨A, h⟩ := h
  exact ⟨_, (LeafVertices.complement F hi).extend_free h⟩

def FreelyPresentable.presentedGroupoid (h : FreelyPresentable X) : PresentedGroupoid where
  V := X
  generators := h.choose
  free := h.choose_spec

variable {A : Type}

def MeetsComponents (i : A → X) : Prop := ∀ x : X, ∃ a, Nonempty (i a ⟶ x)

theorem meetsComponents_iff (F : X ⥤ Y) :
    MeetsComponents F.obj ↔ F.EssSurj := by
  constructor
  · intro h
    refine ⟨fun y => ?_⟩
    obtain ⟨x, ⟨f⟩⟩ := h y
    exact ⟨x, ⟨asIso f⟩⟩
  · intro e y
    exact ⟨F.objPreimage y, ⟨(F.objObjPreimageIso y).hom⟩⟩

theorem MeetsComponents.map {i : A → X} (hi : MeetsComponents i) (F : X ⥤ Y)
    (hF : MeetsComponents F.obj) :
    MeetsComponents (fun a => F.obj (i a)) := by
  intro y
  obtain ⟨x, ⟨f⟩⟩ := hF y
  obtain ⟨a, ⟨g⟩⟩ := hi x
  exact ⟨a, ⟨F.map g ≫ f⟩⟩

theorem MeetsComponents.cancel {i : A → X} (F : X ⥤ Y) [F.Full]
    (h : MeetsComponents (fun a => F.obj (i a))) : MeetsComponents i := by
  intro x
  obtain ⟨a, ⟨f⟩⟩ := h (F.obj x)
  exact ⟨a, ⟨F.preimage f⟩⟩

def InducedGroupoid (_ : A → X) := A

instance (i : A → X) : Groupoid.{0} (InducedGroupoid i) where
  Hom a b := i a ⟶ i b
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := assoc
  inv := Groupoid.inv
  inv_comp := Groupoid.inv_comp
  comp_inv := Groupoid.comp_inv

def toAmbient (i : A → X) : InducedGroupoid i ⥤ X where
  obj := i
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance (i : A → X) : (toAmbient i).Full := ⟨fun g => ⟨g, rfl⟩⟩

instance (i : A → X) : (toAmbient i).Faithful := ⟨fun e => e⟩

theorem MeetsComponents.equivalence {i : A → X} (h : MeetsComponents i) :
    (toAmbient i).IsEquivalence where
  essSurj := (meetsComponents_iff _).mp h

private def relation (X : Type) [Groupoid.{0} X] : Setoid X :=
  ⟨fun x y => Nonempty (x ⟶ y),
    ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩

def Separated (X : Type) [Groupoid.{0} X] : Prop :=
  ∀ ⦃x y : X⦄, (x ⟶ y) → x = y

theorem skeleton (X : Type) [Groupoid.{0} X] :
    ∃ (A : Type) (i : A → X), MeetsComponents i ∧ Separated (InducedGroupoid i) := by
  refine ⟨_root_.Quotient (relation X), _root_.Quotient.out,
    fun x => ⟨_, _root_.Quotient.mk_out (s := relation X) x⟩, ?_⟩
  intro a b f
  exact (_root_.Quotient.out_eq a).symm.trans
    ((_root_.Quotient.sound (s := relation X) ⟨f⟩).trans (_root_.Quotient.out_eq b))

private theorem separated_lift (s : Separated X)
    (φ : X → Y) (q : ∀ x, End x →* End (φ x)) :
    ∃ p : FunctorData φ, ∀ x (f : End x), p.map f = q x f := by
  let m {x y : X} (f : x ⟶ y) (h : x = y) : φ x ⟶ φ y := by
    subst y
    exact q x f
  refine ⟨⟨fun f => m f (s f), fun x => (q x).map_one, ?_⟩, fun _ _ => rfl⟩
  intro x y z f g
  cases s f
  cases s g
  exact (q x).map_mul g f

theorem Separated.freelyPresentable (s : Separated X) (h : LocallyFree X) :
    FreelyPresentable X := by
  choose I e he using h
  let A : Generators X := {
    E := Σ x, I x
    src := Sigma.fst
    tgt := Sigma.fst
    edge := fun i => e i.1 i.2 }
  refine ⟨A, ?_⟩
  intro Y _ φ d
  have H (x : X) := he x (End (φ x)) (fun i => d ⟨x, i⟩)
  choose q hq using fun x => (H x).exists
  obtain ⟨p, hp⟩ := separated_lift s φ q
  refine ⟨p, fun i => (hp _ _).trans (hq i.1 i.2), fun r hr => ?_⟩
  apply FunctorData.ext
  funext x y f
  cases s f
  have eq : r.functor.mapEnd x = q x :=
    (H x).unique (fun i => hr ⟨x, i⟩) (hq x)
  exact (DFunLike.congr_fun eq f).trans (hp x f).symm

theorem LocallyFree.freelyPresentable (h : LocallyFree X) : FreelyPresentable X := by
  obtain ⟨A, i, hi, s⟩ := skeleton X
  have := hi.equivalence
  refine (s.freelyPresentable (h.ofFullyFaithful (toAmbient i))).ofInj (toAmbient i) ?_
  exact fun _ _ e => s ((toAmbient i).preimage (eqToHom e))

end

end OAI.CategoryTheory.GroupoidCoefficients
