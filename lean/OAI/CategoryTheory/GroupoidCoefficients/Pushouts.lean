import OAI.CategoryTheory.GroupoidCoefficients.FreePresentations

/-!
A groupoid pushout can be tested on compatible edge assignments after restricting to object families
that meet every component.
-/

/-!
## Squares after restriction to a full set of objects

`PushoutSquare` specifies pushout extension of edge assignments with the object-assignment
fixed.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory Category

variable {X Y Z T V A : Type}
  [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} Z] [Groupoid.{0} T] [Groupoid.{0} V]

/-- Move paths between two tables. -/
def mapIndices (F : X ⥤ Y) (x : A → X) (y : A → Y)
    (h : ∀ a, F.obj (x a) = y a) :
    FunctorData (Y := InducedGroupoid y) (fun i : InducedGroupoid x => (i :
          InducedGroupoid y)) := by
  have e : (fun a => F.obj (x a)) = y := funext h
  subst y
  exact
    { map := fun f => F.map f
      map_id := fun _ => F.map_id _
      map_comp := fun f g => F.map_comp f g }

theorem mapIndices_comp {i : X ⥤ Y} {u : Y ⥤ T}
    {x : A → X} {y : A → Y} {t : A → T}
    (hi hu h) {a b : InducedGroupoid x} (f : a ⟶ b) :
    (mapIndices u y t hu).map ((mapIndices i x y hi).map f) =
      (mapIndices (i ⋙ u) x t h).map f := by
  have e : (fun a => i.obj (x a)) = y := funext hi
  have e' : (fun a => u.obj (y a)) = t := funext hu
  subst y t
  rfl

theorem mapIndices_comm (i : X ⥤ Y) (j : X ⥤ Z) (u : Y ⥤ T) (v : Z ⥤ T)
    (e : i ⋙ u = j ⋙ v)
    (x : A → X) (y : A → Y) (z : A → Z) (t : A → T)
    (hi hj hu hv) {a b : InducedGroupoid x} (f : a ⟶ b) :
    (mapIndices u y t hu).map ((mapIndices i x y hi).map f) =
      (mapIndices v z t hv).map ((mapIndices j x z hj).map f) := by
  have h (a) : (i ⋙ u).obj (x a) = t a := (congrArg u.obj (hi a)).trans (hu a)
  rw [mapIndices_comp hi hu h]
  generalize i ⋙ u = F at h e ⊢
  subst F
  exact (mapIndices_comp hj hv h f).symm

abbrev RestrictedData (x : A → X) (φ : A → V) := FunctorData (X := InducedGroupoid x) φ

/-- Restriction of colorings of paths among the given objects. -/
def restrict (F : X ⥤ Y) (x : A → X) (y : A → Y)
    (h : ∀ a, F.obj (x a) = y a) {φ : A → V}
    (p : RestrictedData y φ) : RestrictedData x φ :=
  FunctorData.ofFunctor ((mapIndices F x y h).functor ⋙ p.functor)

theorem restrict_comm (i : X ⥤ Y) (j : X ⥤ Z) (u : Y ⥤ T) (v : Z ⥤ T)
    (e : i ⋙ u = j ⋙ v)
    (x : A → X) (y : A → Y) (z : A → Z) (t : A → T)
    (hi hj hu hv) {φ : A → V} (p : RestrictedData t φ) :
    restrict i x y hi (restrict u y t hu p) =
      restrict j x z hj (restrict v z t hv p) := by
  apply FunctorData.ext
  funext _ _ f
  exact congrArg p.map (mapIndices_comm _ _ _ _ e x y z t hi hj hu hv f)

theorem mapIndices_bijective (F : X ⥤ Y) [F.Full] [F.Faithful] (x : A → X) (y : A → Y)
    (h : ∀ a, F.obj (x a) = y a) (a b : InducedGroupoid x) :
    Bijective (fun f : a ⟶ b => (mapIndices F x y h).map f) := by
  have e : (fun a => F.obj (x a)) = y := funext h
  subst y
  exact ⟨fun _ _ e => F.map_injective e, F.map_surjective⟩

theorem restrict_bijective (F : X ⥤ Y) [F.Full] [F.Faithful] (x : A → X) (y : A → Y)
    (h : ∀ a, F.obj (x a) = y a) (φ : A → V) :
    Bijective (restrict F x y h (φ := φ)) := by
  have b := mapIndices_bijective F x y h
  let r := mapIndices F x y h
  constructor
  · intro p q e
    apply FunctorData.ext
    funext a a' f
    obtain ⟨g, rfl⟩ := (b a a').surjective f
    exact congrArg (fun t => t.map g) e
  · intro p
    let s :=
      fun (a b : InducedGroupoid y) => (Equiv.ofBijective _ (mapIndices_bijective F x y h a b)).symm
    have sr {a b : InducedGroupoid x} (f : a ⟶ b) : s a b (r.map f) = f :=
      Equiv.symm_apply_apply _ _
    have one (a : InducedGroupoid x) : s a a (𝟙 _) = 𝟙 _ := by
      rw [← r.map_id a, sr]
    have mul {a a' a'' : InducedGroupoid y} (f : a ⟶ a') (g : a' ⟶ a'') :
        s _ _ (f ≫ g) = s _ _ f ≫ s _ _ g := by
      obtain ⟨f, rfl⟩ := (b a a').surjective f
      obtain ⟨g, rfl⟩ := (b a' a'').surjective g
      erw [← r.map_comp, sr, sr, sr]
    refine ⟨⟨fun f => p.map (s _ _ f), ?_, ?_⟩, ?_⟩
    · intro a; erw [one]; exact p.map_id _
    · intro a b c f g; rw [mul]; exact p.map_comp _ _
    · apply FunctorData.ext
      funext a b f
      exact congrArg p.map (sr f)

section
variable (i : X ⥤ Y) (j : X ⥤ Z) (u : Y ⥤ T) (v : Z ⥤ T)

structure PushoutSquare : Prop where
  comm : i ⋙ u = j ⋙ v
  meetsComponents_left : MeetsComponents i.obj
  meetsComponents_right : MeetsComponents j.obj
  meetsComponents_total : MeetsComponents (i ⋙ u).obj
  glue {A : Type} (x : A → X) (hx : MeetsComponents x)
    (y : A → Y) (z : A → Z) (t : A → T)
    (hi hj hu hv)
    {V : Type} [Groupoid.{0} V] (φ : A → V)
    (p : RestrictedData y φ) (q : RestrictedData z φ)
    (compat : restrict i x y hi p = restrict j x z hj q) :
    ∃! r, restrict u y t hu r = p ∧ restrict v z t hv r = q

structure ThinPushout : Prop extends PushoutSquare i j u v where
  thin : Quiver.IsThin X
  left_thin : Quiver.IsThin Y
  right_thin : Quiver.IsThin Z

end

section Pull

variable {X' Y' Z' T' : Type}
  [Groupoid.{0} X'] [Groupoid.{0} Y'] [Groupoid.{0} Z'] [Groupoid.{0} T']
  {i : X ⥤ Y} {j : X ⥤ Z} {u : Y ⥤ T} {v : Z ⥤ T}
  {i' : X' ⥤ Y'} {j' : X' ⥤ Z'} {u' : Y' ⥤ T'} {v' : Z' ⥤ T'}

theorem MeetsComponents.pullback (hi : MeetsComponents i'.obj)
    (f : X ⥤ X') (g : Y ⥤ Y') [f.EssSurj] [g.Full]
    (e : i ⋙ g = f ⋙ i') :
    MeetsComponents i.obj := by
  apply MeetsComponents.cancel g
  change MeetsComponents (i ⋙ g).obj
  rw [e]
  exact ((meetsComponents_iff f).mpr inferInstance).map i' hi

theorem PushoutSquare.pullback (w : PushoutSquare i' j' u' v')
    (comm : i ⋙ u = j ⋙ v)
    (f : X ⥤ X') (g : Y ⥤ Y') (h : Z ⥤ Z') (k : T ⥤ T')
    [f.IsEquivalence] [g.IsEquivalence] [h.IsEquivalence] [k.IsEquivalence]
    (ei : i ⋙ g = f ⋙ i')
    (ej : j ⋙ h = f ⋙ j')
    (eu : u ⋙ k = g ⋙ u')
    (ev : v ⋙ k = h ⋙ v') :
    PushoutSquare i j u v where
  comm := comm
  meetsComponents_left := w.meetsComponents_left.pullback f g ei
  meetsComponents_right := w.meetsComponents_right.pullback f h ej
  meetsComponents_total := w.meetsComponents_total.pullback f k (by
    rw [Functor.assoc, eu, ← Functor.assoc, ei, Functor.assoc])
  glue {A} x hx y z t hi hj hu hv _ _ φ p q compat := by
    let x' := fun a => f.obj (x a)
    let y' := fun a => g.obj (y a)
    let z' := fun a => h.obj (z a)
    let t' := fun a => k.obj (t a)
    have hx' : MeetsComponents x' := hx.map f ((meetsComponents_iff _).mpr inferInstance)
    have xf (a) : f.obj (x a) = x' a := rfl
    have yg (a) : g.obj (y a) = y' a := rfl
    have zh (a) : h.obj (z a) = z' a := rfl
    have tk (a) : k.obj (t a) = t' a := rfl
    have hi' (a) : i'.obj (x' a) = y' a :=
      (Functor.congr_obj ei.symm _).trans (congrArg g.obj (hi a))
    have hj' (a) : j'.obj (x' a) = z' a :=
      (Functor.congr_obj ej.symm _).trans (congrArg h.obj (hj a))
    have hu' (a) : u'.obj (y' a) = t' a :=
      (Functor.congr_obj eu.symm _).trans (congrArg k.obj (hu a))
    have hv' (a) : v'.obj (z' a) = t' a :=
      (Functor.congr_obj ev.symm _).trans (congrArg k.obj (hv a))
    have bg := restrict_bijective g y y' yg φ
    have bh := restrict_bijective h z z' zh φ
    obtain ⟨p, rfl⟩ := bg.surjective p
    obtain ⟨q, rfl⟩ := bh.surjective q
    rw [restrict_comm i f g i' ei x y x' y' hi xf yg hi',
        restrict_comm j f h j' ej x z x' z' hj xf zh hj'] at compat
    obtain ⟨r, ⟨rp, rq⟩, un⟩ := w.glue x' hx' y' z' t' hi' hj' hu' hv' φ p q
      ((restrict_bijective f x x' xf φ).injective compat)
    have gu := restrict_comm u g k u' eu y t y' t' hu yg tk hu' (φ := φ)
    have hv := restrict_comm v h k v' ev z t z' t' hv zh tk hv' (φ := φ)
    refine ⟨restrict k t t' tk r, ⟨by rw [gu, rp], by rw [hv, rq]⟩, ?_⟩
    rintro s ⟨sp, sq⟩
    obtain ⟨s, rfl⟩ := (restrict_bijective k t t' tk φ).surjective s
    rw [gu] at sp
    rw [hv] at sq
    rw [un s ⟨bg.injective sp, bh.injective sq⟩]

private theorem thin_pull (f : X ⥤ Y) [f.Faithful] (h : Quiver.IsThin Y) :
    Quiver.IsThin X := fun _ _ => ⟨fun _ _ => f.map_injective (Subsingleton.elim ..)⟩

end Pull

theorem mapIndices_toAmbient (F : X ⥤ Y) (x : A → X) (y : A → Y)
    (h : ∀ a, F.obj (x a) = y a) :
    (mapIndices F x y h).functor ⋙ toAmbient y = toAmbient x ⋙ F := by
  have e : (fun a => F.obj (x a)) = y := funext h
  subst y
  rfl

/-! ## The combined edge set freely generates at a separating table -/

def unionEdges (u : Y ⥤ T) (v : Z ⥤ T)
    (y : A → Y) (z : A → Z) (t : A → T)
    (hu : ∀ a, u.obj (y a) = t a)
    (hv : ∀ a, v.obj (z a) = t a)
    (L : Generators (InducedGroupoid y)) (R : Generators (InducedGroupoid z)) :
    Generators (InducedGroupoid t) where
  E := L.E ⊕ R.E
  src := Sum.elim L.src R.src
  tgt := Sum.elim L.tgt R.tgt
  edge
    | .inl e => (mapIndices u y t hu).map (L.edge e)
    | .inr e => (mapIndices v z t hv).map (R.edge e)

theorem separated_ext {φ : X → Y} (s : Separated X) (thin : Quiver.IsThin X)
    (p q : FunctorData φ) : p = q := by
  apply FunctorData.ext
  funext x y f
  cases s f
  rw [Subsingleton.elim f (𝟙 x), p.map_id, q.map_id]

def emptyGenerators (X : Type) [Groupoid.{0} X] : Generators X :=
  ⟨Empty, Empty.elim, Empty.elim, fun e => e.elim⟩

theorem emptyGenerators_free (s : Separated X) (thin : Quiver.IsThin X) :
    (emptyGenerators X).Free := by
  intro V _ φ edge
  let p : FunctorData φ :=
    { map := fun f => eqToHom (congrArg φ (s f))
      map_id := fun _ => rfl
      map_comp := fun _ _ => (eqToHom_trans _ _).symm }
  exact ⟨p, fun e => Empty.elim e, fun q _ => separated_ext s thin q p⟩

variable {i : X ⥤ Y} {j : X ⥤ Z} {u : Y ⥤ T} {v : Z ⥤ T}

theorem PushoutSquare.union_free (w : PushoutSquare i j u v)
    (x : A → X) (hx : MeetsComponents x)
    (s : Separated (InducedGroupoid x)) (thin : Quiver.IsThin (InducedGroupoid x))
    (y : A → Y) (z : A → Z) (t : A → T)
    (hi : ∀ a, i.obj (x a) = y a) (hj : ∀ a, j.obj (x a) = z a)
    (hu hv)
    (L : Generators (InducedGroupoid y)) (R : Generators (InducedGroupoid z))
    (hL : L.Free) (hR : R.Free) :
    (unionEdges u v y z t hu hv L R).Free := by
  intro V _ φ edge
  obtain ⟨p, hp, up⟩ := hL V φ fun l => edge (.inl l)
  obtain ⟨q, hq, uq⟩ := hR V φ fun l => edge (.inr l)
  obtain ⟨r, ⟨rp, rq⟩, un⟩ := w.glue x hx y z t hi hj hu hv φ p q
    (separated_ext s thin _ _)
  refine ⟨r, ?_, fun r' hr => un r'
    ⟨up _ (fun l => hr (.inl l)), uq _ (fun l => hr (.inr l))⟩⟩
  rintro (e|e)
  · exact (congrArg (fun a => a.map (L.edge e)) rp).trans (hp e)
  · exact (congrArg (fun a => a.map (R.edge e)) rq).trans (hq e)

/-- A square on tables witnessing an edge-union pushout. The four vertical comparisons by
`toAmbient` strictly commute (`mapIndices_toAmbient`). -/
structure SquareIndexing (i : X ⥤ Y) (j : X ⥤ Z) (u : Y ⥤ T) (v : Z ⥤ T) where
  A : Type
  x : A → X
  y : A → Y
  z : A → Z
  t : A → T
  hi : ∀ a, i.obj (x a) = y a
  hj : ∀ a, j.obj (x a) = z a
  hu : ∀ a, u.obj (y a) = t a
  hv : ∀ a, v.obj (z a) = t a
  L : Generators (InducedGroupoid y)
  R : Generators (InducedGroupoid z)
  fX : (emptyGenerators (InducedGroupoid x)).Free
  fL : L.Free
  fR : R.Free
  fT : (unionEdges u v y z t hu hv L R).Free
  eX : (toAmbient x).IsEquivalence
  eY : (toAmbient y).IsEquivalence
  eZ : (toAmbient z).IsEquivalence
  eT : (toAmbient t).IsEquivalence

theorem SquareIndexing.comm (s : SquareIndexing i j u v) (h : i ⋙ u = j ⋙ v) :
    (mapIndices i s.x s.y s.hi).functor ⋙ (mapIndices u s.y s.t s.hu).functor =
      (mapIndices j s.x s.z s.hj).functor ⋙ (mapIndices v s.z s.t s.hv).functor := by
  refine Functor.ext (fun _ => rfl) ?_
  intro _ _ f
  exact (mapIndices_comm _ _ _ _ h s.x s.y s.z s.t s.hi s.hj s.hu s.hv f).trans
    ((Category.id_comp (_ ≫ 𝟙 _)).trans (Category.comp_id _)).symm

theorem PushoutSquare.squareIndexing (w : PushoutSquare i j u v)
    (thinX : Quiver.IsThin X)
    (hy : LocallyFree Y)
    (hz : LocallyFree Z) :
    Nonempty (SquareIndexing i j u v) := by
  obtain ⟨A, x, hx, s⟩ := skeleton X
  have thin := thin_pull (toAmbient x) thinX
  let y := fun a => i.obj (x a)
  let z := fun a => j.obj (x a)
  let t := fun a => (i ⋙ u).obj (x a)
  obtain ⟨L, fL⟩ := (hy.ofFullyFaithful (toAmbient y)).freelyPresentable
  obtain ⟨R, fR⟩ := (hz.ofFullyFaithful (toAmbient z)).freelyPresentable
  exact ⟨{
    A := A
    x := x
    y := y
    z := z
    t := t
    hi := fun _ => rfl
    hj := fun _ => rfl
    hu := fun _ => rfl
    hv := fun _ => Functor.congr_obj w.comm.symm _
    L := L
    R := R
    fX := emptyGenerators_free s thin
    fL := fL
    fR := fR
    fT := w.union_free x hx s thin y z t (fun _ => rfl) (fun _ => rfl) _ _ L R fL fR
    eX := hx.equivalence
    eY := (hx.map i w.meetsComponents_left).equivalence
    eZ := (hx.map j w.meetsComponents_right).equivalence
    eT := (hx.map _ w.meetsComponents_total).equivalence }⟩

theorem ThinPushout.squareIndexing (w : ThinPushout i j u v) :
    Nonempty (SquareIndexing i j u v) :=
  w.toPushoutSquare.squareIndexing w.thin (LocallyFree.thin w.left_thin)
    (LocallyFree.thin w.right_thin)

end

end OAI.CategoryTheory.GroupoidCoefficients
