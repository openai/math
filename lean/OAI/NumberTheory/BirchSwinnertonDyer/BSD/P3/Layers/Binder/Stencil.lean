module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Pages.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Binding
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down

/-!
# Presentation change, from compact data to a side

This bridge has two kinds of coordinates on the three cochain systems:

* the panel, with compact support as in Expansion / Source;
* the side (arrow into the compact center).

Both are formed from a single stencil: global complex, local complexes
at arbitrary coefficients, total local complex with coordinates,
localization (or expansion). Its constructors neatly factor definitional
equalities: stencil on all finite coefficients, panel substituting
Impact-coefficients, side restricting to admissible coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open SharedCat BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Common Raw Spec.Hub
open _root_.CochainComplex CochainComplex mappingFiber

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} {A : Atlas K S}
  {B : Type 1} [LargeCategory B] [Abelian B]
open Pages Wide

section
variable {G : Type} [Group G] [TopologicalSpace G]

def Exact (F : FRep G ⥤ Cpx B) : Prop :=
  ∀ {L M N} {f : L ⟶ M} {g : M ⟶ N}, FRep.SES f g → IsSES (F.map f) (F.map g)

def ledger (F : FRep G ⥤ Cpx B) (e : Exact F) : System G B where
  obj M := F.obj (rep M)
  map f := F.map (arrow f)
  ident M := F.map_id (rep M)
  comp f g := F.map_comp (arrow f) (arrow g)
  ses _ _ h := ses_iff.mpr (e (ses_arrow h))

end

variable (A B) in
structure Stencil where
  glob : FRep (GalS K S) ⥤ Cpx B
  here (v : SPlace K S) : localCat v ⥤ Cpx B
  home : Exact glob
  there (v) : Exact (here v)
  total : FRep (GalS K S) ⥤ Cpx B
  places (M) : Parts (fun v => (here v).obj ((leg S A.ref v).obj M)) (total.obj M)
  natural {M N} (f : M ⟶ N) (v) :
    total.map f ≫ (places N).π v = (places M).π v ≫ (here v).map ((leg S A.ref v).map f)
  localize : glob ⟶ total
  atPlace (M v) : glob.obj M ⟶ (here v).obj ((leg S A.ref v).obj M)
  projection (M v) : localize.app M ≫ (places M).π v = atPlace M v

namespace Stencil

variable (s : Stencil A B)

def panel : Panel (lobby A) B where
  globalSystem := ledger s.glob s.home
  localSystem v := ledger (s.here v) (s.there v)
  loc M v := s.atPlace (rep M) v
  compact M := gather (s.localize.app (rep M)) (s.places (rep M)) _ (s.projection (rep M))

def center : FRep (GalS K S) ⥤ Cpx B where
  obj M := mappingFiber (s.localize.app M)
  map f := mappingFiber.map _ _ _ _ (s.localize.naturality f)
  map_id _ := by simp
  map_comp _ _ := by simp [← mappingFiber.map_comp]

lemma natural_ι {M N} (f : M ⟶ N) (v) :
    (s.here v).map ((leg S A.ref v).map f) ≫ (s.places N).ι v =
    (s.places M).ι v ≫ s.total.map f := by
  apply (s.places N).π_ext
  intro w
  rw [Category.assoc, Category.assoc, s.natural]
  obtain rfl|h := eq_or_ne v w
  · simp
  · rw [(s.places N).ι_π_ne h, (s.places M).ι_π_ne_assoc h, comp_zero, zero_comp]

def stroke : Side (leg S A.ref) B where
  center := s.center
  zone v := s.here v ⋙ loops _
  hook v := {
    app := fun M => corner (s.localize.app M) ((s.places M).ι v)
    naturality := fun _ _ f => corner_natural _ _ _ _ _ _ _
      (s.localize.naturality f) (s.natural_ι f v) }

def side := scopes s.stroke

open scoped ZeroObject

abbrev slot (X : Cpx B) (i j : ℤ) (h : j + 1 = i) :
    (loop X).X i ≅ X.X j :=
  have := down.isIso_loop_snd X i j h
  asIso (snd _ i j h)
lemma slot_d (X : Cpx B) (i j : ℤ) (h : j + 1 = i) :
    (loop X).d i (i+1) ≫ (slot X (i+1) i rfl).hom =
    -((slot X i j h).hom ≫ X.d j i) := by
  simpa using d_snd (0 : (0 : CochainComplex B ℤ) ⟶ X) i (i+1) j rfl h

lemma slot_natural {X Y : Cpx B} (f : X ⟶ Y) (i j : ℤ) (h : j + 1 = i) :
    (loopMap f).f i ≫ (slot Y i j h).hom =
    (slot X i j h).hom ≫ f.f j :=
  map_f_snd _ _ _ _ _ _ _ h

variable {M N : FRep (GalS K S)}

abbrev glance (M) (v) (i j : ℤ) (h : j+1 = i) :=
  snd (s.localize.app M) i j h ≫ ((s.places M).π v).f j

lemma glimpse (f : M ⟶ N) (v i j h) :
    (s.center.map f).f i ≫ 𝟙 _ ≫ s.glance N v i j h =
    𝟙 _ ≫ s.glance M v i j h ≫ ((s.here v).map ((leg S A.ref v).map f)).f j := by
  dsimp only [center, glance]
  rw [Category.id_comp, Category.id_comp, map_f_snd_assoc, Category.assoc,
    ← comp_f, s.natural, comp_f]

lemma fetch (f : M ⟶ N) :
    s.center.map f ≫ 𝟙 _ ≫ π (s.localize.app N) =
    𝟙 _ ≫ π (s.localize.app M) ≫ s.glob.map f := by
  simp [center]
variable (M)

lemma hook_zero (v) :
    corner (s.localize.app M) ((s.places M).ι v) ≫ 𝟙 _ ≫ π (s.localize.app M) = 0 := by
  ext i
  simp

lemma hook_off (v w) (hne : v ≠ w) (i j h) :
    (corner (s.localize.app M) ((s.places M).ι v)).f i ≫ 𝟙 _ ≫ s.glance M w i j h = 0 := by
  rw [Category.id_comp, glance, corner_snd_assoc, ← comp_f, (s.places M).ι_π_ne hne, zero_f, comp_zero]

lemma hook_hit (v i j h) :
    (corner (s.localize.app M) ((s.places M).ι v)).f i ≫ 𝟙 _ ≫ s.glance M v i j h ≫
      ((s.here v).map (𝟙 _)).f j =
    (slot _ i j h).hom := by
  rw [Category.id_comp, (s.here v).map_id, id_f, Category.comp_id, glance,
    corner_snd_assoc, ← comp_f, (s.places M).ι_π, id_f, Category.comp_id]
  rfl

def back : Back (eRack S A.ref) s.panel s.side where
  center _ := Iso.refl _
  fst f := s.fetch (coefficient f)
  snd f := s.glimpse (coefficient f)
  slot v x := slot ((s.here v).obj x)
  diff v x := slot_d ((s.here v).obj x)
  natural v _ _ f := slot_natural ((s.here v).map f)
  hook_fst v x := s.hook_zero (Pages.finiteRep x) v
  hook_off v x := s.hook_off (Pages.finiteRep x) v
  hook_slot v x := s.hook_hit (Pages.finiteRep x) v
end Stencil

/-! ## Evaluation

Package the last two fields of Binding, abstracting the fiber and local evaluation
(on coefficients) and the route (on sides). For stencils the fields follow from an
evaluation on finite representations inducing both.
-/

section
variable {C : Type 1} [LargeCategory C] [Abelian C]
  (W : B ⥤ C) [W.Additive] {p : Panel (lobby A) B} {q : Panel (lobby A) C}
  {X : Side (eRes S A.ref) B} {Y : Side (eRes S A.ref) C}

structure Merge
    (a : Back (eRack S A.ref) p X) (b : Back (eRack S A.ref) q Y)
    (eval : BSDSpec.Laurent.Layers.Route (Layers.extend (L := lobby A) W X) Y)
    (cpt : ∀ M, (complexes W).obj (p.compact M).obj ⟶ (q.compact M).obj)
    (loc : ∀ v M, (complexes W).obj ((p.localSystem v).obj M) ⟶ (q.localSystem v).obj M) :
    Prop where
  center (x) :
    eval.center.app x ≫ (b.center x).hom =
    (complexes W).map (a.center x).hom ≫ cpt ((eRack S A.ref).globalView.obj x)
  zone (v x i j h) :
    ((eval.zone v).app x).f i ≫ (b.slot v x i j h).hom =
    W.map (a.slot v x i j h).hom ≫
      (loc v (((eRack S A.ref).localView v).obj x)).f j

variable (s : Stencil A B) (t : Stencil A C)

lemma Stencil.merge (eval : BSDSpec.Laurent.Layers.Route (Layers.extend (L := lobby A) W s.side) t.side)
    (center : ∀ N, (complexes W).obj (s.center.obj N) ⟶ t.center.obj N)
    (zone : ∀ v N, (complexes W).obj ((s.here v).obj N) ⟶ (t.here v).obj N)
    (c : ∀ x, eval.center.app x = center (Pages.finiteRep x))
    (z : ∀ v x, (eval.zone v).app x = loopOver W (zone v x)) :
    Merge W s.back t.back eval
      (fun M => center (rep M)) (fun v M => zone v (rep M)) where
  center x := by
    change _ ≫ 𝟙 _ = (complexes W).map (𝟙 _) ≫ _
    rw [Category.comp_id, (complexes W).map_id, Category.id_comp]
    exact c x
  zone v x i j h := by
    rw [z]
    exact loopOver_snd W (zone v x) i j h

end

def via {P : Plaza} {w : Wire P} {p : Source (lobby A)}
    (q : Expansion w p) {X : Side (eRes S A.ref) (ModuleCat ℤ)}
    {Y : Side (eRes S A.ref) P.PIP}
    (a : Back (eRack S A.ref) (arithmetic p) X)
    (b : Back (eRack S A.ref) (geometric q) Y)
    (eval : BSDSpec.Laurent.Layers.Route (Layers.extend (L := lobby A) w.W X) Y)
    (h : Merge w.W a b eval (fun M => (q.onFiber M).map) (fun v => (q.laur v).eval)) :
    Binding q where
  E := _
  F := _
  res := eRes S A.ref
  rack := eRack S A.ref
  sky := X
  leaves := Y
  blue := a
  green := b
  eval := eval
  center := h.center
  zone := h.zone

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder
