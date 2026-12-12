import OAI.CategoryTheory.UnaryEquivalences
import OAI.CategoryTheory.WeightedDiagram.IndexCategory
import OAI.CategoryTheory.WeightedDiagram.WeightFiltration

/-!
Adding weights to a diagram gives natural comparison maps for marked completions and transports the
Segal and Morita conditions.
-/

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category DG DG.DGCat OAI.Geometry.Skein.SpatialAlgebra

variable {S : PhasePair} {B : GlobalDiagram .bare}

structure MarkedCompletion (e : S.globalDiagram .bare ⟶ B) where
  L : GlobalDiagram .lifted
  g : S.globalDiagram .lifted ⟶ L
  erase : ForgetPhase L B
  square : g ≫ erase = S.forgetPhase ≫ (dimPull .lifted).map e
  morita (x) : MoritaEquivalence (g.app x)
  completeSegal : CompleteSegal L
  steps : PrismLocal L

def MarkedCompletion.map {B' : GlobalDiagram .bare} {e : S.globalDiagram .bare ⟶ B}
    (g : MarkedCompletion e) (f : B ⟶ B') : MarkedCompletion (e ≫ f) where
  L := g.L
  g := g.g
  erase := g.erase ≫ (dimPull .lifted).map f
  square := by rw [← assoc,g.square,assoc,Functor.map_comp]
  morita := g.morita
  completeSegal := g.completeSegal
  steps := g.steps

/-- First stage on the bare side. -/
structure PairedCompletion (R : S.Reflection) where
  bare : ReflectedDiagrams
  enter : (⟨S.globalDiagram .bare, R.mirror .bare⟩ : ReflectedDiagrams) ⟶ bare
  morita (x) : MoritaEquivalence (enter.hom.app x)
  completeSegal : CompleteSegal bare.obj
  steps : PrismLocal bare.obj
  markedCompletion : MarkedCompletion enter.hom

structure CompletionFunctors where
  functor : ReflectedDiagrams ⥤ ReflectedDiagrams
  unit : 𝟭 _ ⟶ functor
  morita {X : ReflectedDiagrams} (seg : X.obj.Segal) (x) : MoritaEquivalence ((unit.app X).hom.app x)
  completeSegal {X : ReflectedDiagrams} (seg : X.obj.Segal) : CompleteSegal (functor.obj X).obj

lemma CompletionFunctors.steps (c : CompletionFunctors) {X : ReflectedDiagrams} (seg : X.obj.Segal)
    (h : MoritaSteps X.obj) :
    PrismLocal (c.functor.obj X).obj :=
  ((moritaSteps_iff (f := (c.unit.app X).hom) (c.morita seg)).mp h).steps
    (c.completeSegal seg).segal (fun _ e => (c.completeSegal seg).completeAtUnary e)

lemma CompleteSegal.moritaSegal {B : GlobalDiagram .bare} (g : CompleteSegal B) : B.Segal :=
  fun _ _ _ _ _ c => DKEquivalence.morita (g.segal c)

end

end OAI.CategoryTheory.WeightedDiagram

/-! Last section produces a system from `PairedCompletion` and `CompletionFunctors`. -/

namespace OAI.CategoryTheory.WeightedDiagram

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory MonoidalCategory Category
open OAI.Algebra.BigradedComplex BigradedDG

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

section raw

attribute [local instance] DGCat.relativeDK
open DG.DGCat

section

variable {A B C D : DG.DGCat}

lemma isoOnHMap (f : A ⟶ B) {a b} (w : A.bundled.Isomorphic a b) :
    B.bundled.Isomorphic (f.obj a) (f.obj b) :=
  w.map (quasiFunctor f)

lemma isoOnHOf {f : A ⟶ B} (h : QuasiFullyFaithful f) {a b}
    (w : B.bundled.Isomorphic (f.obj a) (f.obj b)) : A.bundled.Isomorphic a b :=
  Morita.BundledCategory.Isomorphic.lift ((qff_iff_quasiFunctor f).mp h) w

lemma isoOnHTensor {a a' b b'} (u : A.bundled.Isomorphic a a') (v : B.bundled.Isomorphic b b') :
    (A ⊗ B).bundled.Isomorphic (a, b) (a', b') :=
  (isoOnHMap (rightPt A b) u).trans (isoOnHMap (leftPt a' B) v)

lemma isoOnH_eq {a b : A.Obj} (h : a = b) : A.bundled.Isomorphic a b :=
  h ▸ Morita.BundledCategory.Isomorphic.refl A.bundled _

end

section
variable {I : Type} {S T : Morita.BundledCategory} {a b a' b' : S}
  (p : S.Iso a a') (q : S.Iso b b')

def conjugate : S.cohomology a b → S.cohomology a' b' := fun u => q.val ⋄ u ⋄ p.inv

lemma conjugate_inv (u : S.cohomology a b) :
    conjugate p.symm q.symm (conjugate p q u) = u := by
  change q.inv ⋄ (q.val ⋄ u ⋄ p.inv) ⋄ p.val = _
  rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, p.inverse_laws.2, Morita.cohomComp_id,
      ← Morita.cohomComp_assoc, q.inverse_laws.2, Morita.id_cohomComp]

lemma conjugate_bij : Function.Bijective (conjugate p q) :=
  ⟨Function.LeftInverse.injective (conjugate_inv p q),
    Function.RightInverse.surjective (conjugate_inv p.symm q.symm)⟩

lemma conjugate_zero : conjugate p q 0 = 0 := by
  unfold conjugate
  rw [map_zero, LinearMap.zero_apply, map_zero]

lemma conjugate_map (F : S ⥤ₕ T) (u : S.cohomology a b) :
    F.underlying.mapCohomology (conjugate p q u) =
      conjugate (p.map F.underlying) (q.map F.underlying) (F.underlying.mapCohomology u) := by
  unfold conjugate; rw [F.underlying.mapCohomology_mul, F.underlying.mapCohomology_mul]; rfl

end

section
variable {A B C D : DG.DGCat} {a b a' b' : A.Obj}

lemma conjugate_mapH (f : A ⟶ B) (p : A.bundled.Iso a a') (q : A.bundled.Iso b b')
    (u : A.bundled.cohomology a b) :
    mapH (f.map a' b') (conjugate p q u) =
      conjugate (p.map (quasiFunctor f).underlying) (q.map (quasiFunctor f).underlying)
        (mapH (f.map a b) u) :=
  (Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) _ _ _).symm.trans
    ((conjugate_map p q (quasiFunctor f) u).trans
      (congrArg _ (Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) _ _ _)))

lemma quasi_isoOnH (f : A ⟶ B) (p : A.bundled.Isomorphic a a') (q : A.bundled.Isomorphic b b')
    (h : (f.map a b).QuasiIso) : (f.map a' b').QuasiIso := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
  rw [quasi_iff_total] at *
  refine (Function.Bijective.of_comp_iff _ (conjugate_bij p q)).mp ?_
  have e : mapH (f.map a' b') ∘ conjugate p q =
      conjugate (p.map (quasiFunctor f).underlying) (q.map (quasiFunctor f).underlying) ∘ mapH (f.map a b) :=
    funext (conjugate_mapH f p q)
  rw [e]
  exact (conjugate_bij ..).comp h

def ZeroOnH (f : A ⟶ B) (a b) := ∀ u, mapH (f.map a b) u = 0

lemma zeroOnH_isoOnH (f : A ⟶ B) (p : A.bundled.Isomorphic a a') (q : A.bundled.Isomorphic b b')
    (h : ZeroOnH f a b) : ZeroOnH f a' b' := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
  intro u
  obtain ⟨t, rfl⟩ := (conjugate_bij p q).2 u
  rw [conjugate_mapH, h, conjugate_zero]

lemma zero_isoOnH (p : A.bundled.Isomorphic a a') (q : A.bundled.Isomorphic b b')
    (h : ∀ u : A.bundled.cohomology a b, u = 0) (u : A.bundled.cohomology a' b') : u = 0 := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
  obtain ⟨t, rfl⟩ := (conjugate_bij p q).2 u
  rw [h t, conjugate_zero]

lemma zeroOnH_pass (f : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (g : C ⟶ D)
    (w : f ≫ j = i ≫ g) (ih : (i.map a b).QuasiIso) (h : ZeroOnH f a b) :
    ZeroOnH g (i.obj a) (i.obj b) := by
  have t : ZeroOnH (f ≫ j) a b := by
    intro u
    exact (DFunLike.congr_fun (mapH_comp _ _) u).trans
      ((congrArg (mapH (j.map _ _)) (h u)).trans (map_zero (mapH (j.map _ _)).map))
  rw [w] at t
  intro u
  obtain ⟨v, rfl⟩ := ((quasi_iff_total _).mp ih).2 u
  exact (DFunLike.congr_fun (mapH_comp _ _) v).symm.trans (t v)

lemma quasi_pass (f : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (g : C ⟶ D)
    (w : f ≫ j = i ≫ g) (ih : (i.map a b).QuasiIso) (jh : (j.map (f.obj a) (f.obj b)).QuasiIso) :
    (f.map a b).QuasiIso ↔ (g.map (i.obj a) (i.obj b)).QuasiIso := by
  calc
    _ ↔ ((f ≫ j).map a b).QuasiIso :=
      (WeakEq.left (f := DGCat.on f rfl rfl) (g := DGCat.on j rfl rfl) jh).symm
    _ ↔ ((i ≫ g).map a b).QuasiIso := by rw [w]
    _ ↔ _ := WeakEq.right (f := DGCat.on i rfl rfl) (g := DGCat.on g rfl rfl) ih

end

lemma IsZero.coh {X : Cochain} (h : IsZero X) (u : X.coh) : u = 0 := by
  obtain ⟨x, hx, rfl⟩ := X.surj u
  obtain rfl := h x
  exact X.cl_zero _

lemma WeightFiltration.zeroOnH {A : DG.DGCat} (s : WeightFiltration A) {a b}
    (h : s.wt a ≠ s.wt b) : ZeroOnH s.projectWeight a b := by
  intro u
  change mapH (s.projectHom a b) u = 0
  rw [projectHom, ite_eq_right h]
  obtain ⟨x, hx, rfl⟩ := (A.homComplex a b).surj u
  rw [mapH_cl]
  exact Cochain.cl_zero ..

namespace FilteredCover

variable {I K : Type} [Preorder I] [Preorder K]
  {A B C D : DG.DGCat} (p : FilteredCover I A B)

lemma quasi {a b} (h : p.index b ≤ p.index a) :
    (p.forget.map a b).QuasiIso := by
  have := p.iso h
  exact WeakEq.iso (DGCat.on p.forget rfl rfl)

lemma ff (q : FilteredCover K C D) (f : A ⟶ C) (g : B ⟶ D)
    (w : f ≫ q.forget = p.forget ≫ g)
    (d : QuasiFullyFaithful g)
    (e : ∀ a b, q.index (f.obj b) ≤ q.index (f.obj a) ↔ p.index b ≤ p.index a) :
    QuasiFullyFaithful f := by
  intro a b
  by_cases h : p.index b ≤ p.index a
  · exact (quasi_pass _ _ _ _ w (p.quasi h) (q.quasi ((e a b).mpr h))).mpr (d _ _)
  · have := (p.isZero h).iso (DGCat.on f rfl rfl) (q.isZero ((e a b).not.mpr h))
    exact WeakEq.iso (DGCat.on f rfl rfl)

end FilteredCover

namespace Weighted

variable {F : SplitDiagram J DG.DGCat}
variable {x y z : J} {p : x ⟶ y} {q : x ⟶ z}

lemma dk_map {f : x ⟶ y} (hf : Active f) (i : Inert f)
    (d : DKEquivalence (F.map hf)) : DKEquivalence ((diagram F).map hf) := by
  refine ⟨(filteredCover F x).ff (filteredCover F y) _ _ (slotMap_forgetWeight F hf) d.1
    (fun _ _ => Weight.le_active_inert hf i _ _), ?_⟩
  rintro ⟨b, n⟩
  obtain ⟨m, rfl⟩ := Weight.send_surj i n
  obtain ⟨a, h⟩ := d.2 b
  let p := filteredCover F y
  let e := p.lift (fun t => (t, Weight.send f m)) (𝟙 _) (fun _ => rfl)
    (fun _ _ k => (k le_rfl).elim)
  exact ⟨(a, m), isoOnHMap e h⟩

lemma split_surj (s : CompleteSegal F) (c : Cuts p q) :
    Function.Surjective ((diagram F).split c).obj := by
  rintro ⟨⟨a, l⟩, ⟨b, m⟩⟩
  obtain ⟨u, h⟩ := s.split_surj c (a, b)
  obtain ⟨n, rfl, rfl⟩ := Weight.exists_split c l m
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact ⟨(u, n), Prod.ext (Prod.ext h₁ rfl)
    (Prod.ext h₂ rfl)⟩

lemma segal (s : CompleteSegal F) : (diagram F).Segal := by
  intro x y z p' q' c
  have d : DKEquivalence (F.split c) := s.segal c
  refine ⟨(filteredCover F x).ff ((filteredCover F y).tensor (filteredCover F z)) _ _
    (slotSplit_forgetWeight F c) d.1 (fun _ _ => Weight.le_split c _ _), ?_⟩
  intro a
  obtain ⟨b, h⟩ := split_surj s c a
  exact ⟨b, isoOnH_eq h⟩

structure CompletionSquare (F : SplitDiagram J DG.DGCat) {A B : SplitDiagram J DG.DGCat}
    (e : A ⟶ B) (v : B ⟶ A) (k : B ⟶ B) where
  i : F ⟶ A
  j : diagram F ⟶ B
  completeSegal : CompleteSegal F
  segal : B.Segal
  i_morita (x : J) : MoritaEquivalence (i.app x)
  j_morita (x : J) : MoritaEquivalence (j.app x)
  e_square : zeroSection F ≫ j = i ≫ e
  v_square : project F ≫ i = j ≫ v
  k_square : projectWeight F ≫ j = j ≫ k

lemma isoOnH_square {A B C D : DG.DGCat} {a : A.Obj}
    {f : A ⟶ B} {i : A ⟶ C} {j : B ⟶ D} {g : C ⟶ D}
    (w : f ≫ j = i ≫ g) {x} (h : C.bundled.Isomorphic (i.obj a) x) :
    D.bundled.Isomorphic (j.obj (f.obj a)) (g.obj x) :=
  (isoOnH_eq (DGCat.obj_congr w a)).trans (isoOnHMap g h)

lemma app_square {X Y V W : SplitDiagram J DG.DGCat}
    {f : X ⟶ Y} {i : X ⟶ V} {j : Y ⟶ W} {g : V ⟶ W}
    (w : f ≫ j = i ≫ g) (x : J) :
    f.app x ≫ j.app x = i.app x ≫ g.app x :=
  congrArg (fun t => SplitDiagram.Hom.app t x) w

namespace CompletionSquare
variable {A B : SplitDiagram J DG.DGCat}
    {e : A ⟶ B} {v : B ⟶ A} {k : B ⟶ B} (d : CompletionSquare F e v k)

def Pure (x : J) (a : (B.obj x).Obj) (m : ℤ) : Prop :=
  ∃ b : ((diagram F).obj x).Obj, Weight.total b.2 = m ∧
    (B.obj x).bundled.Isomorphic ((d.j.app x).obj b) a

lemma split (c : Cuts p q)
    {a b u i j} (hb : d.Pure y b i) (hu : d.Pure z u j)
    (w : (B.obj y ⊗ B.obj z).bundled.Isomorphic ((B.split c).obj a) (b, u)) :
    d.Pure x a (i+j) := by
  obtain ⟨b', rfl, f⟩ := hb; obtain ⟨u', rfl, g⟩ := hu
  obtain ⟨r, h⟩ := split_surj d.completeSegal c (b', u')
  refine ⟨r, ?_, isoOnHOf (show DKEquivalence (B.split c) from d.segal c).1 ?_⟩
  · have hp : Weight.send p r.2 = b'.2 := by
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd e1
      exact e2
    have hq : Weight.send q r.2 = u'.2 := by
      have e1 := congrArg Prod.snd h
      have e2 := congrArg Prod.snd e1
      exact e2
    rw [← hp, ← hq, Weight.total_split c]
  · refine (isoOnH_eq ?_).trans ((isoOnHTensor f g).trans w.symm)
    exact (DGCat.obj_congr (d.j.split c) r).trans
      (congrArg (d.j.app y ⊗ₘ d.j.app z).obj h)

lemma pure_zero_of_isEmpty (hx : IsEmpty (Slot x)) (a) : d.Pure x a 0 := by
  let b := ((diagram F).unit hx).inv.obj ()
  refine ⟨b, Weight.empty_total hx _, isoOnH_eq ?_⟩
  exact (DGCat.obj_bijective (B.unit hx).hom).1 rfl

lemma zero {a b i j} (ha : d.Pure x a i) (hb : d.Pure x b j) (lt : i < j) :
    ∀ u : (B.obj x).bundled.cohomology a b, u = 0 := by
  obtain ⟨a', rfl, f⟩ := ha; obtain ⟨b', rfl, g⟩ := hb
  refine zero_isoOnH f g ?_
  intro u
  obtain ⟨t, rfl⟩ := ((quasi_iff_total _).mp ((d.j_morita x).1 a' b')).2 u
  rw [((weightFiltration F x).isZero lt).coh t]
  exact map_zero (mapH _).map

lemma ff (hx : arity x = 1)
    {a b i j} (ha : d.Pure x a i) (hb : d.Pure x b j) (le : j ≤ i) :
    ((v.app x).map a b).QuasiIso := by
  obtain ⟨a', rfl, f⟩ := ha; obtain ⟨b', rfl, g⟩ := hb
  exact quasi_isoOnH _ f g ((quasi_pass _ _ _ _ (app_square d.v_square x)
    ((d.j_morita x).1 a' b') ((d.i_morita x).1 _ _)).mp
      ((filteredCover F x).quasi (Weight.le_of_total hx le)))

lemma kills {a b i j} (ha : d.Pure x a i) (hb : d.Pure x b j) (lt : j < i) :
    ZeroOnH (k.app x) a b := by
  obtain ⟨a', rfl, f⟩ := ha; obtain ⟨b', rfl, g⟩ := hb
  exact zeroOnH_isoOnH _ f g (zeroOnH_pass _ _ _ _ (app_square d.k_square x)
    ((d.j_morita x).1 a' b') ((weightFiltration F x).zeroOnH lt.ne'))

lemma i_dk (hx : arity x = 1) : DKEquivalence (d.i.app x) :=
  (d.i_morita x).dk_of_moritaComplete (d.completeSegal.completeAtUnary hx)

def pureWeights : PureWeights e v k where
  Pure := d.Pure
  active {x y u} f _ _ h := by
    obtain ⟨a, rfl, w⟩ := h
    exact ⟨_, Weight.total_active f _, isoOnH_square (d.j.natural f) w⟩
  split := d.split
  empty := d.pure_zero_of_isEmpty
  isoOnH h w := by
    obtain ⟨a, rfl, v⟩ := h
    exact ⟨a, rfl, v.trans w⟩
  zero _ := d.zero
  quasiOfLe := d.ff
  vanishOfDecrease _ := d.kills
  fixed {x} _ _ _ h := by
    obtain ⟨a, rfl, w⟩ := h
    exact (isoOnH_square (app_square d.k_square x) w).symm.trans w
  zeroSection {x} hx a := by
    obtain ⟨a', h⟩ := (d.i_dk hx).2 a
    exact ⟨_, Weight.total_zero, isoOnH_square (app_square d.e_square x) h⟩
  lift {x} hx a i := by
    obtain ⟨a', h⟩ := (d.i_dk hx).2 a
    obtain ⟨m, rfl⟩ := Weight.one_exists hx i
    refine ⟨(d.j.app x).obj (a', m), ⟨(a', m), rfl, isoOnH_eq rfl⟩, (isoOnH_eq ?_).trans h⟩
    exact DGCat.obj_congr (app_square d.v_square x).symm (a', m)
  generates {x} _ := fun M h =>
    (d.j_morita x).2 M (fun a => h ⟨_, _, a, rfl, isoOnH_eq rfl⟩)

end CompletionSquare
end Weighted

open OAI.Geometry.Skein.SpatialAlgebra

section
open OAI.Geometry.Skein.EnhancedSewing
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U}

lemma inert_step (x : Index T) {P : Topology.Prism} (r : P ⟶ x.cell) :
    Inert (x.step r) := by
  intro s
  have e (u : Slot x) : slotMap (x.step r) u = some u :=
    slotMap_id (x := (x.pull r).fiber) u
  exact ⟨s, e s, fun t h => Option.some.inj ((e t).symm.trans h)⟩

lemma Weighted.steps {F : Diagram T} (s : PrismLocal F) : PrismLocal (diagram F) :=
  fun x _ r => dk_map (x.active_step r) (inert_step x r) (s x r)

end

open Weighted

def addWeights (X : ReflectedDiagrams) : ReflectedDiagrams :=
  ⟨diagram X.obj, mirror (tight_minus .bare) X.fixed⟩

def weightDiagram (X : ReflectedDiagrams) : WeightIndex ⥤ ReflectedDiagrams :=
  WeightIndex.diagram (a := X) (b := addWeights X)
    ⟨zeroSection _, mirror_zeroSection ..⟩
    ⟨project _, mirror_project ..⟩
    ⟨projectWeight _, mirror_projectWeight ..⟩
    (InvolutionData.EquivariantObj.Hom.ext (zeroSection_project _))
    (InvolutionData.EquivariantObj.Hom.ext (zeroSection_projectWeight _))
    (InvolutionData.EquivariantObj.Hom.ext (projectWeight_projectWeight _))

lemma preSegal (X : ReflectedDiagrams) (h : CompleteSegal X.obj) :
    ∀ p, ((weightDiagram X).obj p).obj.Segal
  | .base => h.segal
  | .weighted => segal h

lemma preSteps (X : ReflectedDiagrams) (s : PrismLocal X.obj) :
    ∀ p, PrismLocal ((weightDiagram X).obj p).obj
  | .base => s
  | .weighted => steps s

end raw

open OAI.Geometry.Skein.SpatialAlgebra Weighted DG.DGCat

lemma preMorita (X : ReflectedDiagrams) (h : CompleteSegal X.obj) (p) :
    ((weightDiagram X).obj p).obj.Segal :=
  fun _ _ _ _ _ c => DKEquivalence.morita (preSegal X h p c)

namespace CompletionFunctors

variable (G : CompletionFunctors)

def diagram (X : ReflectedDiagrams) : WeightIndex ⥤ ReflectedDiagrams := weightDiagram X ⋙ G.functor

lemma natural {X Y : ReflectedDiagrams} (f : X ⟶ Y) :
    f.hom ≫ (G.unit.app Y).hom =
      (G.unit.app X).hom ≫ (G.functor.map f).hom :=
  congrArg InvolutionData.EquivariantObj.Hom.hom (G.unit.naturality f)

def pass (X : ReflectedDiagrams) (h : CompleteSegal X.obj) :
    CompletionSquare X.obj ((G.diagram X).map WeightIndex.includeZero).hom
      ((G.diagram X).map WeightIndex.forget).hom ((G.diagram X).map WeightIndex.project).hom where
  i := (G.unit.app X).hom
  j := (G.unit.app (addWeights X)).hom
  completeSegal := h
  segal := (G.completeSegal (preMorita X h .weighted)).segal
  i_morita := G.morita h.moritaSegal
  j_morita := G.morita (preMorita X h .weighted)
  e_square := G.natural ((weightDiagram X).map WeightIndex.includeZero)
  v_square := G.natural ((weightDiagram X).map WeightIndex.forget)
  k_square := G.natural ((weightDiagram X).map WeightIndex.project)

variable {S : PhasePair} {R : S.Reflection} (s : PairedCompletion R)

def system : WeightSystem R where
  diagram := G.diagram s.bare
  enter := s.enter ≫ G.unit.app s.bare
  morita x :=
    have hf : WeakEq (s.enter.hom.app x) := s.morita x
    have hg : WeakEq ((G.unit.app s.bare).hom.app x) := G.morita s.completeSegal.moritaSegal x
    WeakEq.comp hf hg
  completeSegal p := G.completeSegal (preMorita s.bare s.completeSegal p)
  steps p := G.steps (preMorita _ s.completeSegal p)
    (moritaSteps_of_steps (preSteps _ s.steps p))
  pureWeights := (G.pass s.bare s.completeSegal).pureWeights

def markedCompletion : MarkedCompletion (G.system s).enter.hom :=
  s.markedCompletion.map (G.unit.app s.bare).hom

end CompletionFunctors

end

end OAI.CategoryTheory.WeightedDiagram
