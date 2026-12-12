import OAI.CategoryTheory.DGCat.HullExtension
import OAI.CategoryTheory.TwistedComplex.TensorOperations

/-!
Shifts and mapping cones generate the strict envelope. Acyclicity of morphism complexes can be
checked on the original objects.
-/

namespace OAI.CategoryTheory.TwistedComplex

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex Function

lemma reflect_homogeneous {X Y : Cochain} (F : Hom X Y) (h : Injective F) {x g}
    (p : Homogeneous g (F x)) : Homogeneous g x :=
  X.cx.mem_component.mpr (h ((X.cx.map_proj Y.cx.toGrading
    F.map (fun _ _ h => F.preservesDegree h) g x).trans (Y.cx.mem_component.mp p)))

/-- Pairing the inclusion and table makes it convenient to open up the explicit
`DGCat.TwistedComplex` model via one rewrite by `exists_frame`. -/
structure Envelope (S : Morita.BundledCategory) where
  base : Morita.BundledCategory
  enter : S ⥤₀ base

def strictEnvelope (S : Morita.BundledCategory) : Envelope S where
  base := ⟨_, Morita.IndexedCategory.ofCategory (hull S.underlying.toCategory)⟩
  enter := hull.ι S.underlying.toCategory

opaque chosenEnvelope (S : Morita.BundledCategory) : {q : Envelope S // q = strictEnvelope S} := ⟨_,rfl⟩
def envelope (S : Morita.BundledCategory) := (chosenEnvelope S).1

lemma exists_frame (S : Morita.BundledCategory) : envelope S = strictEnvelope S :=
  (chosenEnvelope S).2

def twisted (S : Morita.BundledCategory) : BigradedDG.Morita.BundledCategory := (envelope S).base

def inclusion (S : Morita.BundledCategory) : S ⥤₀ twisted S := (envelope S).enter

variable {S T U : Morita.BundledCategory} {x y z : S}

abbrev singleton (x : S) : twisted S := (inclusion S).obj x

/-- Chain-level map on atoms. -/
def inclusionMap : S.homComplex x y →ₗ[ℂ] (twisted S).homComplex (singleton x) (singleton y) :=
  map (inclusion S)

private lemma ff_inclusion (S : Morita.BundledCategory) : FullyFaithful (inclusion S) := by
  unfold inclusion twisted
  rw [exists_frame]
  exact fullyFaithful_inclusion (A := S.underlying.toCategory)

private lemma ff_map {P Q : Morita.BundledCategory} (F : P ⥤₀ Q) (h : FullyFaithful F)
    (x y : P) : Bijective (map F (x := x) (y := y)) := h x y

lemma inclusionMap_bij : Bijective (inclusionMap (x := x) (y := y)) := ff_map _ (ff_inclusion S) x y

lemma homogeneous_inclusionMap_iff (f : S.homComplex x y) {g} :
    Homogeneous g (inclusionMap f) ↔ Homogeneous g f :=
  ⟨reflect_homogeneous ((inclusion S).map x y) inclusionMap_bij.1, homogeneous_map _⟩

lemma homogeneous_inclusionMap {f : S.homComplex x y} {g} (h : Homogeneous g f) :
    Homogeneous g (inclusionMap f) :=
  (homogeneous_inclusionMap_iff _).2 h

lemma d_inclusionMap (f : S.homComplex x y) : ∂₀ (inclusionMap f) = inclusionMap (∂₀ f) :=
  d_map (inclusion S) _

lemma inclusionMap_mul (f : S.homComplex y z) (g : S.homComplex x y) :
    inclusionMap (f ⊚₀ g) = inclusionMap f ⊚₀ inclusionMap g := map_mul (inclusion S) ..

lemma inclusionMap_unit (S : Morita.BundledCategory) (x : S) : inclusionMap (unit S x) = unit _ _ :=
  map_unit (inclusion S) _

def inverseMap : (twisted S).homComplex (singleton x) (singleton y) →ₗ[ℂ] S.homComplex x y :=
  (LinearEquiv.ofBijective inclusionMap inclusionMap_bij).symm.toLinearMap

lemma inclusionMap_inverseMap (f : (twisted S).homComplex (singleton x) (singleton y)) :
    inclusionMap (inverseMap f) = f :=
  (LinearEquiv.ofBijective inclusionMap inclusionMap_bij).apply_symm_apply _

lemma homogeneous_inverseMap {f : (twisted S).homComplex (singleton x) (singleton y)} {g}
    (h : Homogeneous g f) :
    Homogeneous g (inverseMap f) := by rwa [← homogeneous_inclusionMap_iff,inclusionMap_inverseMap]

def changeOf {d} (a : ShiftIso S.underlying.toCategory x y d) : S.ShiftedIso x y d where
  val := (S.homComplex ..).cl a.hom a.hom_closed
  inv := (S.homComplex ..).cl a.inv a.inv_closed
  gr := (S.homComplex ..).cl_G _ a.hom_degree
  grInv := (S.homComplex ..).cl_G _ a.inv_degree
  cancel := by
    constructor
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]; exact Cochain.cl_congr _ a.inv_hom
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]; exact Cochain.cl_congr _ a.hom_inv

def shift (S : Morita.BundledCategory) : (twisted S).Shift := by
  unfold twisted
  rw [exists_frame]
  exact {
    obj := fun d x => hull.shift x d
    iso := fun _ _ => changeOf (hull.shiftIso _ _)
  }

def comp (G : T ⥤₀ U) (F : S ⥤₀ T) : S ⥤₀ U := DGFunctor.comp G F

/-- Strict natural isomorphism. -/
structure NatIso (F G : S ⥤₀ T) where
  atObj : ∀ x : S, ChainIso T (F.obj x) (G.obj x)
  natural : ∀ {x y : S} (f : S.homComplex x y),
    (atObj y).val ⊚₀ map F f = map G f ⊚₀ (atObj x).val

def NatIso.ofEq {F G : S ⥤₀ T} (h : F = G) : NatIso F G := by
  subst h
  exact ⟨fun _ => .refl _ _, fun f => (left _).trans (right _).symm⟩

def ofShift (a : ShiftIso S.underlying.toCategory x y 0) : ChainIso S x y :=
  ⟨a.hom, a.inv, a.hom_degree, by have h := a.inv_degree; rw [neg_zero] at h; exact h, a.hom_closed, a.inv_closed, a.inv_hom, a.hom_inv⟩

open DGCat.HullFunctor.TensorExtension

def NatIso.ofDGCompatibility {F G : S ⥤₀ T} (a : NaturalIso F G) : NatIso F G where
  atObj x := ofShift (a.app x)
  natural f := a.naturality f

structure FunctorExtension (F : S ⥤₀ T) (q : Envelope S) (r : Envelope T) where
  act : q.base ⥤₀ r.base
  compat : NatIso (comp r.enter F) (comp act q.enter)

def extension (F : S ⥤₀ T) : FunctorExtension F (envelope S) (envelope T) := by
  rw [exists_frame S, exists_frame T]
  exact ⟨hullMap F, .ofEq (HullFunctor.HullInclusion.Naturality.naturality F).symm⟩

/-- Extend strict dg functors to twisted categories. -/
def extendFunctor (F : S ⥤₀ T) : twisted S ⥤₀ twisted T := (extension F).act

def natIso (F : S ⥤₀ T) :
    NatIso (comp (inclusion T) F) (comp (extendFunctor F) (inclusion S)) :=
  (extension F).compat

def componentIso (F : S ⥤₀ T) (x : S) :
    ChainIso (twisted T) (singleton (F.obj x)) ((extendFunctor F).obj (singleton x)) :=
  (natIso F).atObj x

lemma componentIso_map (F : S ⥤₀ T) (f : S.homComplex x y) :
    (componentIso F y).val ⊚₀ inclusionMap (map F f) =
      map (extendFunctor F) (inclusionMap f) ⊚₀ (componentIso F x).val :=
  (natIso F).natural f

variable (F : S.tensorProduct T ⥤₀ U)

structure BinaryExtension (q : Envelope S) (r : Envelope T) (s : Envelope U) where
  act : q.base.tensorProduct r.base ⥤₀ s.base
  compat : NatIso (comp s.enter F) (comp act (tensorFunctor q.enter r.enter))

def binaryExtension : BinaryExtension F (envelope S) (envelope T) (envelope U) := by
  rw [exists_frame S, exists_frame T, exists_frame U]
  exact {
    act := Extension.extend (B := S.underlying.toCategory) (A := T.underlying.toCategory) (C := U.underlying.toCategory)
      (comp (strictEnvelope U).enter F)
    compat := .ofDGCompatibility (Extension.restrictionIso (B := S.underlying.toCategory) (A := T.underlying.toCategory) (C := U.underlying.toCategory)
      (comp (strictEnvelope U).enter F))
  }

/-- Extend strict binary dg functors to twisted categories. -/
def extendFunctor₂ : (twisted S).tensorProduct (twisted T) ⥤₀ twisted U := (binaryExtension F).act

def natIso₂ :
    NatIso (comp (inclusion U) F) (comp (extendFunctor₂ F) (tensorFunctor (inclusion S)
          (inclusion T))) := (binaryExtension F).compat

def componentIso₂ (x : S) (u : T) :
    ChainIso (twisted U) (singleton (F.obj (x, u))) ((extendFunctor₂ F).obj (singleton x,
          singleton u)) :=
  (natIso₂ F).atObj (x, u)

private lemma NatIso.slide {V : Morita.BundledCategory}
    {F : S ⥤₀ T} {G : T ⥤₀ V} {P : S ⥤₀ U} {Q : U ⥤₀ V}
    (a : NatIso (comp G F) (comp Q P)) (f : S.homComplex x y) :
    (a.atObj y).val ⊚₀ map G (map F f) =
    map Q (map P f) ⊚₀ (a.atObj x).val :=
  a.natural f

lemma componentIso₂_map {u v : T} (f : S.homComplex x y) (g : T.homComplex u v) :
    (componentIso₂ F y v).val ⊚₀ inclusionMap (map F (f ⊗₀ g)) =
      map (extendFunctor₂ F) (inclusionMap f ⊗₀ inclusionMap g) ⊚₀ (componentIso₂ F x u).val := by
  unfold inclusionMap
  rw [← map_tensorFunctor]
  exact (natIso₂ F).slide (f ⊗₀ g)

end

end OAI.CategoryTheory.TwistedComplex

/-! Module-test generation by the atoms. -/

namespace OAI.CategoryTheory.TwistedComplex

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex

variable {S : Morita.BundledCategory} {x y z : S} {M : Morita.RightModule S.underlying}

def act : M.c () y →ₗ[ℂ] S.homComplex x y →ₗ[ℂ] M.c () x := (M.pairRight ..).e

local infixl:70 " ▷₀ " => act

lemma act_unit (m : M.c () x) : m ▷₀ unit S x = m := M.unital.a ..

lemma act_mul (m : M.c () z) (f : S.homComplex y z) (g : S.homComplex x y) :
    m ▷₀ (f ⊚₀ g) = m ▷₀ f ▷₀ g := M.underlying.assocRight ..

lemma d_act {f : S.homComplex x y} (hf : ∂₀ f = 0) (m : M.c () y) :
    ∂₀ (m ▷₀ f) = ∂₀ m ▷₀ f := by
  refine ((M.pairRight ..).deriv m f).trans ?_
  unfold diff at hf
  rw [hf, map_zero, add_zero]; rfl

def Acyclic (X : Cochain) : Prop := ∀ m : X, ∂₀ m = 0 → ∃ n, ∂₀ n = m

lemma acyclic_iff (X : Cochain) : Acyclic X ↔ Subsingleton (Morita.Cohomology X) := by
  constructor
  · intro h
    have a (x : Morita.Cohomology X) : x = 0 := by
      obtain ⟨m, hm, rfl⟩ := X.surj x
      exact (X.cl_eq0 _).2 (h m hm)
    exact ⟨fun x y => (a x).trans (a y).symm⟩
  · intro h m hm
    exact (X.cl_eq0 hm).1 (Subsingleton.elim ..)

lemma acyclic_split {I : Type*} [Fintype I] (x : I → S)
    (a : ∀ i, S.homComplex (x i) z) (b : ∀ i, S.homComplex z (x i))
    (da : ∀ i, ∂₀ (a i) = 0) (db : ∀ i, ∂₀ (b i) = 0)
    (split : ∑ i, a i ⊚₀ b i = unit S z)
    (h : ∀ i, Acyclic (M.c () (x i))) :
    Acyclic (M.c () z) := by
  intro m hm
  choose n hn using fun i => h i (m ▷₀ a i) (by rw [d_act (da i), hm]; simp)
  refine ⟨∑ i, n i ▷₀ b i, ?_⟩
  nth_rw 1 [← act_unit m]
  rw [← split, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [d_act (db i),hn,act_mul]

lemma acyclic_empty (he : unit S x = 0) : Acyclic (M.c () x) := by
  intro m _
  exact ⟨0, by rw [← act_unit m, he, map_zero, map_zero]⟩

lemma acyclic_shift {d} (a : ShiftIso S.underlying.toCategory x y d)
    (hx : Acyclic (M.c () x)) : Acyclic (M.c () y) :=
  acyclic_split (fun _ : Unit => x) (fun _ => a.hom) (fun _ => a.inv)
    (fun _ => a.hom_closed) (fun _ => a.inv_closed)
    (by rw [Fintype.sum_unique]; exact a.inv_hom) (fun _ => hx)

lemma acyclic_step {i : S.homComplex x z} {j : S.homComplex y z} {p : S.homComplex z x}
    {q : S.homComplex z y}
    (dj : ∂₀ j = 0) (dp : ∂₀ p = 0)
    (pi : p ⊚₀ i = unit S x) (qj : q ⊚₀ j = unit S y)
    (split : (i ⊚₀ p) + (j ⊚₀ q) = unit S z)
    (hx : Acyclic (M.c () x)) (hy : Acyclic (M.c () y)) :
    Acyclic (M.c () z) := by
  intro m hm
  obtain ⟨a, ha⟩ := hy (m ▷₀ j) (by rw [d_act dj, hm]; simp)
  let n := m - ∂₀ (a ▷₀ q)
  have hn : ∂₀ n = 0 := by
    rw [show n = _ from rfl, map_sub, hm]
    simp [diff]
  have nj : n ▷₀ j = 0 := by
    unfold n
    rw [map_sub, LinearMap.sub_apply, ← d_act dj, ← act_mul, qj, act_unit, ha, sub_self]
  have nip : n ▷₀ i ▷₀ p = n := by
    have t := act_unit n
    rw [← split, map_add, act_mul, act_mul, nj] at t
    simpa using t
  obtain ⟨b, hb⟩ := hx (n ▷₀ i) (by
    rw [← act_unit (∂₀ _), ← pi, act_mul, ← d_act dp, nip, hn]; simp)
  refine ⟨b ▷₀ p + a ▷₀ q, ?_⟩
  rw [map_add, d_act dp, hb, nip]
  exact sub_add_cancel ..

lemma acyclic_cone {f : S.homComplex x y} (w : ExtensionData S.underlying.toCategory x y z f)
    (hx : Acyclic (M.c () x)) (hy : Acyclic (M.c () y)) :
    Acyclic (M.c () z) :=
  acyclic_step (S := S) (i := w.inl) (j := w.inr) (p := w.fst) (q := w.snd)
    w.d_inr w.d_fst w.inl_fst w.inr_snd w.total hx hy

/-- Open, jump and atom induction on the twisted envelope. -/
theorem induction (P : twisted S → Prop) (seed : ∀ x, P (singleton x))
    (empty : ∀ x, unit (twisted S) x = 0 → P x)
    (join : ∀ x y z f, ExtensionData (twisted S).underlying.toCategory x y z f → P x → P y → P z)
    (jump : ∀ x y d, ShiftIso (twisted S).underlying.toCategory x y d → P x → P y) : ∀ x, P x := by
  revert P
  unfold singleton inclusion twisted
  rw [exists_frame]
  exact hull.Generation.induction (A := S.underlying.toCategory)

theorem generates (S : Morita.BundledCategory) : (twisted S).Generates singleton := by
  intro M h x
  apply (acyclic_iff _).mp
  exact induction (fun z => Acyclic (M.c () z))
    (fun i => (acyclic_iff _).mpr (h i))
    (fun _ => acyclic_empty)
    (fun _ _ _ _ => acyclic_cone)
    (fun _ _ _ => acyclic_shift)
    x

end

end OAI.CategoryTheory.TwistedComplex

namespace OAI.CategoryTheory.TwistedComplex

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open OAI.Geometry.Skein.SignedDisk DGCat

open DGCat.TwistedComplex

variable {S : Morita.BundledCategory} {x y : twisted S}

def cone (f : (twisted S).homComplex x y) (gf : Homogeneous (1, 0) f) (df : ∂₀ f = 0) :
    Σ z, ExtensionData (twisted S).underlying.toCategory x y z f := by
  revert x y
  unfold twisted
  rw [exists_frame]
  exact fun f gf df => ⟨_, hull.extensionData (A := S.underlying.toCategory) gf df⟩

def chooseShift (x : twisted S) (d) :
    Σ y, ShiftIso (twisted S).underlying.toCategory x y d := by
  revert x
  unfold twisted
  rw [exists_frame]
  exact fun x => ⟨_, hull.shiftIso x d⟩

def zeroObject (S : Morita.BundledCategory) : {x : twisted S // unit _ x = 0} := by
  unfold twisted
  rw [exists_frame]
  refine ⟨hull.Cone.zeroObj S.underlying.toCategory, ?_⟩
  apply funext; rintro ⟨i, j⟩; exact Fin.elim0 i

end

end OAI.CategoryTheory.TwistedComplex
