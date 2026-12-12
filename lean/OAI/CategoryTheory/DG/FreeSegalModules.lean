import OAI.CategoryTheory.DG.CartesianDerivedMaps
import OAI.CategoryTheory.DG.DGModule.DerivedExtension
import OAI.CategoryTheory.DG.ExactModuleFunctors

/-!
Free modules at the vertices give compact generators and a criterion for a cocone lift to be an
equivalence.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

universe v₁ u₁ v₂ u₂

/-- Choose left adjoint from bijectivity data. -/
theorem isRightAdjoint_of_universal_unit {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (R : D ⥤ C)
    (h : ∀ x, ∃ y, ∃ u : x ⟶ R.obj y,
      ∀ z, Function.Bijective (fun f : y ⟶ z => u ≫ R.map f)) :
    R.IsRightAdjoint := by
  choose y u hu using h
  let e (x z) := Equiv.ofBijective _ (hu x z)
  refine (Adjunction.adjunctionOfEquivLeft e ?_).isRightAdjoint
  intro x z z' g f
  change u x ≫ R.map (f ≫ g) = (u x ≫ R.map f) ≫ R.map g
  rw [assoc, R.map_comp]

namespace SegalRep

open CofiberCalculus
open Function (Bijective)

variable {V W : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A}
  {v : V} {B B' : DGModule (X.atVertex v)}

/-- Free on a generator. -/
def IsFree (M : SegalRep K X) (u : DerivedHom B (M.raw.atVertex v)) : Prop :=
  ∀ N, Bijective (fun f : M ⟶ N => u ≫ (atVertex K X v).map f)

variable {M N : SegalRep K X} {u : DerivedHom B (M.raw.atVertex v)}

def IsFree.desc (h : M.IsFree u) (g : DerivedHom B (N.raw.atVertex v)) : M ⟶ N :=
  ((h N).2 g).choose

@[reassoc]
theorem IsFree.fac (h : M.IsFree u) (g : DerivedHom B (N.raw.atVertex v)) :
    u ≫ (atVertex K X v).map (h.desc g) = g :=
  ((h N).2 g).choose_spec

theorem IsFree.ext (h : M.IsFree u) {f g : M ⟶ N}
    (e : u ≫ (atVertex K X v).map f = u ≫ (atVertex K X v).map g) :
    f = g := (h N).1 e

theorem IsFree.isIso_desc (h : M.IsFree u) {g : DerivedHom B (N.raw.atVertex v)}
    (k : N.IsFree g) : IsIso (h.desc g) :=
  ⟨k.desc u,
    h.ext (by erw [Functor.map_comp, h.fac_assoc, k.fac, (atVertex K X v).map_id, comp_id]),
    k.ext (by erw [Functor.map_comp, k.fac_assoc, h.fac, (atVertex K X v).map_id, comp_id])⟩

theorem IsFree.post (h : M.IsFree u) (f : M ⟶ N) [IsIso f] :
    N.IsFree (u ≫ (atVertex K X v).map f) := by
  intro P
  constructor
  · intro a b e
    rw [← cancel_epi f]
    exact h.ext (by rw [Functor.map_comp, Functor.map_comp, ← assoc, ← assoc]; exact e)
  · intro g
    refine ⟨inv f ≫ h.desc g, ?_⟩
    dsimp only
    rw [assoc, ← Functor.map_comp, IsIso.hom_inv_id_assoc, h.fac]

theorem IsFree.pre (h : M.IsFree u) (i : DerivedHom B' B) [IsIso i] :
    M.IsFree (i ≫ u) := by
  intro N
  constructor
  · intro a b e
    exact h.ext (by rw [← cancel_epi i, ← assoc, ← assoc]; exact e)
  · intro g
    exact ⟨h.desc (inv i ≫ g), by dsimp only; rw [assoc, h.fac, IsIso.hom_inv_id_assoc]⟩

def UniversalOver (M : SegalRep K X) (u : DerivedHom B (M.raw.atVertex v)) : Prop :=
  ∀ ⦃W : Type⦄ ⦃j : V → W⦄ ⦃D : AlgebraDiagram W DG.DGCat⦄
    ⦃a : AlgebraDiagram.Map j A D⦄ ⦃L : AlgebraRep D⦄ ⦃Y : ModuleDiagram D⦄
    (c : AlgebraRep.Map a K L) (m : ModuleDiagram.Map a X Y) (P : SegalRep L Y),
    Bijective (fun t : DerivedMap c m M P => u ≫ t.atVertex v)

section

variable {j : V → W} {D : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A D} {L : AlgebraRep D} {Y : ModuleDiagram D}
  {c : AlgebraRep.Map a K L} {m : ModuleDiagram.Map a X Y} {P : SegalRep L Y}

lemma derivedMap_atVertex_before (f : M ⟶ N) (t : DerivedMap c m N P) (v : V) :
    (t.before f.hom).atVertex v = (atVertex K X v).map f ≫ t.atVertex v :=
  t.before_app f.hom _

lemma bijective_before (f : M ⟶ N) [IsIso f] :
    Bijective (fun t : DerivedMap c m N P => t.before f.hom) := by
  constructor
  · intro t s e
    have h := congrArg (fun b => b.before (inv f).hom) e
    have eq : (inv f).hom ≫ f.hom = 𝟙 _ :=
      congrArg (·.hom) (IsIso.inv_hom_id f)
    dsimp only at h
    rw [← t.before_comp, ← s.before_comp, eq, t.before_id, s.before_id] at h
    exact h
  · intro t
    have eq : f.hom ≫ (inv f).hom = 𝟙 _ :=
      congrArg (·.hom) (IsIso.hom_inv_id f)
    exact ⟨t.before (inv f).hom, by dsimp only; rw [← t.before_comp, eq, t.before_id]⟩

end

theorem UniversalOver.post (h : M.UniversalOver u) (f : M ⟶ N) [IsIso f] :
    N.UniversalOver (u ≫ (atVertex K X v).map f) := by
  intro _ _ _ _ _ _ c m P
  simpa only [Function.comp_def, derivedMap_atVertex_before, assoc] using
    (h c m P).comp (bijective_before f)

theorem UniversalOver.pre (h : M.UniversalOver u) (i : DerivedHom B' B) [IsIso i] :
    M.UniversalOver (i ≫ u) := by
  intro _ _ _ _ _ _ c m P
  constructor
  · intro a b e
    exact (h c m P).1 (by rw [← cancel_epi i, ← assoc, ← assoc]; exact e)
  · intro g
    obtain ⟨t, ht⟩ := (h c m P).2 (inv i ≫ g)
    dsimp only at ht
    exact ⟨t, by dsimp only; rw [assoc, ht, IsIso.hom_inv_id_assoc]⟩

def HasFreeModules (K : AlgebraRep A) (X : ModuleDiagram A) : Prop :=
  ∀ v (B : DGModule (X.atVertex v)), ∃ (M : SegalRep K X) (u : DerivedHom B (M.raw.atVertex v)),
    M.IsFree u ∧ M.FreeAtEdges u ∧ M.UniversalOver u

theorem IsFree.universalOver (h : M.IsFree u) (H : HasFreeModules K X) : M.UniversalOver u := by
  obtain ⟨N, g, k, _, e⟩ := H v B
  have := k.isIso_desc h
  rw [← k.fac u]
  exact e.post (k.desc u)

namespace HasFreeModules

variable (H : HasFreeModules K X)

theorem free_iff_freeAtEdges (H : HasFreeModules K X) :
    M.IsFree u ↔ M.FreeAtEdges u := by
  obtain ⟨N, g, k, r, _⟩ := H v B
  constructor
  · intro h
    rw [← k.fac u, r.post_iff]
    exact k.isIso_desc h
  · intro h
    have : IsIso (k.desc u) := (r.post_iff _).mp (by rw [k.fac]; exact h)
    rw [← k.fac u]
    exact k.post _

theorem isRightAdjoint (H : HasFreeModules K X) (v : V) :
    (atVertex K X v).IsRightAdjoint :=
  isRightAdjoint_of_universal_unit _ (fun B =>
    let ⟨_, _, h, _⟩ := H v B.obj
    ⟨_, _, h⟩)

def free (H : HasFreeModules K X) (v : V) :
    Ho (DGModule (X.atVertex v)) ⥤ SegalRep K X :=
  letI := H.isRightAdjoint v
  (atVertex K X v).leftAdjoint

def freeAdj (v : V) : H.free v ⊣ atVertex K X v :=
  letI := H.isRightAdjoint v
  Adjunction.ofIsRightAdjoint _

theorem isFree_unit (v : V) (B : Ho (DGModule (X.atVertex v))) :
    ((H.free v).obj B).IsFree (B := B.obj) (v := v)
      ((H.freeAdj v).unit.app B) := by
  intro M
  simpa only [← (H.freeAdj v).homEquiv_unit] using
    ((H.freeAdj v).homEquiv B M).bijective

lemma comm_free (v : V) : CommutesSuspension (H.free v) :=
  (comm_atVertex K X v).left (H.freeAdj v)

end HasFreeModules
end SegalRep

namespace CofiberCalculus

variable {I : Type} {J : I → Type}
  {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {k : ∀ i, J i → C i} {L : ∀ i, C i ⥤ D} {R : ∀ i, D ⥤ C i}

theorem compactGenerators_family [HasCoproducts.{0} D] (s : ∀ i, CompactGenerators (k i))
    (adj : ∀ i, L i ⊣ R i) (sums : ∀ i, Sums (R i))
    (detect : ∀ {x y : D} (f : x ⟶ y), (∀ i, IsIso ((R i).map f)) → IsIso f) :
    CompactGenerators (fun p : Σ i, J i => (L p.1).obj (k p.1 p.2)) := by
  have ha (i) := (sums i).additive
  refine ⟨fun _ => ((s _).compact _).left (adj _) (sums _), ?_, ?_⟩
  · rintro ⟨i, j⟩ x
    have := (s i).small j ((R i).obj x)
    exact small_of_injective ((adj i).homEquiv (k i j) x).injective
  · intro x y f hf
    refine detect _ fun i => (s i).detect _ fun j => ?_
    convert ((adj i).homEquiv (k i j) y).bijective.comp ((hf ⟨i, j⟩).comp
      ((adj i).homEquiv (k i j) x).symm.bijective) using 1
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]

theorem suspends_family [∀ i, CofiberCalculus (C i)] [CofiberCalculus D] (s : ∀ i, Suspends (k i))
    (comm : ∀ i, CommutesSuspension (L i)) :
    Suspends (fun p : Σ i, J i => (L p.1).obj (k p.1 p.2)) := by
  rintro ⟨i, j⟩
  obtain ⟨j', e⟩ := (s i).map (comm i) j
  exact ⟨⟨i, j'⟩, e⟩

end CofiberCalculus

namespace SegalRep.HasFreeModules

open CofiberCalculus OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A}
variable (H : HasFreeModules K X)

/-- Free modules on shifted representables. -/
def generators (H : HasFreeModules K X) : (Σ v, (X.atVertex v).Obj × Degree) → SegalRep K X :=
  fun p => (H.free p.1).obj (DGModule.generators _ p.2)

theorem seed : CompactGenerators H.generators :=
  compactGenerators_family (fun _ => DGModule.generator _) H.freeAdj
    (sums_atVertex K X) isIso_of_atVertex

theorem suspends : Suspends H.generators :=
  suspends_family (L := H.free) (k := fun v => DGModule.generators (X.atVertex v))
    (fun _ => DGModule.suspends _) H.comm_free

end SegalRep.HasFreeModules

end

end OAI.CategoryTheory.DG

/-! ## Recognition of a functor into `SegalRep` -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

theorem HoAction.universalArrow_unit
    {C : Type u} [Category.{v} C] [Relative C]
    {D : Type u'} [Category.{v'} D] [Relative D]
    {R : D → C} (r : HoAction R)
    {L : Ho C ⥤ Ho D} (adj : L ⊣ r.functor) (x : Ho C) :
    UniversalArrow r (x := x.obj) (y := (L.obj x).obj) (adj.unit.app x) := by
  refine .of_bijective fun y => ?_
  change Function.Bijective (fun f : L.obj x ⟶ .of y => adj.unit.app x ≫ r.functor.map f)
  have e : (fun f : L.obj x ⟶ .of y => adj.unit.app x ≫ r.functor.map f) =
      (adj.homEquiv x (.of y) : _ → _) :=
    funext (fun _ => (adj.homEquiv_unit _ _ _).symm)
  rw [e]
  exact (adj.homEquiv x _).bijective

namespace SegalRep.HasFreeModules

open CofiberCalculus
open Function (Bijective)

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A}

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [CofiberCalculus D]
  [HasCoproducts.{0} D]
variable {F : D ⥤ SegalRep K X}
variable {L : ∀ q, Ho (DGModule (X.atVertex q)) ⥤ D}
variable {R : ∀ q, D ⥤ Ho (DGModule (X.atVertex q))}

theorem test (H : HasFreeModules K X) (n : ExactSums F)
    (adj : ∀ q, L q ⊣ R q) (comm : ∀ q, CommutesSuspension (R q))
    (detect : ∀ ⦃x y⦄ (f : x ⟶ y), (∀ q, IsIso ((R q).map f)) → IsIso f)
    (e : ∀ q, R q ≅ F ⋙ atVertex K X q)
    (test : ∀ q i, (F.obj ((L q).obj (DGModule.generators _ i))).FreeAtEdges (v := q)
      ((adj q).unit.app (DGModule.generators _ i) ≫ (e q).hom.app _)) :
    F.IsEquivalence := by
  refine (compactGenerators_family (fun _ => DGModule.generator _) adj
    (fun q => (n.sums.comp (sums_atVertex K X q)).iso (e q).symm)
    @detect).equivalence
    (suspends_family (fun _ => DGModule.suspends _)
      (fun q => (comm q).left (adj q)))
    H.seed n.exact n.sums ?_ ?_
  · rintro ⟨q, i⟩ y
    let b := DGModule.generators _ i
    let u := (adj q).unit.app b ≫ (e q).hom.app _
    have h := H.free_iff_freeAtEdges.mpr (test q i)
    let k (f : (F.obj ((L q).obj b) ⟶ F.obj y)) : b ⟶ (R q).obj y :=
      (u ≫ (atVertex K X q).map f) ≫ (e q).inv.app y
    have bk : Bijective k := ((Iso.homToEquiv ((e q).symm.app y)).bijective.comp
      (h (F.obj y)))
    have c (f : (L q).obj b ⟶ y) : k (F.map f) = (adj q).homEquiv _ _ f := by
      dsimp only [k, u]
      rw [Adjunction.homEquiv_unit]
      change ((_ ≫ _) ≫ (F ⋙ atVertex K X q).map f) ≫ _ = _
      rw [assoc _ _ ((F ⋙ atVertex K X q).map f), ← (e q).hom.naturality, assoc, assoc,
          Iso.hom_inv_id_app, comp_id]
    constructor
    · intro f g eq
      apply ((adj q).homEquiv b y).injective
      rw [← c, ← c]
      exact congrArg k eq
    · intro f
      exact ⟨_, bk.1 ((c _).trans (((adj q).homEquiv b y).apply_symm_apply _))⟩
  · rintro ⟨q, i⟩
    have h := H.free_iff_freeAtEdges.mpr (test q i)
    have := h.isIso_desc (H.isFree_unit q (DGModule.generators _ i))
    exact ⟨_, ⟨@asIso _ _ _ _ _ this⟩⟩

end

open DGModule hiding assoc

/-- Recognition criterion for a cusp functor. The last hypothesis can use any model of derived
extension of the shifted free generator. -/
theorem isEquivalence_of_generator_test (H : HasFreeModules K X)
    {Z : DG.DGCat} {F : Ho (DGModule Z) ⥤ SegalRep K X} (n : ExactSums F)
    (j : ∀ q, X.atVertex q ⟶ Z)
    (detect : ∀ ⦃M N : DGModule Z⦄ (f : DerivedHom M N),
      (∀ q, IsIso (derivedRestrict (j q) f)) → IsIso f)
    (e : ∀ q, (derivedRestrict (j q)).functor ≅ F ⋙ atVertex K X q)
    (test : ∀ q i, ∃ (M : DGModule Z)
      (u : DerivedHom (DGModule.generators _ i).obj (restrict (j q) M)),
      UniversalArrow (derivedRestrict (j q)) u ∧
      (F.obj (.of M)).FreeAtEdges (v := q) (u ≫ (e q).hom.app (.of M))) :
    F.IsEquivalence := by
  have inst (q) : (derivedRestrict (j q)).functor.IsRightAdjoint := by
    apply isRightAdjoint_of_universal_unit
    rintro ⟨B⟩
    obtain ⟨M, u, h⟩ := extendsDg (j q) B
    exact ⟨.of M, u, fun _ => ⟨fun _ _ => h.ext, h.exists_desc⟩⟩
  let adj (q) := Adjunction.ofIsRightAdjoint (derivedRestrict (j q)).functor

  apply H.test n adj (fun q => (exactCocontinuous_pull (j q)).comm)
    (fun _ _ f => detect f) e
  intro q i
  obtain ⟨M, u, hu, h⟩ := test q i
  let N := (derivedRestrict (j q)).functor.leftAdjoint.obj (DGModule.generators _ i)
  let w := (adj q).unit.app (DGModule.generators _ i)
  have hw : UniversalArrow (derivedRestrict (j q)) (y := N.obj) w :=
    HoAction.universalArrow_unit _ (adj q) _
  let g : Ho.of M ⟶ N := hu.desc w
  have : IsIso g := hu.isIso_desc hw
  have fac : w ≫ (e q).hom.app N =
      (u ≫ (e q).hom.app (.of M)) ≫ (atVertex K X q).map (F.map g) := by
    calc
      _ = (u ≫ (derivedRestrict (j q)).functor.map g) ≫ _ :=
        congrArg (· ≫ _) (hu.fac w).symm
      _ = _ := by rw [_root_.CategoryTheory.Category.assoc, (e q).hom.naturality, ← _root_.CategoryTheory.Category.assoc]; rfl
  change (F.obj N).FreeAtEdges (w ≫ _)
  rw [fac, h.post_iff]
  infer_instance

end SegalRep.HasFreeModules

end

end OAI.CategoryTheory.DG

/-! ## Cartesian cells via free modules -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open Function (Bijective)
open CofiberCalculus

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A} {Y : ModuleDiagram B} {Z : ModuleDiagram D}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : SegalRep K X} {N : SegalRep L Y} {P : SegalRep T Z}

namespace SegalRep.DerivedMap

private def sourceFunctor (c : AlgebraRep.Map a K L) (X : ModuleDiagram A) :
    SegalRep K X ⥤ Ho (ModuleRep (L.res a) X) :=
  inclusion K X ⋙ (ModuleRep.pushCoeff_homotopical X c.verticalMap).lift

private theorem exactSums_sourceFunctor (c : AlgebraRep.Map a K L) (X : ModuleDiagram A) :
    ExactSums (sourceFunctor c X) :=
  (exactSums_inclusion K X).comp (ModuleRep.exactCocontinuous_pushCoeff X c.verticalMap).exactSums

private def targetObj (_c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y) (N : SegalRep L Y) :
    Ho (ModuleRep (L.res a) X) :=
  .of (N.raw.res (L.resCartesian a) u)

private def normal (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : SegalRep K X) (N : SegalRep L Y) :
    SegalRep.DerivedMap c u M N ≃ ((sourceFunctor c X).obj M ⟶ targetObj c u N) :=
  ⟨ModuleRep.DerivedMap.hom, ModuleRep.DerivedMap.mk, fun _ => rfl, fun _ => rfl⟩

private theorem represents_free {t : SegalRep.DerivedMap c u M N} (ht : t.VertexIso)
    (H : HasFreeModules K X) {M' : SegalRep K X} {v : V} {R : DGModule (X.atVertex v)}
    {i : DerivedHom R (M'.raw.atVertex v)} (hi : M'.IsFree i) :
    Bijective (fun f : M' ⟶ M => t.before f.hom) := by
  apply ((hi.universalOver H c u N).of_comp_iff' _).mp
  simpa only [Function.comp_def, derivedMap_atVertex_before, assoc] using
    (bij_post_iso (t.atVertex v) (ht v) (Ho.of R)).comp (hi M)

theorem represents {t : SegalRep.DerivedMap c u M N} (ht : t.VertexIso)
    (H : HasFreeModules K X) : Represents t := by
  intro M'
  apply ((normal c u M' N).bijective.of_comp_iff' _).mp
  exact H.seed.compare H.suspends
    Exact.id Sums.id (exactSums_sourceFunctor c X).exact (exactSums_sourceFunctor c X).sums
    (d := M) (e := targetObj c u N)
    (fun _ f => (t.before f.hom).hom)
    (fun _ _ f g => congrArg ModuleRep.DerivedMap.hom (t.before_comp f.hom g.hom))
    (fun ⟨v, i⟩ => (normal c u _ N).bijective.comp
      (represents_free ht H (H.isFree_unit v (DGModule.generators _ i))))
    M'

theorem compOver_atVertex (r : SegalRep.DerivedMap c u M N) (t : SegalRep.DerivedMap d w N P)
    (v : V) :
    (r.compOver t).atVertex v =
      r.atVertex v ≫ DGModule.derivedRestrict (u.atVertex v) (t.atVertex (j v)) :=
  r.compOver_app t (one v)

private theorem compOver_free {t : SegalRep.DerivedMap d w N P} (ht : t.VertexIso)
    (H : HasFreeModules K X) (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    {v : V} {R : DGModule (X.atVertex v)}
    {i : DerivedHom R (M.raw.atVertex v)} (hi : M.IsFree i) :
    Bijective (fun r : SegalRep.DerivedMap c u M N => r.compOver t) := by
  apply ((hi.universalOver H (c.comp d) (u.comp w) P).of_comp_iff' _).mp
  have := ht (j v)
  have hiso : IsIso (DGModule.derivedRestrict (u.atVertex v) (t.atVertex (j v))) :=
    (DGModule.derivedRestrict (u.atVertex v)).functor.map_isIso _
  simpa only [Function.comp_def, compOver_atVertex, assoc] using
    (bij_post_iso _ hiso (Ho.of R)).comp (hi.universalOver H c u N)

theorem bijective_compOver_post {t : SegalRep.DerivedMap d w N P} (ht : t.VertexIso)
    (H : HasFreeModules K X) (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : SegalRep K X) :
    Bijective (fun r : SegalRep.DerivedMap c u M N => r.compOver t) := by
  apply ((normal (c.comp d) (u.comp w) M P).bijective.of_comp_iff' _).mp
  apply ((normal c u M N).symm.bijective.of_comp_iff _).mp

  exact H.seed.compare H.suspends
    (exactSums_sourceFunctor c X).exact (exactSums_sourceFunctor c X).sums
    (exactSums_sourceFunctor (c.comp d) X).exact (exactSums_sourceFunctor (c.comp d) X).sums
    (d := targetObj c u N) (e := targetObj (c.comp d) (u.comp w) P)
    (fun m r => (((normal c u m N).symm r).compOver t).hom)
    (fun _ m f r => congrArg ModuleRep.DerivedMap.hom
      (((normal c u m N).symm r).compOver_before t f.hom).symm)
    (fun ⟨v, i⟩ => (normal (c.comp d) (u.comp w) _ P).bijective.comp
      ((compOver_free ht H c u (H.isFree_unit v (DGModule.generators _ i))).comp
        (normal c u _ N).symm.bijective))
    M

end SegalRep.DerivedMap

theorem AlgebraRep.Map.Quasi.weakEq_verticalMap (hc : c.Quasi) : WeakEq c.verticalMap :=
  hc

namespace SegalRep
namespace DerivedMap

def asMap (hc : c.Quasi) (p : SegalRep.DerivedMap c u M N) :
    (pushCoeff X hc.weakEq_verticalMap).obj M ⟶ (pull (L.resCartesian a) u).obj N :=
  ⟨p.hom⟩

def pack (hc : c.Quasi) (u : ModuleDiagram.Map a X Y)
    (M : SegalRep K X) (N : SegalRep L Y) :
    SegalRep.DerivedMap c u M N ≃
      ((pushCoeff X hc.weakEq_verticalMap).obj M ⟶ (pull (L.resCartesian a) u).obj N) :=
  ⟨asMap hc, fun f => ⟨f.hom⟩, fun _ => rfl, fun _ => rfl⟩

theorem iso_iff_vertexIso (hc : c.Quasi) (p : SegalRep.DerivedMap c u M N) :
    IsIso (asMap hc p) ↔ p.VertexIso :=
  ⟨fun _ => .of_hom (isIso_hom (asMap hc p)),
   fun h => isIso_of_atVertex _ h⟩

theorem iso_hom (hc : c.Quasi) {p : SegalRep.DerivedMap c u M N} (h : p.VertexIso) :
    IsIso p.hom :=
  have := (iso_iff_vertexIso hc p).mpr h
  isIso_hom (asMap hc p)

theorem bijective_compOver_pre (hc : c.Quasi)
    (hu : u.DenseRestriction) {p : SegalRep.DerivedMap c u M N} (hp : p.VertexIso)
    (d : AlgebraRep.Map b L T) (w : ModuleDiagram.Map b Y Z) (P : SegalRep T Z) :
    Bijective (fun q : SegalRep.DerivedMap d w N P => p.compOver q) :=
  ModuleRep.DerivedMap.bijective_compOver_pre hu p (iso_hom hc hp) d w P.raw

end DerivedMap

namespace NaturalMap

variable {C : Type*} [Category* C] {F : C ⥤ SegalRep K X} {G : C ⥤ SegalRep L Y}

/-- Passages as natural transformations. -/
def asMap (p : NaturalMap c u F G) (hc : c.Quasi) :
    F ⋙ pushCoeff X hc.weakEq_verticalMap ⟶ G ⋙ pull (L.resCartesian a) u where
  app i := DerivedMap.asMap hc (p.cell i)
  naturality _ _ f := congrArg (DerivedMap.asMap hc) (p.natural f).symm

def ofMap (hc : c.Quasi)
    (t : F ⋙ pushCoeff X hc.weakEq_verticalMap ⟶ G ⋙ pull (L.resCartesian a) u) :
    NaturalMap c u F G where
  cell i := (DerivedMap.pack hc u _ _).symm (t.app i)
  natural f := congrArg (DerivedMap.pack hc u _ _).symm (t.naturality f).symm

end NaturalMap
end SegalRep

end

end OAI.CategoryTheory.DG
