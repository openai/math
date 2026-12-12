import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction

/-!
The counit splits on a generating corner when the complementary objects are orthogonal.
-/

/-!
## Block projection

When an object u generates an orthogonal block detected on right modules, quotient right
modules by all orthogonal objects.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

lemma Bimodule.comp_zero_col (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i k)
    (z : ∀ j, Subsingleton (Q.cohomology j k)) :
    Subsingleton ((P ⊚ Q).cohomology i k) := by
  have n (j) : Morita.LocallyNilpotent (Q.rightEndAction j (C.one k)) :=
    fun _ => ⟨0, (z j).allEq ..⟩
  apply (locallyNilpotent_bar P Q i (C.one k) n).vanishes ((P ⊚ Q).rightEndAction_zero ..)
  intro x y h
  simpa only [Bimodule.rightEndAction, rightAction_one] using h

lemma Cone.bij_inc {X Y : Cochain} (f : Hom X Y) (z : Subsingleton (Cohomology X)) :
    Bijective (Cone.inc f) := by
  apply (quasi_iff_total _).mp
  have hz := (acyclic_iff_subsingleton X).mpr z
  have sub (i) : Subsingleton (X.cx.Cohomology i) := X.cx.subsingleton_cohomology_iff.mpr (hz i)
  intro i
  refine ⟨?_, f.surjective_inclusion_of_injective (fun _ _ _ => (sub _).allEq ..)⟩

  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  obtain ⟨x, rfl⟩ := (f.coneInclusion_ker_eq_range _).mp h
  rw [(sub _).allEq x 0, map_zero]

lemma BimoduleMap.cone_acyclic {P Q : Morita.Bimodule A B} (g : BimoduleMap P Q) (i j) :
    Subsingleton (g.cone.cohomology i j) ↔ Bijective (g.mapCohomology (i := i) (j := j)) :=
  ((acyclic_iff_subsingleton _).symm.trans
    (CochainMap.quasiIso_iff_acyclic_cone (g.app i j)).symm).trans (quasi_iff_total _)

namespace BundledCategory.GeneratesWithOrthogonal
variable {S : BundledCategory} {u : S}

def Orthogonal (a v : S) : Prop :=
  Subsingleton (S.cohomology v a) ∧ Subsingleton (S.cohomology a v)

lemma detect (b : S.GeneratesWithOrthogonal u) {P Q : Morita.RightModule S.underlying}
    (g : BimoduleMap P Q) (gu : Bijective (g.mapCohomology (i := ()) (j := u)))
    (gv : ∀ v, Orthogonal u v → Bijective (g.mapCohomology (i := ()) (j := v))) :
    g.QuasiIso := by
  have H := b g.cone ((g.cone_acyclic _ _).mpr gu)
    (fun v o => (g.cone_acyclic _ _).mpr (gv v o))
  exact g.quasiIso_of_bij (fun _ v => (g.cone_acyclic _ _).mp (H v))

variable (u)

def orthogonalInclusion : {v // Orthogonal u v} → S := Subtype.val

abbrev counit (P : Morita.RightModule S.underlying) :=
  P.returnMap (S.underlying.inclusionFunctor (orthogonalInclusion u))

def proj (P : Morita.RightModule S.underlying) := (counit u P).cone

def eta (P : Morita.RightModule S.underlying) : BimoduleMap P (proj u P) :=
  (counit u P).coneInclusion

lemma eta_bij (P : Morita.RightModule S.underlying) :
    Bijective ((eta u P).mapCohomology (i := ()) (j := u)) :=
  Cone.bij_inc ((counit u P).app () u)
    (Bimodule.comp_zero_col _ (S.underlying.inclusion (orthogonalInclusion u)).bimodule _ u
        (fun j => j.property.2))

lemma proj_vanishes (P : Morita.RightModule S.underlying) (v) (o : Orthogonal u v) :
    Subsingleton ((proj u P).cohomology () v) := by
  let j : {v // Orthogonal u v} := ⟨v, o⟩
  have ff : (S.underlying.inclusion (orthogonalInclusion u)).FullyFaithful := by
    intro a b
    rw [funext (S.underlying.inclusion_apply (orthogonalInclusion u) (i := a) (k := b))]
    exact bijective_id
  exact ((counit u P).cone_acyclic () (orthogonalInclusion u j)).mpr
    ((quasi_iff_total _).mp (P.returnMap_quasi _ ff _ j))

variable {u} {P Q : Morita.RightModule S.underlying} (b : S.GeneratesWithOrthogonal u)
  (g : BimoduleMap P Q)
  (gu : Bijective (g.mapCohomology (i := ()) (j := u)))
  (s : ∀ v, Orthogonal u v → Subsingleton (P.cohomology () v))

include b gu s in
lemma quasi : ((eta u Q).comp g).QuasiIso := by
  apply b.detect
  · rw [funext ((eta u Q).comp_h g (i := ()) (j := u))]
    exact (eta_bij u Q).comp gu
  · intro v o
    exact ⟨fun _ _ _ => (s v o).allEq .., fun _ => ⟨0, (proj_vanishes u Q v o).allEq ..⟩⟩

def projectBack : DerivedMap Q P :=
  (eta u Q).toZigzag.trans (.backward _ (b.quasi g gu s))

lemma projectBack_h {v} (x : P.cohomology () v) :
    (b.projectBack g gu s).cohomMap (g.mapCohomology x) = x := by
  rw [projectBack, Zigzag.trans_cohomMap, BimoduleMap.toZigzag_h, Zigzag.backward_cohomMap,
      ←BimoduleMap.comp_h, CohomologyMap.inv_apply]

end BundledCategory.GeneratesWithOrthogonal

/-! ## Splitting after fully faithful extension -/

namespace BundledCategory.GeneratesWithOrthogonal

variable {S : BundledCategory} {f : I → S} {F : Morita.QuasiFunctor A S.underlying f}
  (r : RightAdjoint F)

lemma append_bij (ff : F.FullyFaithful) {P Q : Morita.RightModule A} (g : BimoduleMap P Q) (i)
    (gi : Bijective (g.mapCohomology (i := ()) (j := i))) :
    Bijective ((g.append F.bimodule).mapCohomology (i := ()) (j := f i)) := by
  apply (Bijective.of_comp_iff _ ((ff.corep i).barPairing_bij P ())).mp
  simp only [Function.comp_def, g.append_barPairing]
  exact ((ff.corep i).barPairing_bij Q ()).comp gi

variable (ff : F.FullyFaithful)

include ff in
lemma start_bij (P : Morita.RightModule A) (k i) :
    Bijective ((r.insertUnitRight P).cohomMap (i := k) (j := i)) := by
  rw [funext (r.insertUnitRight_h (P := P) (k := k) (i := i))]
  exact (r.enter_bij (P ⊚ F.bimodule) k i).comp ((ff.corep i).barPairing_bij P k)

def start (P : Morita.RightModule A) : DerivedEquivalence P ((P ⊚ F.bimodule) ⊚ r.bimodule) :=
  (r.insertUnitRight P).upgrade (start_bij r ff P)

lemma start_h (P : Morita.RightModule A) (i) (x : P.cohomology () i) :
    (start r ff P).cohomMap x = (x ⋈ F.mark i) ⋈ r.generator i := by
  rw [start, Zigzag.upgrade_cohomMap, r.insertUnitRight_h]

variable {P Q : Morita.RightModule A} {i : I} (b : S.GeneratesWithOrthogonal (f i))
    (g : BimoduleMap P Q) (gi : Bijective (g.mapCohomology (i := ()) (j := i)))
    (s : ∀ v, Orthogonal (f i) v → Subsingleton ((P ⊚ F.bimodule).cohomology () v))

def pullBack : DerivedMap Q P :=
  (start r ff Q).toDerivedMap.trans <|
    ((b.projectBack (g.append F.bimodule) (append_bij ff g i gi) s).append r.bimodule).trans
      (start r ff P).symm.toDerivedMap

lemma pullBack_h (j) (x : P.cohomology () j) :
    (b.pullBack r ff g gi s).cohomMap (g.mapCohomology x) = x := by
  rw [pullBack, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, start_h, Zigzag.trans_cohomMap,
      Zigzag.append_barPairing,
    ←g.append_barPairing, b.projectBack_h, Zigzag.toDerivedMap_cohomMap, ←start_h r ff, Zigzag.symm_apply]

end BundledCategory.GeneratesWithOrthogonal

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace BlockInduction

variable {I : Type} {A : Morita.IndexedCategory I} (h : Morita.PerfectHull A) (i : I)
  (P : Morita.PointedRightModule A i)

abbrev corner : Unit → I := fun _ => i

abbrev induced := (Morita.atEndRight P).comp ((A.inclusion (corner i)).pointedAt ())

lemma vanishes_on_orthogonal (v) (o : Morita.BundledCategory.GeneratesWithOrthogonal.Orthogonal
      (h.includeObj i) v) :
    Subsingleton (((induced i P).bimodule ⊚ h.inclusion.bimodule).cohomology () v) := by
  let G := (A.inclusion (corner i)).compose h.inclusion
  have z (j) : Subsingleton (G.bimodule.cohomology j v) := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := (G.universal j v).surjective x
    obtain ⟨b, rfl⟩ := (G.universal j v).surjective y
    rw [o.1.allEq a b]
  have e :=
    Morita.barAssociator (Morita.atEndRight P).bimodule (A.inclusion (corner i)).bimodule
      h.inclusion.bimodule
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := (e.bijective () v).surjective x
  obtain ⟨b, rfl⟩ := (e.bijective () v).surjective y
  rw [(Morita.Bimodule.comp_zero_col (Morita.atEndRight P).bimodule G.bimodule () v z).allEq a b]

def counit : Morita.BimoduleMap (induced i P).bimodule P.bimodule :=
  P.bimodule.returnMap (A.inclusionFunctor (corner i))

lemma bijective_counit_at_corner :
    Function.Bijective ((counit i P).mapCohomology (i := ()) (j := i)) := by
  have ff : (A.inclusion (corner i)).FullyFaithful := by
    intro a b
    rw [funext (A.inclusion_apply (corner i) (i := a) (k := b))]
    exact Function.bijective_id
  exact (quasi_iff_total _).mp (P.bimodule.returnMap_quasi _ ff () ())

def sectionOfCounit (b : h.category.GeneratesWithOrthogonal (h.includeObj i)) :
    Morita.PointedMap P (induced i P) where
  map := b.pullBack h.inclusion.rightAdjointData h.fullyFaithful (counit i P) (bijective_counit_at_corner i P) (vanishes_on_orthogonal h i P)
  map_point := by
    have m : (counit i P).mapCohomology (induced i P).point = P.point :=
      P.bimodule.returnMap_barPairing (A.inclusionFunctor (corner i)) (j := ()) (Morita.atEndRight P).point
    rw [←m, b.pullBack_h]

end BlockInduction

def blockSplitting : Morita.BlockRestriction where
  toExtension h i b P := BlockInduction.sectionOfCounit h i P b

end

end OAI.CategoryTheory.BigradedDG
