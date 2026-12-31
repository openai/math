module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.Away
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # Localization as a limit of basic opens -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Localize

open CategoryTheory NumberTheory.Langlands.AG Space

variable {R : Type} [CommRing R]

structure Idx (S : Submonoid R) where
  x : R
  mem : x ∈ S

variable {S : Submonoid R}

instance : Nonempty (Idx S) := ⟨⟨1,S.one_mem⟩⟩

instance : Preorder (Idx S) where
  le i j := i.x ∣ j.x
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : IsDirectedOrder (Idx S) := by
  constructor
  intro i j
  exact ⟨⟨_,S.mul_mem i.mem j.mem⟩,dvd_mul_right ..,dvd_mul_left ..⟩

abbrev map (i : Idx S) := toAway (A := aff R) i.x

lemma unit {i j : Idx S} (a : i ≤ j) : IsUnit (map j i.x) :=
  isUnit_of_dvd_unit (map_dvd ((map j).hom) a) (isUnit_toAway _)

def system (S : Submonoid R) : InvSystem ℤ (Idx S) where
  obj i := Spec (AwayAlg (A := aff R) i.x)
  map {i j} a := Spec.map (liftAway _ _ (unit a))
  map_refl i := by
    rw [← Spec.map_id]
    refine congrArg Spec.map ((cancel_epi (map i)).mp ?_)
    exact toAway_liftAway ..
  map_trans {i j k} a b := by
    rw [← Spec.map_comp]
    refine congrArg _ ((cancel_epi (map i)).mp ?_)
    simp [map]

abbrev b (i : Idx S) : (system S).obj i ⟶ spec R := Spec.map (map i)

lemma openImm (i : Idx S) : OpenImm (b i) := openImm_toAway _

lemma range (i : Idx S) (x) :
    x ∈ Set.range (ptMap (b i)) ↔ i.x ∉ (ptSpec (aff R) x).asIdeal := by
  change x ∈ Set.range (ptMap (Spec.map (toAway (A := aff R) i.x))) ↔ _
  rw [range_ptMap_Spec_map, range_primeMap_toAway]
  rfl

lemma comm {i j : Idx S} (a : i ≤ j) :
    (system S).map a ≫ b i = b j := by
  exact congrArg Spec.map (toAway_liftAway _ _ (unit a))

variable (T : Type) [CommRing T] [Algebra R T]

private abbrev inc := ofRingMap (A := aff R) (B := aff T) (algebraMap R T)

variable [IsLocalization S T]

lemma unit_inc (i : Idx S) : IsUnit (algebraMap R T i.x) :=
  IsLocalization.map_units T (⟨i.x,i.mem⟩ : S)

def proj (i : Idx S) : spec T ⟶ (system S).obj i :=
  Spec.map (liftAway _ (ofRingMap _) (unit_inc T i))

lemma cone (i : Idx S) : proj T i ≫ b i = sp (algebraMap R T) :=
  congrArg Spec.map (toAway_liftAway _ (inc T) (unit_inc T i))

variable (S) in
lemma lim : (system S).IsAffineLimit (proj T) where
  stage _ := IsAffine.qcqs (.spec _)
  transition _ := affine_spec _
  comm {i j} a := by
    have := (openImm i).mono
    rw [← cancel_mono (b i), Category.assoc, comm, cone, cone]
  lift {A} x h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Idx S))
    let y : aff R ⟶ A := (b i).app (x i)
    have e (j) : (b j).app (x j) = y := by
      obtain ⟨k,a,d⟩ := exists_ge_ge i j
      unfold y
      rw [← h a, ← h d, ← comp_app, ← comp_app, comm, comm]
    have u (s : S) : IsUnit (y.hom.toRingHom s) := by
      rw [← e ⟨s,s.2⟩]
      exact isUnit_comp_toAway (A := aff R) s (x ⟨s,s.2⟩)
    let z : aff T ⟶ A := ofRingMap (IsLocalization.lift u)
    have hz : (sp (algebraMap R T)).app z = y := by
      apply CommAlgCat.hom_ext
      ext r
      exact IsLocalization.lift_eq (S := T) u r
    refine ⟨z, fun j => ?_⟩
    erw [← e j, ← cone T j, comp_app] at hz
    exact (cancel_epi (map j)).mp hz
  uniq {A} x y h := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Idx S))
    have hz : (sp (algebraMap R T)).app x = (sp (algebraMap R T)).app y := by
      rw [← cone T i, comp_app, comp_app, h]
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext S
    exact congrArg (fun z => (CommAlgCat.Hom.hom z).toRingHom) hz

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Localize
