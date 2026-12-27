module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# The valuation ring of a nonarchimedean normed field

Basic API for `LocalInt` and `LocalRes` (see `FieldBasic.lean`).
`LocalInt ℚ_[p]` is definitionally (default transparency) `ℤ_[p]`.

For a normed algebra `F → E`, use `letI := LocalInt.alg F E`
for the integer algebra; the residue algebra can then also be inferred.
Alternatively `open scoped BSD.LocalIntAlgebra` provides the integer
instance on demand. See also `LocalInt.scalarTower`.

Beware the usual diamond for residue algebras specializing to a trivial
field extension: even if the integer algebra is definitionally
`Algebra.id`, the induced residue algebra need not be.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Topology IsLocalRing

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

namespace LocalInt

lemma norm_coe (x : LocalInt F) : ‖(x : F)‖ = ‖x‖ := rfl

lemma norm_le_one (x : LocalInt F) : ‖x‖ ≤ 1 := x.property

lemma dvd_iff {x y : LocalInt F} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one
  · intro h
    by_cases hx : x = 0
    · simpa [hx] using h
    have hx' : (x : F) ≠ 0 := fun H => hx (Subtype.ext H)
    have hz : ‖(y : F) / x‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hx')).mpr h
    exact ⟨⟨_,hz⟩,Subtype.ext (mul_div_cancel₀ _ hx').symm⟩

lemma isUnit_iff {x : LocalInt F} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one]
  exact ⟨le_antisymm x.norm_le_one, Eq.ge⟩

lemma mem_maximalIdeal_iff {x : LocalInt F} :
    x ∈ maximalIdeal (LocalInt F) ↔ ‖x‖ < 1 := by
  change ¬ IsUnit x ↔ _
  rw [isUnit_iff]
  exact ⟨lt_of_le_of_ne x.norm_le_one, ne_of_lt⟩

lemma residue_eq_zero {x : LocalInt F} : residue _ x = 0 ↔ ‖x‖ < 1 :=
  (residue_eq_zero_iff _).trans mem_maximalIdeal_iff

lemma residue_eq {x y : LocalInt F} : residue _ x = residue _ y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero]

variable (F)

lemma set_eq_closedBall : (localSubring F : Set F) = Metric.closedBall 0 1 := by
  ext
  rw [Metric.mem_closedBall, dist_zero_right]
  rfl

lemma isOpen : IsOpen (localSubring F : Set F) := by
  rw [set_eq_closedBall]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

lemma isOpenEmbedding_coe : IsOpenEmbedding (fun x : LocalInt F => (x : F)) :=
  (isOpen F).isOpenEmbedding_subtypeVal

lemma isClosed : IsClosed (localSubring F : Set F) := by
  rw [set_eq_closedBall]
  exact Metric.isClosed_closedBall

instance [CompleteSpace F] : CompleteSpace (LocalInt F) :=
  (isClosed F).completeSpace_coe

instance [ProperSpace F] : CompactSpace (LocalInt F) :=
  have : IsCompact (localSubring F : Set F) := by
    rw [set_eq_closedBall]
    exact isCompact_closedBall _ _
  isCompact_iff_compactSpace.mp this

lemma isLocallyConstant_residue : IsLocallyConstant (residue (LocalInt F)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_⟩
  intro y hy
  rw [residue_eq, ← dist_eq_norm]
  exact hy

instance [ProperSpace F] : Finite (LocalRes F) := by
  have h := (isLocallyConstant_residue F).range_finite
  rw [Set.range_eq_univ.mpr residue_surjective, Set.finite_univ_iff] at h
  exact h

variable {F}

lemma isOpen_ideal {I : Ideal (LocalInt F)} (hI : I ≠ ⊥) : IsOpen (I : Set (LocalInt F)) := by
  obtain ⟨x,hx,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  refine Metric.mem_nhds_iff.mpr ⟨‖x‖, norm_pos_iff.mpr h, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact I.mem_of_dvd (dvd_iff.mpr hy.le) hx

lemma isClosed_ideal (I : Ideal (LocalInt F)) : IsClosed (I : Set (LocalInt F)) := by
  by_cases hI : I = ⊥
  · rw [hI]
    exact isClosed_singleton
  exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal hI)

lemma finite_quotient [ProperSpace F] {I : Ideal (LocalInt F)} (hI : I ≠ ⊥) :
    Finite (LocalInt F ⧸ I) := by
  change Finite (LocalInt F ⧸ I.toAddSubgroup)
  have : DiscreteTopology (LocalInt F ⧸ I.toAddSubgroup) :=
    QuotientAddGroup.discreteTopology_iff.mpr (isOpen_ideal hI)
  exact finite_of_compact_of_discrete

end LocalInt

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

section Map
variable (f : F →+* E) (hf : ∀ x, ‖f x‖ = ‖x‖)

/-- The ring map induced on integers. -/
@[instance_reducible]
def LocalInt.map : LocalInt F →+* LocalInt E where
  toFun x := ⟨f x, (hf x).trans_le x.norm_le_one⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := Subtype.ext (map_one f)
  map_add' x y := Subtype.ext (map_add f (x : F) (y : F))
  map_mul' x y := Subtype.ext (map_mul f (x : F) (y : F))

lemma LocalInt.coe_map (x) : (LocalInt.map f hf x : E) = f x := rfl

lemma LocalInt.isometry_map : Isometry (LocalInt.map f hf) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x)

instance : IsLocalHom (LocalInt.map f hf) where
  map_nonunit x h :=
    LocalInt.isUnit_iff.mpr ((hf x).symm.trans (LocalInt.isUnit_iff.mp h))

/-- The ring map induced on residue fields. -/
def LocalRes.map : LocalRes F →+* LocalRes E :=
  ResidueField.map (LocalInt.map f hf)

lemma LocalRes.map_residue (x : LocalInt F) :
    LocalRes.map f hf (residue _ x) = residue _ (LocalInt.map f hf x) := rfl

end Map

variable [NormedAlgebra F E]

variable (F E) in
/-- The algebra structure on integers. -/
@[instance_reducible]
def LocalInt.alg : Algebra (LocalInt F) (LocalInt E) where
  smul x y := ⟨(x : F) • (y : E), by
    change ‖(x : F) • (y : E)‖ ≤ 1
    exact (norm_smul_le _ _).trans (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one) y.norm_le_one)⟩
  algebraMap := LocalInt.map (algebraMap F E) (norm_algebraMap' E)
  commutes' x y := mul_comm _ _
  smul_def' x y := Subtype.ext (Algebra.smul_def (x : F) (y : E))

namespace LocalIntAlgebra
attribute [scoped instance 100] LocalInt.alg
end LocalIntAlgebra

open scoped LocalIntAlgebra

variable (F E)

/-- Allows inferring the map on residue fields. -/
instance : IsLocalHom (algebraMap (LocalInt F) (LocalInt E)) :=
  inferInstanceAs (IsLocalHom (LocalInt.map (algebraMap F E) (norm_algebraMap' E)))

lemma LocalInt.coe_algebraMap (x : LocalInt F) :
    (algebraMap (LocalInt F) (LocalInt E) x : E) = algebraMap F E x := rfl

lemma LocalInt.scalarTower :
    IsScalarTower (LocalInt F) (LocalInt E) E :=
  .of_algebraMap_eq (fun _ => rfl)

lemma LocalInt.isometry_algebraMap :
    Isometry (algebraMap (LocalInt F) (LocalInt E)) :=
  LocalInt.isometry_map (algebraMap F E) (norm_algebraMap' E)

lemma LocalRes.map_algebraMap :
    LocalRes.map (algebraMap F E) (norm_algebraMap' E) =
      algebraMap (LocalRes F) (LocalRes E) := by
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  rfl

variable (L : Type*) [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L]

lemma LocalInt.scalarTower_trans :
    IsScalarTower (LocalInt F) (LocalInt E) (LocalInt L) :=
  .of_algebraMap_eq (fun x => Subtype.ext (IsScalarTower.algebraMap_apply F E L x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
