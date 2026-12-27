module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatMore

/-!
# Inertia and unramified quotients in extensions of local fields

The degree homomorphism (`localDegreeMap`) scales by the residue degree
(`localDeg`) upon restriction along a prolongation. On the inertia side this
corresponds to the ramification index (`localRam`); it is `1` iff
every element of inertia in the base absolute Galois group comes from upstairs
(`localInertia_le_iff`).

There is no need to assume finite dimensionality explicitly; it is automatic
(`LocalFld.finiteDimensional`). Instances in the `LocalNorm` scope include
local field structures on finite intermediate fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open scoped LocalNorm LocalIntAlgebra
open IsLocalRing

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
  (E : Type*) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]

lemma LocalFld.finiteDimensional : FiniteDimensional F E :=
  .of_locallyCompactSpace F

namespace LocalNorm
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L]
  [NormedAlgebra K L] (S : IntermediateField K L)

scoped instance : NontriviallyNormedField S where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨_, (norm_algebraMap' S x).symm ▸ hx⟩

scoped instance [LocalFld K] [IsUltrametricDist L] [FiniteDimensional K S] :
    LocalFld S where
  toProperSpace := FiniteDimensional.proper K S
  toCharZero := charZero_of_injective_algebraMap (algebraMap K S).injective

scoped instance : NormedAlgebra S L where
  norm_smul_le x y := (norm_mul (x : L) y).le

end LocalNorm

/-- Residue field degree. Automatically positive. -/
def localDeg : ℕ := Module.finrank (LocalRes F) (LocalRes E)

lemma localDeg_pos : 0 < localDeg F E := by
  unfold localDeg
  exact Module.finrank_pos

instance : NeZero (localDeg F E) := ⟨(localDeg_pos F E).ne'⟩

lemma card_localRes_eq_pow :
    Nat.card (LocalRes E) = Nat.card (LocalRes F) ^ localDeg F E := by
  let := Fintype.ofFinite (LocalRes F)
  let := Fintype.ofFinite (LocalRes E)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

lemma localDeg_eq_iff (n : ℕ) :
    localDeg F E = n ↔ Nat.card (LocalRes E) = Nat.card (LocalRes F) ^ n := by
  rw [card_localRes_eq_pow F E]
  exact (pow_right_strictMono₀ Finite.one_lt_card).injective.eq_iff.symm

lemma localDeg_mul (L : Type*) [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra F L] [NormedAlgebra E L] :
    localDeg F L = localDeg F E * localDeg E L := by
  rw [localDeg_eq_iff, card_localRes_eq_pow E L, card_localRes_eq_pow F E, pow_mul]

/-! ### Description of degree modulo inertia -/

lemma localDegreeMap_eq_iff (σ τ : GalAbs F) :
    localDegreeMap F σ = localDegreeMap F τ ↔
      ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 → ‖σ x - τ x‖ < 1 := by
  rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul,
    localDegreeMap_eq_one_iff]
  apply forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← τ.norm_apply, map_sub, AlgEquiv.mul_apply]
  simp

lemma localFrob_pow_spec (n : ℕ) (x : AlgebraicClosure F) (hx : ‖x‖ ≤ 1) :
    ‖(localFrob F ^ n) x - x ^ (Nat.card (LocalRes F) ^ n)‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := x ^ (Nat.card (LocalRes F) ^ n)
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ, pow_mul,
      ← sub_add_sub_cancel _ (localFrob F y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [← map_sub, GalAbs.norm_apply]
      exact ih
    · apply localFrob_spec F y
      exact (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) hx)

lemma localDegreeMap_eq_pow_iff (σ : GalAbs F) (n : ℕ) :
    localDegreeMap F σ = ZHat.gen ^ n ↔
      ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 →
        ‖σ x - x ^ (Nat.card (LocalRes F) ^ n)‖ < 1 := by
  rw [← localDegreeMap_frob F, ← map_pow, localDegreeMap_eq_iff]
  apply forall_congr' fun x => forall_congr' fun hx => ?_
  have h := localFrob_pow_spec F n x hx
  rw [← dist_eq_norm] at h
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact ⟨fun hx => (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt hx h),
    fun hx => (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt
      (max_lt hx ((dist_comm _ _).trans_lt h))⟩

/-! ### Compatibility with restriction of Galois elements -/

variable {F E}
variable (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

lemma norm_prolong (x : AlgebraicClosure F) : ‖i x‖ = ‖x‖ := by
  let : NormedAlgebra F (AlgebraicClosure E) :=
    { (inferInstance : Algebra F (AlgebraicClosure E)) with
      norm_smul_le := by
        intro r x
        rw [Algebra.smul_def, norm_mul,
          IsScalarTower.algebraMap_apply F E (AlgebraicClosure E),
          norm_algebraMap' _ (algebraMap F E r), norm_algebraMap' _ r] }
  exact norm_algHom i x

lemma restrict_mem_localInertia (σ : GalAbs E) :
    GalAbs.restrict i σ ∈ localInertia F ↔ σ ∈ localInertia E := by
  have := LocalFld.finiteDimensional F E
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := GalAbs.lift_surjective i y
    rw [← GalAbs.restrict_apply, ← map_sub, norm_prolong]
    exact h _ ((norm_prolong i _).symm.trans_le hy)
  · intro h x hx
    rw [← norm_prolong i, map_sub, GalAbs.restrict_apply]
    exact h _ ((norm_prolong i _).trans_le hx)

lemma comap_localInertia :
    (localInertia F).comap (GalAbs.restrict i).toMonoidHom = localInertia E :=
  Subgroup.ext (restrict_mem_localInertia i)

lemma localDegreeMap_restrict (σ : GalAbs E) :
    localDegreeMap F (GalAbs.restrict i σ) =
      localDegreeMap E σ ^ localDeg F E := by
  induction σ using GalAbs.local_induction with
  | inertia σ h =>
    rw [localDegreeMap_eq_one_iff.mpr h, one_pow, localDegreeMap_eq_one_iff,
      restrict_mem_localInertia]
    exact h
  | frob =>
    rw [localDegreeMap_frob, localDegreeMap_eq_pow_iff]
    intro x hx
    rw [← norm_prolong i, map_sub, GalAbs.restrict_apply,
      map_pow, ← card_localRes_eq_pow]
    exact localFrob_spec E _ ((norm_prolong i _).trans_le hx)
  | mul σ τ hσ hτ =>
    rw [map_mul, map_mul, hσ, hτ, map_mul, mul_pow]
  | closed =>
    exact isClosed_eq
      ((localDegreeMap F).continuous.comp (GalAbs.restrict i).continuous)
      ((localDegreeMap E).continuous.pow _)

lemma evalMul_eq_one_iff (n : ℕ+) (x : Multiplicative ZHat) :
    ZHat.evalMul n x = 1 ↔ ∃ y : Multiplicative ZHat, x = y ^ n.val := by
  change ZHat.eval n x.toAdd = 0 ↔ ∃ y : ZHat, x.toAdd = n.val • y
  simp only [ZHat.eval_eq_zero_iff, dvd_def, nsmul_eq_mul]

lemma localDegreeMap_image_restrict :
    (GalAbs.restrict i).range.map (localDegreeMap F).toMonoidHom =
      (ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))).ker := by
  ext x
  refine Iff.trans ?_ (evalMul_eq_one_iff _ _).symm
  constructor
  · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
    exact ⟨_, localDegreeMap_restrict i σ⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨σ,rfl⟩ := localDegreeMap_surjective E y
    exact ⟨_,⟨σ,rfl⟩,localDegreeMap_restrict i σ⟩

lemma range_restrict_sup_localInertia :
    (GalAbs.restrict i).range ⊔ localInertia F =
      (ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))).ker.comap
        (localDegreeMap F).toMonoidHom := by
  rw [← localDegreeMap_image_restrict i, Subgroup.comap_map_eq]
  rw [← ker_localDegreeMap]

lemma index_evalMul_ker (n : ℕ+) : (ZHat.evalMul n).ker.index = n := by
  rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (ZHat.evalMul n).toMonoidHom (ZHat.eval_surjective n)).toEquiv]
  change Nat.card (ZMod n) = _
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma index_range_restrict_sup_localInertia :
    ((GalAbs.restrict i).range ⊔ localInertia F).index = localDeg F E := by
  rw [range_restrict_sup_localInertia, Subgroup.index_comap_of_surjective]
  · exact index_evalMul_ker _
  · exact localDegreeMap_surjective F

lemma relIndex_mul_localDeg :
    (GalAbs.restrict i).range.relIndex ((GalAbs.restrict i).range ⊔ localInertia F) *
      localDeg F E = Module.finrank F E := by
  have := LocalFld.finiteDimensional F E
  rw [← index_range_restrict_sup_localInertia i,
    Subgroup.relIndex_mul_index le_sup_left,
    GalAbs.index_range_restrict]

variable (F E)

/-- Ramification index (extension degree divided by residue degree). -/
def localRam : ℕ := Module.finrank F E / localDeg F E

lemma localRam_mul_localDeg :
    localRam F E * localDeg F E = Module.finrank F E :=
  Nat.div_mul_cancel ⟨_, (mul_comm .. |>.trans
    (relIndex_mul_localDeg (GalAbs.lift F E))).symm⟩

lemma localRam_pos : 0 < localRam F E := by
  have := LocalFld.finiteDimensional F E
  have : 0 < Module.finrank F E := Module.finrank_pos
  rw [← localRam_mul_localDeg] at this
  exact Nat.pos_of_mul_pos_right this

instance : NeZero (localRam F E) := ⟨(localRam_pos F E).ne'⟩

lemma localRam_eq_iff (n : ℕ) :
    localRam F E = n ↔ Module.finrank F E = n * localDeg F E := by
  rw [← localRam_mul_localDeg, mul_left_inj' (NeZero.ne (localDeg F E))]

lemma localRam_mul (L : Type*) [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L] :
    localRam F L = localRam F E * localRam E L := by
  rw [localRam_eq_iff, localDeg_mul F E L, mul_mul_mul_comm,
    localRam_mul_localDeg, localRam_mul_localDeg, Module.finrank_mul_finrank]

variable {F E}

lemma relIndex_range_restrict :
    (GalAbs.restrict i).range.relIndex ((GalAbs.restrict i).range ⊔ localInertia F) =
      localRam F E :=
  ((localRam_eq_iff F E _).mpr (relIndex_mul_localDeg i).symm).symm

lemma localInertia_le_iff :
    localInertia F ≤ (GalAbs.restrict i).range ↔ localRam F E = 1 := by
  rw [← relIndex_range_restrict i, Subgroup.relIndex_eq_one,
    sup_le_iff, and_iff_right le_rfl]

lemma range_restrict_of_unramified (h : localRam F E = 1) :
    (GalAbs.restrict i).range =
      (ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))).ker.comap
        (localDegreeMap F).toMonoidHom := by
  rw [← range_restrict_sup_localInertia i,
    sup_of_le_left ((localInertia_le_iff i).mpr h)]

lemma mem_range_restrict_sup_localInertia (σ : GalAbs F) :
    σ ∈ (GalAbs.restrict i).range ⊔ localInertia F ↔
      ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))
        (localDegreeMap F σ) = 1 := by
  rw [range_restrict_sup_localInertia]
  rfl

variable (F) in
lemma evalMul_localDegreeMap_frob_pow (n : ℕ+) (k : ℕ) :
    (ZHat.evalMul n (localDegreeMap F (localFrob F ^ k))).toAdd = k := by
  rw [map_pow, localDegreeMap_frob]
  change ZHat.eval n (k • (1 : ZHat)) = _
  simp

lemma bijective_coset_frob :
    Function.Bijective (fun k : Fin (localDeg F E) =>
      (↑(localFrob F ^ k.val) : GalAbs F ⧸
        ((GalAbs.restrict i).range ⊔ localInertia F : Subgroup _))) := by
  let n : ℕ+ := (localDeg F E).toPNat (localDeg_pos F E)
  constructor
  · intro k l h
    dsimp only at h
    rw [QuotientGroup.eq, mem_range_restrict_sup_localInertia,
      map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h
    have h' := congrArg Multiplicative.toAdd h
    rw [evalMul_localDegreeMap_frob_pow, evalMul_localDegreeMap_frob_pow] at h'
    change (↑k.val : ZMod (localDeg F E)) = ↑l.val at h'
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at h'
    exact Fin.ext h'
  · rintro ⟨σ⟩
    let x := (ZHat.evalMul n (localDegreeMap F σ)).toAdd
    refine ⟨⟨x.val,x.val_lt⟩, QuotientGroup.eq.mpr ?_⟩
    rw [mem_range_restrict_sup_localInertia,
      map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one]
    exact Multiplicative.toAdd.injective
      ((evalMul_localDegreeMap_frob_pow F n x.val).trans (ZMod.natCast_zmod_val x))

lemma bijective_coset_frob_of_unramified (h : localRam F E = 1) :
    Function.Bijective (fun k : Fin (localDeg F E) =>
      (↑(localFrob F ^ k.val) : GalAbs F ⧸ (GalAbs.restrict i).range)) := by
  rw [← sup_of_le_left ((localInertia_le_iff i).mpr h)]
  exact bijective_coset_frob i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
