module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of unity and the Kummer sequence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function Topology

variable (K : Type) [Field K]

variable {L : Type} [Field L]

open IntermediateField in
lemma eventually_gal_fixed (x : AlgebraicClosure K) :
    ∀ᶠ g in 𝓝 (1 : GalAbs K), g x = x := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  filter_upwards [K⟮x⟯.fixingSubgroup_isOpen.mem_nhds K⟮x⟯.fixingSubgroup.one_mem] with g hg
  exact (mem_fixingSubgroup_iff K⟮x⟯ _).mp hg x (mem_adjoin_simple_self K x)

/-- The multiplicative group of the algebraic closure, with discrete topology. -/
def unitsRep : CRep ℤ (GalAbs K) :=
  CRep.discrete (W := Additive (AlgebraicClosure K)ˣ) {
    toFun g :=
      (MonoidHom.toAdditive (Units.map g.toAlgHom.toRingHom.toMonoidHom)).toIntLinearMap
    map_one' := LinearMap.ext fun _ => Units.ext rfl
    map_mul' _ _ := LinearMap.ext fun _ => Units.ext rfl
  } fun x => (eventually_gal_fixed K x.toMul.val).mono fun _ hx => Units.ext hx

namespace unitsRep

instance : DiscreteTopology (unitsRep K) := ⟨rfl⟩

variable {K}

def equiv : unitsRep K ≃+ Additive (AlgebraicClosure K)ˣ :=
  AddEquiv.refl _

def val (x : unitsRep K) : AlgebraicClosure K :=
  (equiv x).toMul.val

lemma ext {x y : unitsRep K} (h : val x = val y) : x = y :=
  Units.ext h

lemma val_injective : Injective (val (K := K)) := fun _ _ => ext

def mk (x : AlgebraicClosure K) (hx : x ≠ 0) : unitsRep K :=
  equiv.symm (Additive.ofMul (Units.mk0 x hx))

@[simp] lemma val_mk (x : AlgebraicClosure K) (hx : x ≠ 0) : val (mk x hx) = x := rfl

lemma val_equiv_symm (x : Additive (AlgebraicClosure K)ˣ) :
    val (equiv.symm x) = x.toMul.val := rfl

@[simp] lemma val_zero : val (0 : unitsRep K) = 1 := rfl
@[simp] lemma val_add (x y : unitsRep K) : val (x+y) = val x * val y := rfl
@[simp] lemma val_neg (x : unitsRep K) : val (-x) = (val x)⁻¹ := Units.val_inv_eq_inv_val _
@[simp] lemma val_sub (x y : unitsRep K) : val (x-y) = val x / val y :=
  Units.val_div_eq_div_val ..
@[simp] lemma val_nsmul (x : unitsRep K) (n : ℕ) : val (n • x) = val x ^ n :=
  Units.val_pow_eq_pow_val ..
@[simp] lemma val_ne_zero (x : unitsRep K) : val x ≠ 0 := (equiv x).toMul.ne_zero

@[simp] lemma val_ρ (g : GalAbs K) (x : unitsRep K) :
    val ((unitsRep K).ρ g x) = g (val x) := rfl

/-- K-rational elements. -/
def includeBase : Additive Kˣ →+ unitsRep K :=
  MonoidHom.toAdditive (β := (AlgebraicClosure K)ˣ) <| Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom

@[simp] lemma val_includeBase (x : Additive Kˣ) :
    val (includeBase x) = algebraMap K (AlgebraicClosure K) x.toMul.val := rfl

lemma includeBase_injective : Injective (includeBase (K := K)) := by
  intro x y h
  have k := congrArg val h
  rw [val_includeBase, val_includeBase] at k
  exact Additive.toMul.injective <| Units.ext ((algebraMap _ _).injective k)

lemma fixed_includeBase (x : Additive Kˣ) (g : GalAbs K) :
    (unitsRep K).ρ g (includeBase x) = includeBase x := by
  apply ext
  rw [val_ρ, val_includeBase, g.commutes]

lemma mem_range_includeBase [PerfectField K] (x : unitsRep K) :
    x ∈ Set.range includeBase ↔ ∀ g, (unitsRep K).ρ g x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact fixed_includeBase y
  intro h
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (k := K) (val x)).mpr (fun g => congrArg val (h g)))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact val_ne_zero x (hy.symm.trans (map_zero _))
  exact ⟨Additive.ofMul (Units.mk0 y hy0), ext hy⟩

/-- Action by a field embedding on units. -/
def map (j : AlgebraicClosure K →+* AlgebraicClosure L) :
    unitsRep K →+ unitsRep L :=
  MonoidHom.toAdditive (α := (AlgebraicClosure K)ˣ) (β := (AlgebraicClosure L)ˣ)
    (Units.map j.toMonoidHom)

@[simp] lemma val_map (j : AlgebraicClosure K →+* AlgebraicClosure L) (x : unitsRep K) :
    val (map j x) = j (val x) := rfl

variable [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

def along : (unitsRep K).res (GalAbs.restrict i) ⟶ unitsRep L :=
  CRep.Hom.ofAdd (map i.toRingHom)
    (fun g x => ext (GalAbs.restrict_apply i g (val x))) continuous_of_discreteTopology

@[simp] lemma val_along (x : unitsRep K) :
    val (along i x) = i (val x) := rfl

lemma along_includeBase (x : Additive Kˣ) :
    along i (includeBase x) = includeBase
      ((MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)) x) := by
  apply ext
  rw [val_along, val_includeBase, val_includeBase, i.commutes,
    IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  rfl

lemma along_injective : Injective (along i) :=
  fun _ _ h => ext (i.injective (congrArg val h))

instance [Algebra.IsAlgebraic K L] : IsIso (along i) := by
  refine (along i).isIso_of_bijective_discrete ⟨along_injective i, fun y => ?_⟩
  obtain ⟨x,hx⟩ := GalAbs.lift_surjective i (val y)
  have h0 : x ≠ 0 := by
    rintro rfl
    exact val_ne_zero y (hx.symm.trans (map_zero _))
  exact ⟨mk x h0, ext hx⟩

end unitsRep

variable (n : ℕ)

def muMap {A B : Type} [Field A] [Field B] (j : A →+* B) :
    rootsOfUnity n A →* rootsOfUnity n B :=
  ((Units.map j.toMonoidHom).domRestrict (rootsOfUnity n A)).codRestrict _ (fun x =>
    show Units.map j.toMonoidHom x.val ^ n = 1 by
      rw [← map_pow, show x.val ^ n = 1 from x.property, map_one])

/-- Roots of unity of order dividing n, written additively. -/
def muRep : CRep ℤ (GalAbs K) :=
  CRep.discrete (W := Additive (rootsOfUnity n (AlgebraicClosure K))) {
    toFun g :=
      (MonoidHom.toAdditive (muMap n g.toAlgHom.toRingHom)).toIntLinearMap
    map_one' := LinearMap.ext fun _ => Subtype.ext (Units.ext rfl)
    map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (Units.ext rfl)
  } fun x => (eventually_gal_fixed K x.toMul.val.val).mono fun _ hx =>
    Subtype.ext (Units.ext hx)

namespace muRep

instance : DiscreteTopology (muRep K n) := ⟨rfl⟩

def equiv : muRep K n ≃+ Additive (rootsOfUnity n (AlgebraicClosure K)) :=
  AddEquiv.refl _

/-- Inclusion into the multiplicative group of the algebraic closure. -/
def toUnits : muRep K n ⟶ unitsRep K :=
  CRep.Hom.ofAdd
    (((unitsRep.equiv).symm.toAddMonoidHom.comp
      (MonoidHom.toAdditive (rootsOfUnity n (AlgebraicClosure K)).subtype)).comp
        (equiv K n).toAddMonoidHom)
    (fun _ _ => rfl) continuous_of_discreteTopology

lemma toUnits_injective : Injective (toUnits K n) := fun _ _ => Subtype.ext

instance [NeZero n] : Finite (muRep K n) :=
  inferInstanceAs (Finite (Additive (rootsOfUnity n (AlgebraicClosure K))))

instance [NeZero n] : IsAddCyclic (muRep K n) :=
  inferInstanceAs (IsAddCyclic (Additive (rootsOfUnity n (AlgebraicClosure K))))

lemma card [CharZero K] [NeZero n] : Nat.card (muRep K n) = n :=
  (Nat.card_congr ((equiv K n).toEquiv.trans Additive.toMul)).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)

lemma killedBy : KilledBy n (muRep K n) :=
  fun x => Subtype.ext ((equiv K n x).toMul.property)

variable {K n}

def val (x : muRep K n) : AlgebraicClosure K :=
  unitsRep.val (toUnits K n x)

lemma val_injective : Injective (val (K := K) (n := n)) :=
  unitsRep.val_injective.comp (toUnits_injective K n)

lemma ext {x y : muRep K n} (h : val x = val y) : x = y := val_injective h

def mk [NeZero n] (x : AlgebraicClosure K) (hx : x ^ n = 1) : muRep K n :=
  (equiv K n).symm (Additive.ofMul (rootsOfUnity.mkOfPowEq x hx))

@[simp] lemma val_mk [NeZero n] (x : AlgebraicClosure K) (hx : x ^ n = 1) :
    val (mk x hx) = x := rfl

@[simp] lemma val_toUnits (x : muRep K n) : unitsRep.val (toUnits K n x) = val x := rfl

@[simp] lemma val_zero : val (0 : muRep K n) = 1 := rfl
@[simp] lemma val_add (x y : muRep K n) : val (x+y) = val x * val y := rfl
@[simp] lemma val_neg (x : muRep K n) : val (-x) = (val x)⁻¹ :=
  unitsRep.val_neg (toUnits K n x)
@[simp] lemma val_sub (x y : muRep K n) : val (x-y) = val x / val y :=
  unitsRep.val_sub (toUnits K n x) (toUnits K n y)
@[simp] lemma val_nsmul (x : muRep K n) (m : ℕ) : val (m • x) = val x ^ m :=
  unitsRep.val_nsmul (toUnits K n x) m
@[simp] lemma val_ne_zero (x : muRep K n) : val x ≠ 0 := unitsRep.val_ne_zero _
lemma pow_val (x : muRep K n) : val x ^ n = 1 := by
  rw [← val_nsmul, killedBy, val_zero]

@[simp] lemma val_ρ (g : GalAbs K) (x : muRep K n) :
    val ((muRep K n).ρ g x) = g (val x) := rfl

variable (n)

/-- Action by a field embedding on roots. -/
def map (j : AlgebraicClosure K →+* AlgebraicClosure L) :
    muRep K n →+ muRep L n :=
  (equiv L n).symm.toAddMonoidHom.comp
    ((MonoidHom.toAdditive (muMap n j)).comp (equiv K n).toAddMonoidHom)

@[simp] lemma val_map (j : AlgebraicClosure K →+* AlgebraicClosure L) (x : muRep K n) :
    val (map n j x) = j (val x) := rfl

lemma map_injective (j : AlgebraicClosure K →+* AlgebraicClosure L) :
    Injective (map n j) :=
  fun _ _ h => ext (j.injective (congrArg val h))

lemma map_bijective [NeZero n] [CharZero K] [CharZero L]
    (j : AlgebraicClosure K →+* AlgebraicClosure L) :
    Bijective (map n j) :=
  (Nat.bijective_iff_injective_and_card _).mpr
    ⟨map_injective n j, (card K n).trans (card L n).symm⟩

section Along
variable [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Transport of μ along a prolongation. -/
def along : (muRep K n).res (GalAbs.restrict i) ⟶ muRep L n :=
  CRep.Hom.ofAdd (map n i.toRingHom)
    (fun g x => ext (GalAbs.restrict_apply i g (val x))) continuous_of_discreteTopology

@[simp] lemma val_along (x : muRep K n) :
    val (along n i x) = i (val x) := rfl

instance [NeZero n] [CharZero K] [CharZero L] : IsIso (along n i) :=
  (along n i).isIso_of_bijective_discrete (map_bijective n i.toRingHom)

lemma along_toUnits : along n i ≫ toUnits L n =
    (toUnits K n).res _ ≫ unitsRep.along i := rfl

end Along

variable (K) {m n : ℕ}

lemma roots_le (h : m ∣ n) :
    rootsOfUnity m (AlgebraicClosure K) ≤ rootsOfUnity n (AlgebraicClosure K) := by
  rintro x (hx : x ^ m = 1)
  obtain ⟨k,rfl⟩ := h
  show x ^ (m*k) = 1
  rw [pow_mul, hx, one_pow]

-- Use the generic value lemma rather than `rfl`: kernel defeq across
-- different `rootsOfUnity` indices can be expensive.
def inclusionAdd (h : m ∣ n) : muRep K m →+ muRep K n :=
  (MonoidHom.toAdditive (Subgroup.inclusion (roots_le K h)) : _)

private lemma val_def (x : muRep K n) :
    val x = (equiv K n x).toMul.val.val := rfl

lemma val_inclusionAdd (h : m ∣ n) (x : muRep K m) :
    val (inclusionAdd K h x) = val x := by
  have H : (equiv K n (inclusionAdd K h x)).toMul =
      Subgroup.inclusion (roots_le K h) (equiv K m x).toMul := rfl
  exact (val_def ..).trans ((congrArg Units.val
    ((congrArg Subtype.val H).trans (Subgroup.coe_inclusion ..))).trans (val_def ..).symm)

def inclusion (h : m ∣ n) : muRep K m ⟶ muRep K n :=
  CRep.Hom.ofAdd (inclusionAdd K h)
    (fun _ _ => ext (by rw [val_inclusionAdd, val_ρ, val_ρ, val_inclusionAdd]))
    continuous_of_discreteTopology

@[simp] lemma val_inclusion (h : m ∣ n) (x : muRep K m) :
    val (inclusion K h x) = val x := val_inclusionAdd K h x

lemma inclusion_toUnits (h : m ∣ n) :
    inclusion K h ≫ toUnits K n = toUnits K m := by
  refine CRep.hom_ext fun x => unitsRep.ext ?_
  rw [CRep.comp_apply, val_toUnits, val_toUnits, val_inclusion]

lemma inclusion_injective (h : m ∣ n) : Injective (inclusion K h) :=
  fun x y e => ext (by rw [← val_inclusion K h x, ← val_inclusion K h y, e])

variable (n)

/-- The Kummer sequence. -/
lemma strictSES [NeZero n] :
    CRep.StrictSES (toUnits K n) (n • 𝟙 (unitsRep K)) := by
  apply CRep.StrictSES.of_discrete (toUnits_injective ..)
  · intro y
    show n • y = 0 ↔ _
    constructor
    · intro h
      exact ⟨mk (unitsRep.val y) (by rw [← unitsRep.val_nsmul, h, unitsRep.val_zero]),
        unitsRep.ext rfl⟩
    · rintro ⟨x,rfl⟩
      exact unitsRep.ext (by rw [unitsRep.val_nsmul,val_toUnits,pow_val,unitsRep.val_zero])
  · intro y
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (unitsRep.val y) (NeZero.pos n)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact unitsRep.val_ne_zero y (hx.symm.trans (zero_pow (NeZero.ne n)))
    exact ⟨unitsRep.mk x hx0, unitsRep.ext ((unitsRep.val_nsmul _ n).trans hx)⟩

end muRep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
