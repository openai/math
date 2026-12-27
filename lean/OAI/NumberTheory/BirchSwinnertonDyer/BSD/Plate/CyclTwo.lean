module
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# The dyadic cyclotomic character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Filter Topology

/-- Cyclotomic character in dyadic units. -/
def cycl₂unit : GalAbs ℚ →* ℤ_[2]ˣ := Common.cyc ℚ ⟨2, Nat.prime_two⟩

/-- Cyclotomic character in dyadic scalars. -/
def cycl₂ : GalAbs ℚ →* ℚ_[2] where
  toFun g := (cycl₂unit g).val
  map_one' := by simp
  map_mul' := by simp

lemma cycl₂_apply (g : GalAbs ℚ) : cycl₂ g = (cycl₂unit g).val := rfl

lemma cycl₂_ne_zero (g : GalAbs ℚ) : cycl₂ g ≠ 0 := (Group.isUnit g).map cycl₂ |>.ne_zero

lemma continuous_cycl₂unit : Continuous cycl₂unit := Common.cyc_continuous ℚ _

lemma continuous_cycl₂ : Continuous cycl₂ :=
  (show Continuous (fun x : ℤ_[2] ↦ (x:ℚ_[2])) from continuous_subtype_val).comp (Units.continuous_val.comp continuous_cycl₂unit)

section
local instance (priority := 2000) (K : Type) [Field K] : Algebra K (AlgebraicClosure K) :=
  inferInstance

lemma cycMod_rat_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (Common.cycMod ℚ n) := by
  intro u
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
  have h' := hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have h := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  obtain ⟨g,hg⟩ : ∃ g : GalAbs ℚ, g ζ = ζ ^ u.val.val := by
    apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _)
    rw [← h'.minpoly_eq_cyclotomic_of_irreducible h,
      hζ.minpoly_eq_cyclotomic_of_irreducible h]
    exact minpoly.aeval _ _
  exact ⟨g, Units.ext ((Common.cycMod_unique g hζ _).mpr hg)⟩

end

lemma cycl₂unit_surjective : Function.Surjective cycl₂unit := by
  intro u
  let S (n : ℕ) : Set (GalAbs ℚ) := {g |
    PadicInt.toZModPow n (cycl₂unit g).val = PadicInt.toZModPow n u.val}
  have mem (n : ℕ) (g : GalAbs ℚ) : g ∈ S n ↔
      Common.cycMod ℚ (2^n) g = (Units.map (PadicInt.toZModPow n).toMonoidHom u) := by
    simp only [S, _root_.Set.mem_ofPred_eq, cycl₂unit]
    rw [Common.cyc_toZModPow g ⟨2, Nat.prime_two⟩ n, Units.ext_iff]
    rfl
  have anti : Antitone S := by
    intro m n h g hg
    simp only [S, _root_.Set.mem_ofPred_eq] at *
    rw [← PadicInt.zmod_cast_comp_toZModPow m n h,
      RingHom.comp_apply, RingHom.comp_apply, hg]
  have ne (n : ℕ) : (S n).Nonempty := by
    simp only [Set.Nonempty, mem]
    exact cycMod_rat_surjective _ _
  have cl (n : ℕ) : IsClosed (S n) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    have H : Tendsto (fun g' ↦ g' / g) (𝓝 g) (𝓝 1) := by
      simpa using (tendsto_id (x := 𝓝 g)).div' (tendsto_const_nhds (x := g) (f := 𝓝 g))
    filter_upwards [H.eventually ((Common.cycMod_open_ker ℚ (2^n)).mem_nhds
      (Subgroup.one_mem _))] with g' hg'
    change Common.cycMod ℚ (2^n) (g'/g) = 1 at hg'
    rw [map_div, div_eq_one] at hg'
    rwa [Set.mem_compl_iff, mem, hg', ← mem]
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S anti.directed_ge ne (fun n ↦ (cl n).isCompact) cl
  exact ⟨g, Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp hg))⟩

lemma exists_cycl₂_nat {P : GalAbs ℚ → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ g, P g ∧ ∃ n : ℕ, 1 < n ∧ cycl₂ g = n := by
  have h3 : IsUnit ((3:ℕ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    decide
  obtain ⟨g,hg⟩ := cycl₂unit_surjective h3.unit
  obtain ⟨m,hm,hm0⟩ :=
    ((mapClusterPt_one_atTop_pow g).frequently h |>.and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨g^m, hm, 3^m, one_lt_pow₀ (by decide) hm0.ne', ?_⟩
  rw [map_pow, cycl₂_apply, hg]
  rw [IsUnit.unit_spec, PadicInt.coe_natCast, Nat.cast_pow]

lemma cycl₂_zpow_inj {i j : ℤ} (h : ∀ᶠ g in 𝓝 1, cycl₂ g ^ i = cycl₂ g ^ j) :
    i = j := by
  obtain ⟨g,hg,n,hn,he⟩ := exists_cycl₂_nat h
  apply (zpow_right_strictMono₀ (show 1 < (n:ℚ) by exact_mod_cast hn)).injective
  apply Rat.cast_injective (α := ℚ_[2])
  rwa [Rat.cast_zpow, Rat.cast_zpow, Rat.cast_natCast, ← he]

lemma cycl₂_zpow_eq_one {i : ℤ} (h : ∀ᶠ g in 𝓝 1, cycl₂ g ^ i = 1) :
    i = 0 := cycl₂_zpow_inj (by simpa)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
