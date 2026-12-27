module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Balance

/-!
# Lower edge: exponential and regularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open Polynomial

section
variable [Module.Finite ℚ_[p] V]

lemma Positive.dual_fil [IsModuleTopology ℚ_[p] V] (h : Positive V) :
    DR.fil (base p) (V.tateDual p) 0 = ⊤ := by
  obtain ⟨d,w,hw⟩ := DR.exists_adapted (K := base p) (V := V) (Fintype.card_fin _).symm
  obtain ⟨r,hr⟩ := (Set.finite_range w).bddAbove
  have hw' : Weights (base p) V 1 r := ⟨top_unique fun x _ => (hw _ x).mpr
    fun i hi => (not_lt_of_ge (hr (Set.mem_range_self i)) hi).elim, h.fil⟩
  exact ((hw'.dual h.dr).twist 1).1


/-- A regular, nonzero parameter. -/
structure ClearAt (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]
    [IsModuleTopology ℚ_[p] V]
    {K : Type} [Field K] [Algebra ℚ_[p] K] (a : K) : Prop where
  ne : a ≠ 0
  regular : RegularAt V a

lemma sub_kernel {a : K} (ha : aeval a (euler V) ≠ 0) :
    Subsingleton (LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange K)) := by
  rw [aeval_euler, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff] at ha
  rw [ha]
  infer_instance

/-- Constant de Rham space measured at the bottom edge. -/
abbrev Font (V : CRep ℚ_[p] (Gp p)) (K : Base p) :=
  K ⊗[ℚ_[p]] DR (base p) V

lemma font_rank (h : IsDR (base p) V) :
    finrank K (Font V K) = finrank ℚ_[p] V := by
  exact (Module.finrank_baseChange ..).trans h.finrank_eq

end

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
namespace Coord
variable (c : Coord V)

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]
  [Module.Finite ℚ_[p] R] [IsLocalRing R] [IsPrincipalIdealRing R]
  {a a' : R}

private lemma dual_len (hc : c.Integral) (ha : a*a'=1) :
    ∃ d : Coord (V.tateDual p),
    length R (c.cube a 0).H2 = length R (d.cube a' 0).H0 := by
  obtain ⟨I,⟨X⟩,_⟩ := c.candle hc (IsUnit.of_mul_eq_one a' ha) (show ‖(0:R)‖ < 1 by simp)
  have := X.M.finiteH2
  have := Module.Finite.equiv X.pass.h2
  exact ⟨c.codo, c.dual hc a a' ha⟩

lemma edge_length (hc : c.Integral) (h : Positive V) (ha : a*a'=1) :
    length R (c.cube a 0).H2 =
      length R (LinearMap.ker (1 - a' • (Cris.phi (base p) (V.tateDual p)).baseChange R)) := by
  obtain ⟨d,e⟩ := c.dual_len hc ha
  exact e.trans (d.h0_nonpos h.dual_fil _ (IsUnit.of_mul_eq_one a (by rwa [mul_comm]))).some.length_eq

end

variable {a : K}

lemma low_pure (hc : c.Integral) (ha : ClearAt V a) : (c.cube a 0).Pure := by
  refine ⟨c.h0_subsingleton _ (isUnit_iff_ne_zero.mpr ha.ne) (sub_kernel ha.regular.1), ?_⟩
  obtain ⟨d,e⟩ := c.dual_len hc (mul_inv_cancel₀ ha.ne)
  rw [← length_eq_zero_iff (R := K),e,length_eq_zero_iff]
  exact d.h0_subsingleton _ (isUnit_iff_ne_zero.mpr (inv_ne_zero ha.ne))
    (sub_kernel ha.regular.2)

lemma low_bij (hc : c.Integral) (h : Positive V) (ha : ClearAt V a) :
    Bijective (c.exp a) := by
  have := sub_kernel ha.regular.1
  obtain ⟨e⟩ := c.ker_exp h.fil _ (isUnit_iff_ne_zero.mpr ha.ne)
  have hi : Injective (c.exp a) :=
    LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp e.injective.subsingleton)
  have hz : ‖(0:K)‖ < 1 := by simp
  have := c.field_finite hc ha.ne hz
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((font_rank h.dr).trans (c.field_rank hc ha.ne hz (c.low_pure hc ha)).symm)).mp hi⟩

variable {c} (D)

lemma Bright.ready (h : c.Bright b) (ha : ClearAt V a) :
    (c.tray D a).Ready :=
  ⟨c.setup D h.integral ha.ne, c.low_pure h.integral ha, h.high_pure a⟩

structure Shines (c : Coord V) (b : K) : Prop extends c.Bright b where
  pos : Positive V

namespace Shines

variable (h : c.Shines b) (ha : ClearAt V a) {ι κ : Type}
include h

include ha in
lemma bij_low : Bijective (c.exp a) := c.low_bij h.integral h.pos ha

def down (ha : ClearAt V a) : Font V K ≃ₗ[K] (c.cube a 0).H1 :=
  LinearEquiv.ofBijective _ (h.bij_low ha)

def low (ha : ClearAt V a) (x : Basis ι K (Font V K)) : Basis ι K (c.cube a 0).H1 :=
  x.map (h.down ha)

lemma low_apply (x : Basis ι K (Font V K)) (i) :
    h.low ha x i = c.exp a (x i) := by
  rw [low,Basis.map_apply]
  rfl

/-- The raw transfer. -/
def beam (D : ColumnDisc K b) (ha : ClearAt V a)
    (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b)) :=
  c.charge D a (h.low ha x) (h.high a y)

lemma beam_change {μ ν : Type} [Fintype ι] [Fintype κ]
    (x : Basis ι K (Font V K)) (y : Basis κ K (c.Vert b))
    (u : Basis μ K (Font V K)) (v : Basis ν K (c.Vert b)) :
    h.beam D ha x y + weigh p x u - weigh p y v = h.beam D ha u v := by
  rw [← weigh_map p x u (h.down ha), ← weigh_map p y v (h.up a)]
  exact (h.ready D ha).change (h.low ha x) (h.high a y) (h.low ha u) (h.high a v)

lemma frames :
    Nonempty (Basis c.ι K (Font V K)) ∧ Nonempty (Basis c.ι K (c.Vert b)) := by
  refine ⟨⟨(Module.finBasis K _).reindex (Fintype.equivOfCardEq ?_)⟩,
    h.vert_basis (Module.finrank_eq_card_basis c.b).symm⟩
  rw [Fintype.card_fin,font_rank h.pos.dr,Module.finrank_eq_card_basis c.b]

end Shines
end Coord


variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]

variable (V) in
def deltaAt (a : L) : ℝ :=
  pitch p (aeval a (euler V)) - pitch p (aeval a⁻¹ (euler (V.tateDual p)))

variable (V) in
lemma deltaAt_map (a : ℚ_[p]) :
    deltaAt V (algebraMap _ L a) = delta V a := by
  let σ := Algebra.ofId ℚ_[p] L
  unfold deltaAt delta
  change pitch p (aeval (σ a) _) - pitch p (aeval (σ a)⁻¹ _) = _
  rw [← map_inv₀, aeval_algHom_apply, aeval_algHom_apply]
  change pitch p (algebraMap _ _ _) - pitch p (algebraMap _ _ _) = _
  rw [pitch_algebraMap, pitch_algebraMap, pitch_padic,pitch_padic,Int.cast_sub]
  rfl

lemma ClearAt.at {a : ℚ_[p]} (h : ClearAt V a) :
    ClearAt V (algebraMap _ L a) :=
  ⟨(_root_.map_ne_zero _).mpr h.ne,(regularAt_base.mp h.regular).at⟩

lemma deltaAt_one : deltaAt V (1 : L) = delta V 1 := by
  simpa only [map_one] using deltaAt_map (L := L) V 1

lemma clear_one (h : Regular V 1) : ClearAt V (1 : L) := by
  refine ⟨one_ne_zero,?_⟩
  simpa only [map_one] using h.at (K := L)

open Filter

variable (V) in
lemma eventually_clear : ∀ᶠ a : L in cofinite, ClearAt V a := by
  have ht : ∀ᶠ a : L in cofinite, a ≠ 0 := by simp [eventually_cofinite]
  filter_upwards [ht, eventually_regularAt V] with a h g
  exact ⟨h,g⟩


lemma two_tests (p : Nat.Primes) {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]
    {P : L → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ a x : L, P a ∧ P x ∧ pitch p a - pitch p x = 1 := by
  have h' : ∀ᶠ n : ℕ in atTop, P (algebraMap ℚ_[p] L ((p : ℚ_[p]) ^ n)) :=
    tendsto_prime_cofinite p <| (algebraMap ℚ_[p] L).injective.tendsto_cofinite h
  obtain ⟨m,hm⟩ := eventually_atTop.1 h'
  refine ⟨_,_,hm (m+1) (by omega),hm m le_rfl,?_⟩
  simp [pitch_pow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
