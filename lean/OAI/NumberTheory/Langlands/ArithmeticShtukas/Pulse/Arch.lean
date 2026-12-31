module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Bounds
public import OAI.NumberTheory.Langlands.Idele.ArchScalar

/-!
# The archimedean size estimate

After splitting off the pure-time idèle, each color gains (in
arithmetic coordinates) precisely the Galois-averaged exponential
weight. This helps twice:

* It cancels the mass term of the pulse size bound.
* In the other direction, there is contraction keeping the physical
  lattice small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period _root_.NumberField
open Matrix.GeneralLinearGroup

variable {ι κ J E : Type} [Field E] [NumberField E]


open scoped Matrix

variable (E)

/-- Move by pure time, with positive-log-norm clock. -/
def run (t : J → ℝ) (j : J) : Idele E :=
  Idele.sectionTime E (Multiplicative.ofAdd (-t j))

lemma clocks_run (t : J → ℝ) : clocks (run E t) = t := by
  funext
  simp [run, clocks]

@[simp] lemma run_zero : run E (0 : J → ℝ) = 1 := by
  funext
  simp [run]

lemma continuous_run : Continuous (run E (J := J)) := by
  unfold run
  fun_prop

variable {E}

namespace BandData

open Langlands

variable [Fintype ι] [DecidableEq ι]
variable (D : BandData ι κ J E)

/-- Value on coordinates at infinity. -/
def readout (v : InfinitePlace E) (z : ι → ℚ) (i : ι) : v.toPlace.Comp :=
  algebraMap E _ (D.lines.coord z i)

lemma lin_mul {K : Type} [Field K] (g h : GL ι K) (z) :
    lin (g*h) z = lin g (lin h z) := (Matrix.mulVec_mulVec ..).symm

lemma lin_gdiag {K : Type} [Field K] (a : ι → Kˣ) (z) (i) :
    lin (gdiag a) z i = (a i).val * z i := Matrix.mulVec_diagonal ..

lemma lin_map {K L : Type} [Field K] [Field L] (f : K →+* L) (g : GL ι K) (z) :
    lin (map f g) (f ∘ z) = f ∘ lin g z :=
  funext fun _ => (f.map_mulVec _ _ _).symm

lemma chart_phys (v : InfinitePlace E) (x) (z) :
    lin (D.chart v.toPlace x) (algebraMap ℝ _ ∘ (D.period x).phys z) =
      D.readout v z := by
  rw [chart_infinite, lin_mul, lin_map, phys_apply, ← lin_symm,
      LinearEquiv.symm_apply_apply]
  have h : (algebraMap ℝ v.toPlace.Comp) ∘ place ℝ z =
      algebraMap E _ ∘ (fun i => (z i : E)) := by
    funext; simp [place_apply]
  rw [h, lin_map]
  rfl

lemma norm_readout (v : InfinitePlace E) (z) (i) :
    ‖v.embedding (D.lines.coord z i)‖ = ‖D.readout v z i‖ := by
  rw [readout, Place.norm_algebraMap]
  exact v.norm_embedding_eq _

lemma continuous_chart (v : InfinitePlace E) : Continuous (D.chart v.toPlace) := by
  simp_rw [funext <| D.chart_infinite v]
  have hc := continuous_real_fromAdele.comp (D.twist.continuous.mul (continuous_const (y := D.h)))
  exact continuous_const.mul
    ((isometry_algebraMap ℝ v.toPlace.Comp).continuous.generalLinearGroup_map.comp hc.inv)

lemma bound_lin_on {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type} [TopologicalSpace A] {F : A → GL ι K} (hc : Continuous F)
    {U : Set A} (hU : IsCompact U) :
    ∃ C : ℝ, ∀ x ∈ U, ∀ z, ‖lin (F x) z‖ ≤ Real.exp C * ‖z‖ := by
  let op : Matrix ι ι K →ₗ[K] ((ι → K) →L[K] (ι → K)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  obtain ⟨C,hC⟩ := hU.exists_bound_of_continuousOn
    ((op.continuous_of_finiteDimensional.comp Units.continuous_val).comp hc).continuousOn
  exact ⟨C, fun x hx z => ((op (F x).val).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (norm_nonneg _))⟩

lemma norm_phys_vector (v : InfinitePlace E) (x z) :
    ‖algebraMap ℝ v.toPlace.Comp ∘ (D.period x).phys z‖ = ‖(D.period x).phys z‖ := by
  apply le_antisymm <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i
  · rw [Function.comp_apply, norm_algebraMap']
    exact norm_le_pi_norm _ _
  · rw [← norm_algebraMap' v.toPlace.Comp]
    exact norm_le_pi_norm (algebraMap ℝ v.toPlace.Comp ∘ (D.period x).phys z) i

variable [Fintype κ] [Fintype J]

/-- Mean-weight function, invariant along color orbits. -/
def weight (t : J → ℝ) : ι → ℝ :=
  D.lines.avg fun i => ∑ j, t j * D.bands.mult j i

lemma weight_le (t : J → ℝ) (i : ι) :
    D.weight t i ≤ D.bands.size + D.lines.avg (D.bands.sheet t).mass i := by
  have hp : (0 : ℝ) < Fintype.card Gal(E/ℚ) := by positivity
  rw [weight, Lines.avg, Lines.avg, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  convert Finset.sum_le_sum (fun σ _ => D.bands.mass_ge t (D.lines.perm σ i)) using 1
  simp [Finset.sum_add_distrib, mul_comm]

lemma avg_weight (c : ℝ) (t : J → ℝ) (i : ι) :
    D.lines.avg (fun k => c + D.weight t k) i = c + D.weight t i := by
  have hi (σ : Gal(E/ℚ)) : D.weight t (D.lines.perm σ i) = D.weight t i := by
    unfold weight Lines.avg
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
    simp
  have hp : (0 : ℝ) < Fintype.card Gal(E/ℚ) := by positivity
  simp only [Lines.avg, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp.ne'


variable {D} in
lemma Valid.weight_ge (h : D.Valid) {t : J → ℝ} (ht : 0 ≤ t) (i : ι) :
    ∑ j, t j ≤ D.weight t i := by
  rw [weight, Lines.avg, le_div_iff₀' (by positivity)]
  convert Finset.sum_le_sum (s := Finset.univ)
    (fun (σ : Gal(E/ℚ)) _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      le_mul_of_one_le_right (ht j) (show (1 : ℝ) ≤ D.bands.mult j (D.lines.perm σ i)
        by exact_mod_cast h.good.pos j (D.lines.perm σ i)))) using 1
  simp

variable [IsGalois ℚ E]

lemma norm_chars (t : J → ℝ) (v : InfinitePlace E) (i) :
    ‖(Idele.eval v.toPlace (D.chars (run E t) i)).val‖ = Real.exp (D.weight t i) := by
  rw [weight, Lines.avg, Finset.sum_comm, Finset.sum_div, Real.exp_sum]
  rw [chars, map_prod, Units.coe_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_prod, Units.coe_prod, norm_prod, Finset.sum_div, Real.exp_sum]
  refine Fintype.prod_equiv (Equiv.inv Gal(E/ℚ)) _ _ fun σ => ?_
  rw [map_pow, run, Idele.map_sectionTime_self, Units.val_pow_eq_pow_val,
    norm_pow, Idele.eval_apply, Idele.sectionTime_infinite, norm_algebraMap',
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  simp

  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  ring

variable {D}

lemma Valid.norm_transfer (h : D.Valid) (v : InfinitePlace E) (t : J → ℝ) (x z i) :
    ‖D.readout v z i‖ = Real.exp (D.weight t i) *
      ‖lin (D.chart v.toPlace x)
        (algebraMap ℝ _ ∘ (D.period (run E t * x)).phys z) i‖ := by
  rw [← D.chart_phys v (run E t * x), h.chart_mul, lin_mul, lin_gdiag, norm_mul, D.norm_chars]

/-- The archimedean fit term for a period moving away from a compact set.
Set `B i = C + weight t i`. -/
lemma Valid.arch_bound (h : D.Valid) (v : InfinitePlace E)
    {U : Set (J → Idele E)} (hU : IsCompact U) :
    ∃ C, ∀ x ∈ U, ∀ t z i,
      ‖v.embedding (D.lines.coord z i)‖ ≤ Real.exp (C + D.weight t i) *
        ‖(D.period (run E t * x)).phys z‖ := by
  obtain ⟨C,hC⟩ := bound_lin_on (D.continuous_chart v) hU
  refine ⟨C, fun x hx t z i => ?_⟩
  rw [D.norm_readout, h.norm_transfer v t x, add_comm, Real.exp_add, mul_assoc,
    ← D.norm_phys_vector v]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (norm_le_pi_norm _ i).trans (hC x hx _)


/-- Contraction of all rational vectors. -/
lemma Valid.contraction (h : D.Valid) (v : InfinitePlace E)
    {U : Set (J → Idele E)} (hU : IsCompact U) :
    ∃ C, ∀ x ∈ U, ∀ t : J → ℝ, 0 ≤ t → ∀ z,
      ‖(D.period (run E t * x)).phys z‖ ≤
        Real.exp (C - ∑ j, t j) * ‖D.readout v z‖ := by
  obtain ⟨C,hC⟩ := bound_lin_on (D.continuous_chart v).inv hU
  refine ⟨C, fun x hx t ht z => ?_⟩
  let y := algebraMap ℝ v.toPlace.Comp ∘ (D.period (run E t * x)).phys z
  have h' := hC x hx (lin (D.chart v.toPlace x) y)
  rw [Pi.inv_apply, ← lin_symm, LinearEquiv.symm_apply_apply] at h'
  rw [← D.norm_phys_vector v]
  refine h'.trans ?_
  rw [Real.exp_sub, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_inv_mul_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (norm_le_pi_norm (D.readout v z) i)
  rw [h.norm_transfer v t x]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h.weight_ge ht i)) (norm_nonneg _)


omit [IsGalois ℚ E] in
lemma Valid.rat_run (h : D.Valid) (t : J → ℝ) (x) :
    (D.period (run E t * x)).rat = (D.period x).rat := by
  apply rat_congr
  intro p hp
  have hc := h.fin_congr ⟨p,hp.out⟩ (x := run E t)
    (fun j v _ => by simp [run, Idele.sectionTime_apply]) x
  change (D.period (run E t * x)).fin p = (D.period x).fin p at hc
  rw [hc]

omit [Fintype κ] [Fintype J] [IsGalois ℚ E] in
lemma finite_rat (D : BandData ι κ J E) {U : Set (J → Idele E)} (hU : IsCompact U) :
    ((fun x => (D.period x).rat) '' U).Finite := by
  have hc : Continuous D.moved := D.twist.continuous.mul continuous_const
  rw [← Set.range_domRestrict]
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  exact (locallyConstant_rat.comp_continuous (hc.comp continuous_subtype_val)).range_finite

end BandData
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
