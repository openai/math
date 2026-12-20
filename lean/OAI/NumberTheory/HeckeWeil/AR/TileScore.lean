module

public import OAI.NumberTheory.HeckeWeil.AR.Tiles
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Recovering scores

From the primitive event coupling `Tiles`, we get the full arithmetic:
meet/join etc. interpreted pointwise (mod null), score laws by levels,
thus also displacement laws by calls (which just use shift, lattice
operations and length). Thus distances and pairings via scores.
Consequently cone addition is pointwise too. This in turn shows
flatness, cf. `Panel.flat`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Tiles

variable {X : Type*} [Flags X] [CutTheory X] {D : Set (Obj X)}
    {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles D μ c) {x y : X}
include h

lemma total : μ.real univ = c * rate X := by
  rw [← measureReal_congr h.seen_top, h.mass h.top_mem, ← total_obj (X := X)]
  rfl

omit [CutTheory X] in
lemma ae_eq (hx : x ∈ supported D) {f : (X → ℝ) → ℝ}
    (k : ∀ t : ℝ, seen (cut x t) =ᵐ[μ] {ω | t ≤ f ω}) :
    ∀ᵐ ω ∂μ, ω x = f ω := by
  have p : ∀ᵐ ω ∂μ, ∀ t : ℚ, (t : ℝ) ≤ ω x ↔ t ≤ f ω :=
    ae_all_iff.mpr fun t => ((h.seen_cut hx t).symm.trans (k t)).mono fun _ => Iff.of_eq
  filter_upwards [p] with ω hw
  apply le_antisymm
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mp hq'.le)
  · by_contra! ne
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ne
    exact hq.not_ge ((hw q).mpr hq'.le)

lemma ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0 := by
  apply h.ae_eq h.zero_supported
  intro t
  rw [cut_zero]
  split_ifs with ht
  · simpa [ht] using h.seen_top
  · simpa [ht] using h.seen_bot

lemma ae_shift (hx : x ∈ supported D) (s : ℝ) :
    ∀ᵐ ω ∂μ, ω (shift x s) = ω x + s := by
  apply h.ae_eq (h.shift_supported hx s)
  intro t
  rw [cut_shift]
  simpa only [sub_le_iff_le_add] using h.seen_cut hx (t - s)

lemma ae_anchor (s : ℝ) : ∀ᵐ ω ∂μ, ω (anchor s) = s := by
  filter_upwards [h.ae_shift h.zero_supported s, h.ae_zero] with ω hw h0
  simpa [anchor, h0] using hw

lemma ae_dil (hx : x ∈ supported D) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω (dil s x) = s * ω x := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using h.ae_zero
  apply h.ae_eq (h.dil_supported hx s)
  intro t
  rw [cut_dil hs]
  simpa only [div_le_iff₀' hs] using h.seen_cut hx (t / s)

lemma ae_inf (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y) := by
  apply h.ae_eq (h.inf_supported hx hy)
  intro t
  rw [cut_inf]
  refine (h.seen_inf (hx t) (hy t)).trans ?_
  simp only [le_min_iff]
  exact (h.seen_cut hx t).inter (h.seen_cut hy t)

lemma ae_sup (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y) := by
  apply h.ae_eq (h.sup_supported hx hy)
  intro t
  rw [cut_sup]
  refine (h.seen_sup (hx t) (hy t)).trans ?_
  simp only [le_max_iff]
  exact (h.seen_cut hx t).union (h.seen_cut hy t)

lemma ae_ind {U} (hu : U ∈ D) :
    ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1 := by
  classical
  have k : ∀ᵐ ω ∂μ, ω (ind U) = if ω ∈ seen U then 1 else 0 := by
    apply h.ae_eq (h.ind_supported hu)
    intro t
    filter_upwards [h.seen_bot, h.seen_top] with ω hb ht
    rw [cut_ind]

    have : ω ∉ seen (⊥ : Obj X) := (Iff.of_eq hb).not.mpr id
    have : ω ∈ seen (⊤ : Obj X) := (Iff.of_eq ht).mpr trivial
    split_ifs <;> grind
  filter_upwards [k] with ω hw
  split_ifs at hw <;> simp [hw]

variable [LawTheory X]

lemma map_eval (hx : x ∈ supported D) :
    μ.map (fun ω => ω x) = c.toNNReal • displ 0 x := by
  have := h.finite
  apply Measure.ext_of_Ici
  intro a
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := _ • _),
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.nonneg, tail_displ,
    map_measureReal_apply (measurable_pi_apply _) measurableSet_Ici]
  change ENNReal.ofReal (μ.real {ω | a ≤ ω x}) = _
  rw [← measureReal_congr (h.seen_cut hx a), h.mass (hx a)]

lemma lp (hx : x ∈ supported D) : MemLp (fun ω => ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable]
  have k : Integrable (fun t => t ^ 2) (μ.map (fun ω => ω x)) := by
    rw [h.map_eval hx]
    exact (displ_sq ..).smul_measure_nnreal
  exact k.comp_measurable (measurable_pi_apply _)

lemma integrable (hx : x ∈ supported D) : Integrable (fun ω => ω x) μ := by
  have := h.finite
  exact (h.lp hx).integrable (by norm_num)

lemma mean (hx : x ∈ supported D) : (∫ ω, ω x ∂μ) = c * len x := by
  have k := integral_map (μ := μ) (measurable_pi_apply x).aemeasurable
    (measurable_id'.aestronglyMeasurable)
  rw [h.map_eval hx, integral_smul_nnreal_measure, displ_mean] at k
  simpa [NNReal.smul_def, h.nonneg] using k.symm

variable [StrikeAPI]

lemma map_diff (hx : x ∈ supported D) (hy : y ∈ supported D) :
    μ.map (fun ω => ω y - ω x) = c.toNNReal • displ x y := by
  have := h.finite
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine strike_ext ((integrable_map_measure measurable_id'.aestronglyMeasurable
    k.aemeasurable).mpr ((h.integrable hy).sub (h.integrable hx)))
    (displ_int x y).smul_measure_nnreal fun s => ?_
  rw [strike, strike, integral_map k.aemeasurable (by fun_prop), integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ h.nonneg, smul_eq_mul, ← strike, displ_call]
  have hw := h.shift_supported hx s
  have hz := h.inf_supported hy hw
  rw [call, gap_eq, mul_sub, ← h.mean hy, ← h.mean hz,
    ← integral_sub (h.integrable hy) (h.integrable hz)]
  apply integral_congr_ae
  filter_upwards [h.ae_inf hy hw, h.ae_shift hx s] with ω hi hs
  rw [hi, hs]
  grind

lemma second (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, (ω y - ω x) ^ 2 ∂μ) = c * dist x y ^ 2 := by
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) := by fun_prop
  have g := integral_map (μ := μ) k.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [h.map_diff hx hy, integral_smul_nnreal_measure, displ_area, area_bt] at g
  simpa [NNReal.smul_def, h.nonneg] using g.symm

lemma sq (hx : x ∈ supported D) :
    (∫ ω, ω x ^ 2 ∂μ) = c * size x ^ 2 := by
  rw [← dist_origin_left, ← h.second h.zero_supported hx]
  apply integral_congr_ae
  filter_upwards [h.ae_zero] with ω hw
  simp [hw]

omit [StrikeAPI] in
lemma integrable_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    Integrable (fun ω => ω x * ω y) μ := (h.lp hx).integrable_mul (h.lp hy)

lemma integral_mul (hx : x ∈ supported D) (hy : y ∈ supported D) :
    (∫ ω, ω x * ω y ∂μ) = c * pair x y := by
  have e := h.second hx hy
  have ix := (h.lp hx).integrable_sq
  have iy := (h.lp hy).integrable_sq
  have ixy := (h.integrable_mul hx hy).const_mul 2
  erw [show (fun ω : X → ℝ => (ω y - ω x) ^ 2) =
      fun ω => (ω x ^ 2 + ω y ^ 2) - 2 * (ω x * ω y) from funext fun ω => by ring,
    integral_sub (ix.add iy) ixy, integral_add ix iy, integral_const_mul,
    h.sq hx, h.sq hy] at e
  rw [pair]
  linarith

lemma ae_cadd (hx : x ∈ supported D) (hy : y ∈ supported D) :
    ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y := by
  let f (ω : X → ℝ) := ω (cadd x y) - (ω x + ω y)
  have hz := h.cadd_supported hx hy
  have k {w : X} (hw : w ∈ supported D) :
      (∫ ω, f ω * ω w ∂μ) = c * (pair (cadd x y) w - (pair x w + pair y w)) := by
    simp only [f, sub_mul, add_mul]
    erw [integral_sub (h.integrable_mul hz hw) ((h.integrable_mul hx hw).add
      (h.integrable_mul hy hw)), integral_add (h.integrable_mul hx hw) (h.integrable_mul hy hw),
      h.integral_mul hz hw, h.integral_mul hx hw, h.integral_mul hy hw]
    ring
  have pf : MemLp f 2 μ := (h.lp hz).sub ((h.lp hx).add (h.lp hy))
  have i {w : X} (hw : w ∈ supported D) : Integrable (fun ω => f ω * ω w) μ :=
    pf.integrable_mul (h.lp hw)
  have nz : (∫ ω, (f ω) ^ 2 ∂μ) = 0 := by
    erw [show (fun ω => (f ω) ^ 2) = fun ω => f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y)
        from funext fun ω => by dsimp [f]; ring,
      integral_sub (i hz) ((i hx).add (i hy)), integral_add (i hx) (i hy),
      k hx, k hy, k hz, pair_comm x (cadd x y), pair_comm y (cadd x y),
      pair_cadd_left, pair_cadd_right, pair_comm y x]
    simp only [pair_self, size_sq_cadd]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) pf.integrable_sq).mp nz] with ω hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

open scoped unitInterval

lemma ae_chord (hx : x ∈ supported D) (hy : y ∈ supported D) (s : I) :
    ∀ᵐ ω ∂μ, ω (chord x y s) = (1 - (s : ℝ)) * ω x + s * ω y := by
  rw [chord_eq_cadd]
  filter_upwards [h.ae_cadd (h.dil_supported hx (1 - s)) (h.dil_supported hy s),
    h.ae_dil hx (sub_nonneg.mpr s.2.2), h.ae_dil hy s.2.1] with ω a b c
  rw [a, b, c]

end Tiles

variable {X : Type*} [Flags X] [CutTheory X] [StrikeAPI] [LawTheory X]

lemma Panel.flat {D : Set (Obj X)} (d : Panel D) : ConeFlat (supported D) where
  zero_mem := d.zero_supported
  dil_mem := d.dil_supported
  cadd_mem := d.cadd_supported
  linear {x y z} hx hy hz := by
    obtain ⟨μ, h⟩ := d.tiles zero_le_one
    rw [← one_mul (pair (cadd x y) z), ← one_mul (pair x z), ← one_mul (pair y z),
      ← h.integral_mul (d.cadd_supported hx hy) hz, ← h.integral_mul hx hz,
      ← h.integral_mul hy hz, ← integral_add (h.integrable_mul hx hz) (h.integrable_mul hy hz)]
    apply integral_congr_ae
    filter_upwards [h.ae_cadd hx hy] with ω hw
    rw [hw, add_mul]

lemma MaxFlat.eq_supported {S : Set X} (h : MaxFlat S) : S = supported {U | ind U ∈ S} :=
  have k : S ⊆ supported {U | ind U ∈ S} := fun _ hx t => h.cut_mem hx t
  k.antisymm (h.2 h.panel.flat k)

end OAI.NumberTheory.HeckeWeil.AR
