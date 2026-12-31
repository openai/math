module

public import Mathlib.NumberTheory.Real.Irrational
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelLab
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Target

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ}

/-- Fold around 2 to accommodate both signs of the energy. This costs
nothing in precision and requires no sign decision. -/
@[expose] public def mirror (z : ℝ) : ℝ := min z (4 - z)

public lemma continuous_mirror : Continuous mirror :=
  continuous_id.min (continuous_const.sub continuous_id)

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.One.HasSample.mirror {α : Type} {C :
    NC.Ctx α} {z : α → ℝ}
    (h : One.HasSample C z) : One.HasSample C (mirror ∘ z) := by
  obtain ⟨q, hq, he⟩ := h
  refine ⟨_, hq.min ((NC.RunsQ.ofNat 4).sub hq), ?_⟩
  filter_upwards [he] with a ha
  apply (abs_min_sub_min_le_max ..).trans
  exact max_le ha (by simpa [abs_sub_comm] using ha)

/-- The conserved input of a launch. -/
@[expose] public def input (m : Mass (Fin N)) (x : Phase (Fin N) d) : ℝ :=
  mirror (centeredInput (m.H (m.centralPhase x)) (m.J (m.centralPhase x)))

public lemma measurable_input (m : Mass (Fin N)) (d : ℕ) :
    Measurable (input m (d := d)) := by
  apply continuous_mirror.measurable.comp
  have hJ := ((m.contDiff_J (d := d) (n := 1)).continuous.norm.pow 2).measurable
  exact ((m.measurable_H.mul hJ).add_const 2).comp
    m.centralPhase.continuous.measurable

public lemma Setup.input_galilean {m : Mass (Fin N)} (hm : Setup m d)
    {x : Phase (Fin N) d} {E : ℝ} {J : Biv d}
    (hx : x ∈ m.locus (.joint E J)) (w : V d × V d) :
    input m (galilean w x) = mirror (centeredInput E J) := by
  have := hm.nontrivial
  obtain ⟨-, h0, hH, hJ, -⟩ := m.mem_locus_joint.mp hx
  rw [input, hm.pos.centralPhase_galilean, hm.pos.centralPhase_of_com_zero h0, hH, hJ]

open scoped FastNormed FastBox FastVolume

/-! ## Covering an interval on one fiber -/

section

variable {E B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar has a differentiable section below 2 on a specified fiber. -/
def Arc (f : E → B) (b : B) (g : E → ℝ) : Prop :=
  ∃ p : ℝ → E, ∀ t < 2, DifferentiableAt ℝ p t ∧ (f (p t), g (p t)) = (b, t)

lemma Arc.of_quadratic {f : E → B} {b : B} {g : E → ℝ} (q : ℝ → E) {k : ℝ}
    (hk : k < 0) (hq : Differentiable ℝ q)
    (hf : ∀ t, f (q t) = b) (hg : ∀ t, g (q t) = k * t ^ 2 + 2) :
    Arc f b g := by
  refine ⟨fun t => q (Real.sqrt ((t - 2) / k)), fun t ht => ?_⟩
  have h : 0 < (t - 2) / k := div_pos_of_neg_of_neg (sub_neg.mpr ht) hk
  have hd : DifferentiableAt ℝ (fun s => (s - 2) / k) t := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_id.sub_const 2).mul_const _
  refine ⟨(hq _).comp t (hd.sqrt h.ne'), ?_⟩
  rw [hf, hg, Real.sq_sqrt h.le, mul_div_cancel₀ _ hk.ne, sub_add_cancel]

variable [NormedAddCommGroup B] [NormedSpace ℝ B] {f : E →L[ℝ] B} {b : B} {g : E → ℝ}

lemma regular_of_arc (hf : Function.Surjective f) (hg : ContDiff ℝ 1 g) {p : ℝ → E}
    (hp : ∀ t < 2, DifferentiableAt ℝ p t ∧ (f (p t), g (p t)) = (b, t))
    {t : ℝ} (ht : t < 2) :
    p t ∈ regFiber (fun x => (f x, g x)) (b, t) := by
  refine ⟨⟨(f.contDiff.prodMk hg).contDiffAt, ?_⟩, (hp t ht).2⟩
  let L := f.prod (fderiv ℝ g (p t))
  have hL : HasFDerivAt (fun x => (f x, g x)) L (p t) :=
    f.hasFDerivAt.prodMk ((hg.differentiable one_ne_zero _).hasFDerivAt)
  have hcomp := (hL.comp t (hp t ht).1.hasFDerivAt).unique
    (((hasFDerivAt_const b t).prodMk (hasFDerivAt_id t)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs => (hp s hs).2))
  have h2 (v : ℝ) : L (fderiv ℝ p t v) = (0, v) := DFunLike.congr_fun hcomp v
  rw [hL.fderiv]
  rintro ⟨a, u⟩
  obtain ⟨x, rfl⟩ := hf a
  exact ⟨x + fderiv ℝ p t (u - (L x).2), by
    rw [L.map_add, h2]
    exact Prod.ext (add_zero _) (add_sub_cancel ..)⟩

lemma lintegral_lower {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ≥0∞)
    {A : Set X} (hA : MeasurableSet A) (b : ℝ≥0∞) (h : ∀ x ∈ A, b ≤ w x) :
    b * μ A ≤ ∫⁻ x, w x ∂μ := by
  rw [← setLIntegral_const, ← lintegral_indicator hA]
  exact lintegral_mono (indicator_le h)

variable [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace B] [FiniteDimensional ℝ B] [BorelSpace B]
    [Measure.IsAddHaarMeasure (volume : Measure B)]

lemma Arc.lower_bound (hf : Function.Surjective f) (hg : ContDiff ℝ 1 g)
    (h : Arc f b g) :
    ∃ C : Set E, IsCompact C ∧ (∀ x ∈ C, f x = b) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ A, MeasurableSet A → A ⊆ Icc 0 1 →
      ENNReal.ofReal c * volume A ≤ fiberVol f b (C ∩ g ⁻¹' A) := by
  obtain ⟨p, hp⟩ := h
  have ht {t : ℝ} (ht : t ∈ Icc 0 1) : t < 2 := ht.2.trans_lt one_lt_two
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn
    (fun t ht' => (hp t (ht ht')).1.continuousAt.continuousWithinAt)).isBounded.subset_ball 0
  let C := Metric.closedBall (0 : E) r ∩ {x | f x = b}
  have hC : IsCompact C :=
    (isCompact_closedBall ..).inter_right (isClosed_eq f.continuous continuous_const)
  let F := fun x => (f x, g x)
  let w := fun t => fiberVol F (b, t) (Metric.ball 0 r)
  have hw : LowerSemicontinuous w :=
    (lowerSemicontinuous_fiberVol_apply F Metric.isOpen_ball).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨t₀, ht₀, hmin⟩ :=
    (hw.lowerSemicontinuousOn _).exists_isMinOn (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  have hpos : 0 < w t₀ := fiberVol_pos (regular_of_arc hf hg hp (ht ht₀))
    (Metric.isOpen_ball.mem_nhds (hr (mem_image_of_mem _ ht₀)))
  obtain ⟨c, -, hc, hcw⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  refine ⟨C, hC, fun _ hx => hx.2, c, ENNReal.ofReal_pos.mp hc, fun A hA hsub => ?_⟩
  calc
    _ ≤ ∫⁻ t, fiberVol F (b, t) (C ∩ g ⁻¹' A) := by
      apply lintegral_lower _ _ hA
      intro t ht
      refine (hcw.le.trans (hmin (hsub ht))).trans (measure_mono_ae ?_)
      apply (ae_mem_regFiber F (b, t)).mono
      intro x hx hball
      obtain ⟨hf', hg'⟩ := Prod.mk.inj hx.2
      exact ⟨⟨Metric.ball_subset_closedBall hball, hf'⟩, show g x ∈ A from hg'.symm ▸ ht⟩
    _ ≤ _ := (lintegral_fiberVol_prod_apply f g b
      (hC.measurableSet.inter (hg.continuous.measurable hA))).le.trans
      (measure_mono inter_subset_left)

end

/-! ## Paths varying the input -/

open ContinuousLinearMap renaming map_smul → clm_smul, map_add → clm_add,
  map_zero → clm_zero

open LevelLab

-- Choose center variables which initially soak up the entire laboratory
-- angular momentum, with arbitrarily large center kinetic energy.
lemma soak (hd : d = 2 ∨ d = 3) (E : ℝ) (J : Biv d) :
    ∃ x p, p ≠ 0 ∧ wedge x p = J ∧ E - ‖p‖ ^ 2 / 2 < 0 := by
  obtain ⟨k, hk⟩ := exists_gt (max E 0)
  obtain ⟨hE, hk⟩ := max_lt_iff.mp hk
  obtain ⟨x, p, h, hw⟩ := realize hd J hk
  refine ⟨x, p, fun hp => hk.ne ?_, hw, sub_neg.mpr (hE.trans_eq h.symm)⟩
  rw [← h, hp, norm_zero, sq, mul_zero, zero_div]

-- A smooth choice of branch of the mirrored input on the region we'll use.
def scalar (σ : ℝ) (a : Trunk d) : ℝ := centeredInput (σ * a.energy) a.angular

lemma scalar_smooth (σ : ℝ) : ContDiff ℝ 1 (scalar (d := d) σ) :=
  ((contDiff_const.mul smooth_G.fst).mul (smooth_G.snd.norm_sq ℝ)).add contDiff_const

lemma arc_of_levels (l : Level d) {e σ : ℝ} (he : σ * e < 0) {w : Biv d} (hw : w ≠ 0)
    (q : ℝ → Trunk d) (hq : Differentiable ℝ q) (hl : ∀ t, l.proj (q t) = l.value)
    (heq : ∀ t, (q t).energy = e) (hwq : ∀ t, (q t).angular = t • w) :
    Arc l.proj l.value (scalar σ) := by
  apply Arc.of_quadratic q (mul_neg_of_neg_of_pos he (sq_pos_of_pos (norm_pos_iff.mpr hw))) hq hl
  intro t
  rw [scalar, centeredInput, heq, hwq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_comm (t ^ 2), ← mul_assoc (σ * e)]

lemma varying_cases {l : Level d} (hl : Varying l) :
    (∃ E J, ∀ c, l.proj (c, E, J) = l.value) ∨
    (∃ E ≠ 0, ∀ J, l.proj (0, E, J) = l.value) := by
  cases l with
  | lab => exact .inl ⟨0, 0, fun _ => rfl⟩
  | labEnergy E => exact .inl ⟨E, 0, fun _ => rfl⟩
  | labJoint E J => exact .inl ⟨E, J, fun _ => rfl⟩
  | centered => exact .inr ⟨1, one_ne_zero, fun _ => rfl⟩
  | energy E => exact .inr ⟨E, hl, fun _ => rfl⟩
  | joint => cases hl

lemma arc_scalar (hd : d = 2 ∨ d = 3) {l : Level d} (hl : Varying l) :
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ Arc l.proj l.value (scalar σ) := by
  rcases varying_cases hl with ⟨E, J, hl⟩ | ⟨E, hE, hl⟩
  · refine ⟨1, .inl rfl, ?_⟩
    obtain ⟨x, p, hp, hJ, hE⟩ := soak hd E J
    obtain ⟨y, hy⟩ := Trunk.exists_wedge_ne_zero (by rcases hd with rfl | rfl <;> decide) hp
    refine arc_of_levels _ (mul_neg_of_pos_of_neg one_pos hE) hy (fun t => ((x + t • y, p), E, J))
      ?_ (fun _ => hl _) (fun _ => rfl) ?_
    · refine .prodMk (.prodMk ?_ (differentiable_const _)) (differentiable_const _)
      exact (differentiable_const _).fun_add (differentiable_id.fun_smul (differentiable_const _))
    intro t
    change J - wedge (x + t • y) p = _
    rw [clm_add, add_apply, hJ, clm_smul, smul_apply, wedge_swap, smul_neg,
      ← sub_eq_add_neg, sub_sub_cancel]
  · obtain ⟨w, hw⟩ : ∃ w : Biv d, w ≠ 0 := by
      rcases hd with rfl | rfl <;> exact exists_ne _
    obtain ⟨σ, hσ, hn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * E < 0 := by
      rcases hE.lt_or_gt with h | h
      · exact ⟨1, .inl rfl, mul_neg_of_pos_of_neg one_pos h⟩
      · exact ⟨-1, .inr rfl, mul_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos) h⟩
    refine ⟨σ, hσ, arc_of_levels _ hn hw (fun t => (0, E, t • w))
      ?_ (fun _ => hl _) ?_ ?_⟩
    · refine .prodMk (differentiable_const _) (.prodMk (differentiable_const _) ?_)
      exact differentiable_id.fun_smul (differentiable_const _)
    · intro t
      simp only [Trunk.energy, Prod.snd_zero, norm_zero, sq, mul_zero, zero_div, sub_zero]
    · intro t
      simp only [Trunk.angular, Prod.snd_zero, clm_zero, sub_zero]

lemma mirror_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a : Trunk d} (ha : scalar σ a ≤ 1) :
    mirror (centeredInput a.energy a.angular) = scalar σ a := by
  unfold scalar centeredInput at ha
  unfold scalar centeredInput mirror
  rcases hσ with rfl | rfl <;> est [ha]

/-! ## Transfer to phase experiments -/

namespace Setup

variable {m : Mass (Fin N)} (hm : Setup m d)

include hm

-- On a compact subfamily, lift a compact centered set to another compact
-- set, still regular. This ensures a density bound.
lemma compact_lift {l : Level d} {C : Set (Trunk d)}
    (hC : IsCompact C) (hc : ∀ a ∈ C, l.proj a = l.value)
    {K : Set (Phase (Fin N) d)} (hK : IsCompact K) (hk : K ⊆ m.goodCenter d) :
    ∃ T, IsCompact T ∧ T ⊆ m.locus l ∧
      ∀ a ∈ C, ∀ x ∈ K, x ∈ m.locus (.joint a.energy a.angular) → galilean a.1 x ∈ T := by
  have := hm.nontrivial
  let f : Trunk d × Phase (Fin N) d → Phase (Fin N) d := fun p =>
    galilean p.1.1 p.2
  have hf : Continuous f :=
    continuous_snd.add (constPhase.continuous.comp continuous_fst.fst)
  let s := {p ∈ C ×ˢ K | m.HJ p.2 = G p.1}
  have hs : IsCompact s := (hC.prod hK).of_isClosed_subset
    ((hC.prod hK).isClosed.isClosed_eq
      (fun p hp => ((m.contDiffAt_HJ (n := 1) (hk hp.2).1).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt)
      (smooth_G.continuous.comp continuous_fst).continuousOn)
    (fun _ hp => hp.1)
  refine ⟨f '' s, hs.image hf, ?_, ?_⟩
  · rintro _ ⟨⟨a, x⟩, hp, rfl⟩
    obtain ⟨ho, h0, hr⟩ := hk hp.1.2
    have hz : x ∈ m.locus (.joint a.energy a.angular) := ⟨⟨hr, Prod.ext h0 hp.2⟩, ho⟩
    have hw := hm.pos.mem_locus_galilean l (hc a hp.1.1) hz
    rwa [hm.total, Real.sqrt_one, inv_one, one_smul] at hw
  · intro a ha x hx hx'
    exact ⟨(a, x), ⟨⟨ha, hx⟩, congrArg Prod.snd hx'.1.2⟩, rfl⟩

/-- A uniform lower bound on fiber contributions gives one on total
volume. Pass to a measurable envelope to handle outer measure. -/
public lemma mixture_lower (l : Level d) {D : Set (Trunk d)} (hD : MeasurableSet D)
    (s : Set (Phase (Fin N) d)) (b : ℝ≥0∞)
    (h : ∀ a ∈ D, l.proj a = l.value →
      b ≤ m.vol (.joint a.energy a.angular) (galilean a.1 ⁻¹' s)) :
    b * l.base D ≤ m.vol l s := by
  have := hm.nontrivial
  rw [← measure_toMeasurable (μ := m.vol l) s,
    hm.pos.vol_disintegrate hm.dim l (measurableSet_toMeasurable _ _),
    ← lintegral_indicator_const hD, hm.total, Real.sqrt_one, inv_one]
  simp_rw [one_smul]
  apply lintegral_mono_ae
  filter_upwards [l.ae_proj_eq] with a ha
  by_cases h' : a ∈ D
  · rw [indicator_of_mem h']
    exact (h a h' ha).trans (measure_mono (preimage_mono (subset_toMeasurable _ _)))
  · rw [indicator_of_notMem h']
    exact zero_le

/-- Uniform comparison with input length.

There is a bound `R` on levels and center variables to use. Fix a compact
set `K` of good centered launches. Say an event `s` has centered joint volume
at least `b` on `K` for these levels and center lifts, for a given input set.
Then even on a certain regular compact the total measure of `s` is at least
a uniform constant times `b` times the length of the input set. The constant can
depend on `K`, but not on the event or input set. We give a
version for outer measures too. -/
public theorem input_laws {l : Level d} (hl : Varying l)
    {μ : Measure (Phase (Fin N) d)} (hμ : PosDensity μ (m.vol l) (m.locus l)) :
    ∃ R : ℝ, 0 < R ∧
    ∀ K : Set (Phase (Fin N) d), IsCompact K → K ⊆ m.goodCenter d →
      ∃ c : ℝ, 0 < c ∧ ∃ T, IsCompact T ∧ T ⊆ m.locus l ∧
      ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Icc 0 1 →
      ∀ (s : Set (Phase (Fin N) d)) (b : ℝ≥0∞),
        (∀ (E : ℝ) (J : Biv d), |E| ≤ R → ‖J‖ ≤ R → mirror (centeredInput E J) ∈ A →
          ∀ w : V d × V d, ‖w‖ ≤ R →
            b ≤ m.vol (.joint E J) (K ∩ galilean w ⁻¹' s)) →
        ENNReal.ofReal c * b * volume A ≤ μ (s ∩ T) := by
  obtain ⟨σ, hσ, harc⟩ := arc_scalar hm.dim hl
  have hg := scalar_smooth (d := d) σ
  obtain ⟨C, hC, hc, c₁, hc₁, hlen⟩ :=
    Arc.lower_bound l.surjective_proj hg harc
  obtain ⟨r, hr⟩ := hC.exists_bound_of_continuousOn
    (smooth_G.continuous.prodMk continuous_fst).continuousOn
  refine ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right ..), fun K hK hk => ?_⟩
  obtain ⟨T, hT, ht, hlift⟩ := hm.compact_lift hC hc hK hk
  obtain ⟨c₂, hc₂, hlower⟩ := hμ.lower_bound hT ht
  refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, T, hT, ht, fun A hA hsub s b hb => ?_⟩
  calc
    _ = ENNReal.ofReal c₂ * (b * (ENNReal.ofReal c₁ * volume A)) := by
      rw [ENNReal.ofReal_mul hc₂.le]
      ac_rfl
    _ ≤ ENNReal.ofReal c₂ * m.vol l (s ∩ T) := by
      refine mul_le_mul_right ((mul_le_mul_right (hlen _ hA hsub) b).trans ?_) _
      apply hm.mixture_lower l (hC.measurableSet.inter (hg.continuous.measurable hA))
      intro a ha _
      have h := (hr a ha.1).trans (le_max_left r 1)
      change max (max |a.energy| ‖a.angular‖) ‖a.1‖ ≤ max r 1 at h
      rw [max_le_iff, max_le_iff] at h
      have hz : mirror (centeredInput a.energy a.angular) ∈ A := by
        rw [mirror_eq hσ (hsub ha.2).2]
        exact ha.2
      refine (hb _ _ h.1.1 h.1.2 hz _ h.2).trans (measure_mono_ae ?_)
      exact (m.ae_mem_locus _).mono fun x hx hx' =>
        ⟨hx'.2, hlift a ha.1 x hx'.1 hx⟩
    _ ≤ μ (s ∩ T) := hlower _ inter_subset_right

end Setup

end OAI.MathematicalPhysics.NewtonianGravity.Four

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Filter MeasureTheory Set
open OAI.MathematicalPhysics.NewtonianGravity.One hiding edge
open One.Rates
open scoped RealInnerProductSpace

variable {N d n : ℕ} {m : Mass (Fin N)} {lev : Level d}

/-- Use the unit interval minus rationals for the reflected input;
no positive-measure margin set needs to be discarded. -/
@[expose] public def reflected : Set ℝ := mirror ⁻¹' (Ioo 0 1 ∩ {x | Irrational x})

open Decoder in
lemma wide (w : ℕ) (C : ℝ) :
    ∃ᶠ H in atTop, ∀ x, |x| ∈ Icc H (C * H) → decode x = w := by
  have he : Tendsto edge atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine frequently_atTop.mpr fun L => ?_
  obtain ⟨j, hw, hL, hC⟩ := ((frequently_label w).and_eventually
    ((he.eventually (eventually_ge_atTop L)).and (he.eventually (eventually_gt_atTop C)))).exists
  refine ⟨edge j, hL, fun x hx => (decode_eq hx.1 (hx.2.trans_lt ?_)).trans hw⟩
  have hs : edge (j+1) = edge j * edge j := by
    rw [edge, edge, pow_succ, pow_mul, sq]
  exact (mul_lt_mul_of_pos_right hC (edge_pos _)).trans_eq hs.symm

-- A sufficient probe for all transitions from centered joints.
lemma exists_probe (m : Mass (Fin N)) (R : Readings N d n) (w : ℕ) (B : ℝ) :
    ∃ p : Probe d, ∀ x, p.Hits m x → ∀ u, ‖u‖ ≤ B → galilean u x ∈ R.agree m w := by
  classical
  let f k (u : V d × V d) :=
    ⟪R.dir k, if R.velocity k then u.2 else u.1 + R.time k • u.2⟫
  have hf k : Continuous (f k) := by
    unfold f
    split <;> fun_prop
  have bd : ∀ᶠ H in atTop, ∀ k u, ‖u‖ ≤ B → |f k u| ≤ H := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨c, hc⟩ := (isCompact_closedBall 0 B).exists_bound_of_continuousOn
      (hf k).continuousOn
    exact (eventually_ge_atTop c).mono fun H h u hu =>
      (hc u (by simpa only [Metric.mem_closedBall, dist_zero_right])).trans h
  obtain ⟨H, bd, hH, hlo, hhi⟩ := (bd.and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (-R.lo)).and (eventually_ge_atTop R.hi)))).exists
  have ht := Icc_subset_Icc (neg_le.mp hlo) hhi
  let p : Probe d := {
    times := Finset.univ.image R.time
    dirs := Finset.univ.image R.dir
    band := {x | Decoder.decode x = w}
    bound := H, bound_pos := hH
    short := by
      intro _ h
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      exact abs_le.mpr (ht (R.enclosed k))
    nonzero := by
      intro _ h
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      exact R.nonzero k
    wide := fun C _ => wide w C }
  refine ⟨p, fun x hx u hu => ?_⟩
  have len := R.span.1.trans R.span.2
  have times : Icc R.lo R.hi ⊆ (m.vf d).times (galilean u x) := by
    rw [m.times_galilean]
    exact ht.trans hx.times
  refine ⟨⟨times ⟨le_rfl, len⟩, times ⟨len, le_rfl⟩⟩, fun k => ?_⟩
  rw [Readings.value, m.flow_galilean u (hx.times (ht (R.enclosed k))), Readings.read]
  have hits := hx.readings (R.time k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    (R.dir k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    (R.body k) (f k u) (bd k u hu)
  unfold f at hits
  by_cases h : R.velocity k
  · rw [ite_eq_left h] at hits ⊢
    rw [galilean_snd, Pi.add_apply, inner_add_right]
    exact hits.2
  · rw [ite_eq_right h] at hits ⊢
    rw [galilean_fst, Pi.add_apply, inner_add_right]
    exact hits.1

lemma anchored_galilean {s : Side} {x : Phase (Fin N) d} {b S c c'}
    (h : Anchored m s x b S c) (h' : c' ≤ c) (u : V d × V d) :
    Anchored m s (galilean u x) b S c' := by
  obtain ⟨t, hr, h0, hl⟩ := h
  refine ⟨t, { hr with times := ?_, diam := ?_ }, h0, fun j =>
    (mul_le_mul_of_nonneg_right h' (weight_pos ..).le).trans (hl j)⟩
  · rw [m.times_galilean]
    exact hr.times
  · rw [(m.sameEnd_galilean s x u).endDiam]
    exact hr.diam

lemma away {E : ℝ} {J : Biv d} (hz : centeredInput E J ∈ reflected) :
    1 ≤ |E| * ‖J‖ ^ 2 := by
  have h := hz.1.2.le
  rw [mirror, centeredInput, min_le_iff] at h
  rw [← abs_of_nonneg (sq_nonneg ‖J‖), ← abs_mul, le_abs]
  rcases h with h | h
  · exact .inr (by est [h])
  · exact .inl (by est [h])

/-- Uniform comparison to length in the reflected input parameter; at
the same time retain a uniform anchored clock bound. The dependence of
successful ghost on phase point is left unspecified. Outer measure suffices. -/
public theorem VariableExperiment.reflect {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m lev μ) (pb : PaletteBlocks) (hn : 5 ≤ N)
    (R : Readings N d n) (w : ℕ)
    (S : Ghost → ℕ → ℝ) (hr : ChatQ m reflected (fun _ => S))
    {a u} (ha : a ∈ slopes N d) (hu : u ∈ slopes N d)
    (hs : ∀ z ∈ reflected, ∀ τ, Echo.Faithful m z τ →
      S τ 0 = 0 ∧ ∀ j, step (S τ) j ∈ Icc a u) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, Ioo r s ⊆ Ioo 0 1 →
      ∀ E, (∀ z ∈ reflected, mirror z ∈ Ioo r s →
            ∀ τ, Echo.Faithful m z τ →
            ∀ x ∈ R.agree m w ∩ {x | (m.vf d).life .past x = ⊤},
              Anchored m .future x 1 (S τ) c → x ∈ E) →
        c * (s - r) ≤ μ.real E := by
  have := h.prob
  obtain ⟨B, -, lift⟩ := h.input_laws h.varying h.density
  obtain ⟨p, hp⟩ := exists_probe m R w B
  obtain ⟨c, v, hc, hv, K, hK, hgood, vol⟩ :=
    pb.blocks hn h.dim h.pos h.total _ hr ha hu hs p B
  obtain ⟨d₀, hd, T, -, -, hl⟩ := lift K hK hgood
  have hmin := lt_min hc (mul_pos hd hv)
  refine ⟨_, hmin, fun r s hrs E hE =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ E)).mp ?_⟩
  let A := Ioo r s \ range (fun q : ℚ => (q : ℝ))
  have hA : MeasurableSet A := measurableSet_Ioo.diff (countable_range _).measurableSet
  have len : volume A = ENNReal.ofReal (s - r) :=
    (measure_sdiff_null ((countable_range _).measure_zero _)).trans Real.volume_Ioo
  rw [ENNReal.ofReal_mul hmin.le, ← len]
  calc
    _ ≤ ENNReal.ofReal d₀ * ENNReal.ofReal v * volume A := by
      rw [← ENNReal.ofReal_mul hd.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right ..)) _
    _ ≤ μ (E ∩ T) := by
      refine hl A hA (fun _ h => Ioo_subset_Icc_self (hrs h.1)) _ _ ?_
      intro e J he hJ hz t ht
      have hz' : centeredInput e J ∈ reflected := ⟨hrs hz.1, hz.2⟩
      refine (vol e J (max_le he hJ) (away hz') hz').trans (measure_mono ?_)
      rintro x ⟨hx, hit, τ, hf, ha⟩
      exact ⟨hx, hE _ hz' hz.1 τ hf _ ⟨hp x hit t ht,
        (m.life_galilean ..).trans hit.normal.2.1⟩
        (anchored_galilean ha (min_le_left ..) t)⟩
    _ ≤ μ E := measure_mono inter_subset_left

end OAI.MathematicalPhysics.NewtonianGravity.Four
