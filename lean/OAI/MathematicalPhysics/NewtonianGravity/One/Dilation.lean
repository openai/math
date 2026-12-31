module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Units
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.LevelLab

/-!
# Two explosive lifetimes

Last theorem of Paper I. Statement: `OAI.MathematicalPhysics.NewtonianGravity.One.TwoLifetimes`. Target Borel sets
of positive area cost infinite volume; null targets are null.

As in the manuscript, moving the time origin along a trajectory
sweeps the segment of lifetime pairs with fixed sum (duration). One
can evaluate the volume of the target event equally well by integrating
an appropriate fraction of the segment (`average`). Similarity by `a`
changes the log-duration additively by `3 log a`. This lets us use an
interval-positivity trick (`translate`). Together these give the result
for almost every dilation of any fixed level (`dilate`). To address all
laboratory levels we use disintegration over centered joints at the end.
We require realization (Theorem B) only in the positive-area case;
see `OAI.MathematicalPhysics.NewtonianGravity.One.Dilation.conclusion_of`.

For reuse in Paper IV, `dilate` allows arbitrary invariant families in
place of the growth law selections. We also have `Rescaled` for covariance
of growth powers.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Set Filter MeasureTheory
open scoped Topology ENNReal

@[expose] public section

namespace Dilation

variable {n d : ℕ} (m : Mass (Fin n))

/-- Selection according to explosive growth laws (or simply requiring
explosion), independently for each of the two ends. -/
def selected (g : Side → Option Law) : Set (Phase (Fin n) d) :=
  {z | ∀ s, m.Explosive s z ∧ ∀ l ∈ g s, l.Holds m s z}

def lifetimes (z : Phase (Fin n) d) : ℝ × ℝ :=
  (((m.vf d).life .past z).toReal, ((m.vf d).life .future z).toReal)

/-- Volumes of the target event. On laboratory levels or similarity-invariant
centered levels this holds on the level itself. Independently, for any level it
holds on almost every dilate; exceptional scales may depend on the target. -/
def Conclusion (g : Side → Option Law) (A : Set (ℝ × ℝ)) (l : Level d) : Prop :=
  let B := selected m g ∩ lifetimes m ⁻¹' A
  MeasurableSet B ∧
  (l.isLab ∨ l = .centered ∨ l = .energy 0 ∨ l = .joint 0 0 →
    m.vol l B = volume A * ∞) ∧
  ∀ᵐ a : ℝ, 0 < a → m.vol (l.scale a) B = volume A * ∞

end Dilation

/-- Last theorem of Paper I. -/
def TwoLifetimes : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)},
    6 ≤ n → d = 2 ∨ d = 3 → m.Pos →
    ∀ g : Side → Option Law, (∀ s, ∀ l ∈ g s, l.Valid n (explInterior n d) False) →
    ∀ A : Set (ℝ × ℝ), MeasurableSet A → A ⊆ Ioi 0 ×ˢ Ioi 0 →
    ∀ l : Level d, Dilation.Conclusion m g A l

end

namespace Dilation

/-! ## A translation trick

Translating the log-duration `Y` against an averaging weight `w`.
Singular, even non-locally-finite, log-duration distributions
do not pose a problem (nor do we make any claim whether they occur).
-/

section Translate

variable {w : ℝ → ℝ≥0∞}

open scoped Pointwise in
-- A strictly positive translate-average on some open interval.
lemma positive_interval (hw : Measurable w) (hb : ∀ x, w x ≤ 1) (hp : 0 < ∫⁻ y, w y)
    {K : Set ℝ} (hk : IsCompact K) (hkp : 0 < volume K) :
    ∃ c, 0 < c ∧ ∃ l r : ℝ, l < r ∧ ∀ y ∈ Ioo l r, c ≤ ∫⁻ a in K, w (y + a) := by
  have hp' : 0 < ∫⁻ y, ∫⁻ a in K, w (y + a) := by
    rw [lintegral_lintegral_swap]
    · simp_rw [lintegral_add_right_eq_self, setLIntegral_const]
      exact ENNReal.mul_pos hp.ne' hkp.ne'
    · exact (hw.comp (measurable_fst.add measurable_snd)).aemeasurable
  obtain ⟨b, hp⟩ : ∃ b, 0 < ∫⁻ a in K, w (b + a) := by
    by_contra! h
    exact hp'.not_ge (by rw [← lintegral_zero]; exact lintegral_mono h)
  obtain ⟨c, hc, hc'⟩ := exists_between hp
  suffices ha : ∀ᶠ y in 𝓝 b, c ≤ ∫⁻ a in K, w (y + a) by
    obtain ⟨l, r, hl, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
    exact ⟨c, hc, l, r, hl.1.trans hl.2, fun _ h => hr h⟩
  have hy : Tendsto (b - ·) (𝓝 b) (𝓝 0) := sub_self b ▸ (tendsto_id.const_sub b)
  have ht := (tendsto_measure_vadd_sdiff_isCompact_isClosed (μ := volume) hk hk.isClosed).comp hy
  have ht' := ht.const_add c
  rw [add_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hc')] with y hy
  let K' := (b - y) +ᵥ K
  by_contra! h
  apply hy.not_ge
  calc
    _ = ∫⁻ a in K', w (y + a) := by
      have e := (measurePreserving_add_left volume (b - y)).setLIntegral_comp_emb
        (MeasurableEquiv.addLeft _).measurableEmbedding (fun a => w (y + a)) K
      simp only [← add_assoc, add_sub_cancel] at e
      exact e
    _ ≤ ∫⁻ a in K ∪ (K' \ K), w (y + a) :=
      lintegral_mono_set (by rw [union_sdiff_self]; exact subset_union_right)
    _ ≤ c + volume (K' \ K) := by
      refine (lintegral_union_le ..).trans (add_le_add h.le ?_)
      rw [← setLIntegral_one]
      exact lintegral_mono fun a => hb _

/-- Averaging over translations against a measure which is infinite on all intervals.
The result still allows this measure to be singular. -/
lemma translate {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {Y : X → ℝ} (hY : Measurable Y)
    (hw : Measurable w) (hb : ∀ x, w x ≤ 1)
    {v : ℝ≥0∞} (hv : (∫⁻ y, w y) = 0 ↔ v = 0)
    (hd : v ≠ 0 → ∀ l r, l < r → μ (Y ⁻¹' Ioo l r) = ∞) :
    ∀ᵐ a, ∫⁻ x, w (Y x + a) ∂μ = v * ∞ := by
  have hm : Measurable (Function.uncurry fun a x => w (Y x + a)) :=
    hw.comp ((hY.comp measurable_snd).add measurable_fst)
  by_cases hz : v = 0
  · simp only [hz, zero_mul]
    apply (lintegral_eq_zero_iff hm.lintegral_prod_right).mp
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_add_left_eq_self, hv.mpr hz, lintegral_zero]
  rw [ENNReal.mul_top hz]
  suffices ha : ∀ n : ℕ, ∀ᵐ a, (n : ℝ≥0∞) ≤ ∫⁻ x, w (Y x + a) ∂μ by
    refine (ae_all_iff.mpr ha).mono fun a h => ?_
    by_contra hn
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hn
    exact hn.not_ge (h n)
  intro n
  simp only [ae_iff, not_le]
  by_contra! hn
  obtain ⟨K, hs, hk, hkp⟩ := (measurableSet_lt hm.lintegral_prod_right
    measurable_const).exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  obtain ⟨c, hc, l, r, hl, low⟩ :=
    positive_interval hw hb (pos_iff_ne_zero.mpr (mt hv.mp hz)) hk hkp
  apply lt_irrefl ∞
  calc
    ∞ = ∫⁻ _ in Y ⁻¹' Ioo l r, c ∂μ := by
      rw [setLIntegral_const, hd hz l r hl, ENNReal.mul_top hc.ne']
    _ ≤ ∫⁻ x in Y ⁻¹' Ioo l r, ∫⁻ a in K, w (Y x + a) ∂volume ∂μ :=
      setLIntegral_mono' (hY measurableSet_Ioo) fun x => low _
    _ ≤ ∫⁻ a in K, ∫⁻ x, w (Y x + a) ∂μ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      exact setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ _ in K, (n : ℝ≥0∞) := setLIntegral_mono' hk.measurableSet fun _ h => le_of_lt (hs h)
    _ < ∞ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top (by simp) hk.measure_lt_top

end Translate

lemma ae_back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {s : Set E} {f : E → E} (hf : DifferentiableOn ℝ f s)
    {P : E → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y, ∀ x ∈ s, f x = y → P x := by
  have e : volume (f '' (s ∩ {x | ¬ P x})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hf.mono inter_subset_left) (measure_mono_null inter_subset_right (ae_iff.mp h))
  exact mem_of_superset (compl_mem_ae_iff.mpr e) fun y hy x hx he =>
    Classical.byContradiction fun h => hy ⟨x, ⟨hx, h⟩, he⟩

/-! ### Slice fractions -/

open ENNReal (ofReal)

variable {A : Set (ℝ × ℝ)}

def slice (A : Set (ℝ × ℝ)) (s : ℝ) : ℝ≥0∞ :=
  volume {t | (t, s - t) ∈ A}

-- Fraction expressed in terms of log duration
def fraction (A : Set (ℝ × ℝ)) (y : ℝ) : ℝ≥0∞ :=
  slice A (Real.exp y) / ofReal (Real.exp y)

lemma slice_le (hA : A ⊆ Ioi 0 ×ˢ Ioi 0) (s : ℝ) :
    slice A s ≤ ofReal s :=
  calc
    _ ≤ volume (Ioo 0 s) := measure_mono (s := {t | (t, s - t) ∈ A})
      fun _ h => ⟨(hA h).1, sub_pos.mp (hA h).2⟩
    _ = _ := by rw [Real.volume_Ioo, sub_zero]

lemma fraction_props (hm : MeasurableSet A) (hA : A ⊆ Ioi 0 ×ˢ Ioi 0) :
    Measurable (fraction A) ∧ (∀ y, fraction A y ≤ 1) ∧
      ((∫⁻ y, fraction A y) = 0 ↔ volume A = 0) := by
  let D := {p : ℝ × ℝ | (p.2, p.1 - p.2) ∈ A}
  have hD : MeasurableSet D := (measurable_snd.prodMk (measurable_fst.sub measurable_snd)) hm
  have hs : Measurable (slice A) := measurable_measure_prodMk_left hD
  have hf : Measurable (fraction A) := (hs.comp Real.measurable_exp).div
    Real.measurable_exp.ennreal_ofReal
  refine ⟨hf, fun y => ENNReal.div_le_of_le_mul' (by rw [mul_one]; exact slice_le hA _), ?_⟩
  have he : (∫⁻ s, slice A s) = volume A := by
    change (∫⁻ s, volume (Prod.mk s ⁻¹' D)) = volume.prod volume A
    rw [← Measure.prod_apply hD, Measure.prod_apply_symm hD, Measure.prod_apply hm]
    exact lintegral_congr fun t => measure_preimage_add_right volume (-t) (Prod.mk t ⁻¹' A)
  rw [← he, lintegral_eq_zero_iff hf, lintegral_eq_zero_iff hs]
  constructor
  · intro h
    refine (ae_back (s := univ) Real.differentiable_exp.differentiableOn h).mono fun s hy => ?_
    rcases le_or_gt s 0 with hp | hp
    · exact le_zero_iff.mp ((slice_le hA s).trans (ENNReal.ofReal_of_nonpos hp).le)
    · have hv := ENNReal.div_eq_zero_iff.mp (hy _ (mem_univ _) (Real.exp_log hp))
      rw [Real.exp_log hp] at hv
      exact hv.resolve_right ENNReal.ofReal_ne_top
  · intro h
    have hd : DifferentiableOn ℝ Real.log (Ioi 0) :=
      fun _ hx => (Real.differentiableAt_log (mem_Ioi.mp hx).ne').differentiableWithinAt
    exact (ae_back hd h).mono fun y hy =>
      ENNReal.div_eq_zero_iff.mpr (.inl (hy _ (Real.exp_pos _) (Real.log_exp y)))

/-! ### Covariance of explosive growth laws -/

open Asymptotics

section Lims

variable {F : Filter ℝ} {v w : ℝ → ℝ}

lemma extremes_le [F.NeBot] (h : w ~[F] v) (hv : ∀ᶠ t in F, 0 ≤ v t) :
    liminf (fun t => (v t : EReal)) F ≤ liminf (fun t => (w t : EReal)) F ∧
    limsup (fun t => (v t : EReal)) F ≤ limsup (fun t => (w t : EReal)) F := by
  obtain ⟨φ, hp, he⟩ := h.exists_eq_mul
  have hv' : ∀ᶠ t in F, 0 ≤ (v t : EReal) := hv.mono fun _ ht => EReal.coe_nonneg.mpr ht
  have hl := EReal.tendsto_coe.mpr hp
  rw [EReal.coe_one] at hl
  have hφ := hl.eventually (le_mem_nhds zero_lt_one)
  have eq : (fun t => (w t : EReal)) =ᶠ[F]
      (fun t => (v t : EReal)) * (fun t => (φ t : EReal)) :=
    he.mono fun t ht => by simp only [ht, Pi.mul_apply, EReal.coe_mul]; rw [mul_comm]
  have a := EReal.le_liminf_mul hv' hφ
  have b := EReal.le_limsup_mul hv'.frequently hφ
  rw [hl.liminf_eq, mul_one] at a b
  rw [liminf_congr eq, limsup_congr eq]
  exact ⟨a, b⟩

lemma log_equiv {a : ℝ} (ha : 0 < a) (hv : Tendsto v F atTop)
    (h : w =ᶠ[F] fun t => a * v t) :
    Real.log ∘ w ~[F] Real.log ∘ v := by
  have hv' := Real.tendsto_log_atTop.comp hv
  have he := hv'.eventually (eventually_gt_atTop 0)
  apply (isEquivalent_iff_tendsto_one (he.mono fun _ ht => ht.ne')).mpr
  have ht := (tendsto_const_nhds (x := Real.log a)).div_atTop hv' |>.add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [h, he, hv.eventually (eventually_gt_atTop 0)] with t he hp hq
  simp only [Function.comp_apply, Pi.div_apply] at hp ⊢
  rw [he, Real.log_mul ha.ne' hq.ne', add_div, div_self hp.ne']

end Lims

variable {n d : ℕ} {m : Mass (Fin n)} {g : Side → Option Law}

def Valid (n d : ℕ) (g : Side → Option Law) :=
  ∀ s, ∀ l ∈ g s, l.Valid n (explInterior n d) False

@[expose] public def Rescaled (m : Mass (Fin n)) (s : Side) (y x : Phase (Fin n) d) :=
  ∃ (u : ℝ ≃ ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧
    map u ((m.vf d).endFilter s y) = (m.vf d).endFilter s x ∧
    (m.endDiam s y =ᶠ[(m.vf d).endFilter s y] fun t => a * m.endDiam s x (u t)) ∧
    (m.endScale s y =ᶠ[(m.vf d).endFilter s y] fun t => b * m.endScale s x (u t))

variable {s : Side} {x y : Phase (Fin n) d} {t a : ℝ}

public lemma Rescaled.symm (h : Rescaled m s y x) : Rescaled m s x y := by
  obtain ⟨u, a, b, ha, hb, e, hd, hs⟩ := h
  refine ⟨u.symm, a⁻¹, b⁻¹, inv_pos.mpr ha, inv_pos.mpr hb, ?_, ?_, ?_⟩
  · rw [← e, map_map, u.symm_comp_self, map_id]
  · rw [← e]
    exact eventually_map.mpr (hd.mono fun t ht => by
      simp only [Equiv.symm_apply_apply, ht, inv_mul_cancel_left₀ ha.ne'])
  · rw [← e]
    exact eventually_map.mpr (hs.mono fun t ht => by
      simp only [Equiv.symm_apply_apply, ht, inv_mul_cancel_left₀ hb.ne'])

public lemma Rescaled.powers (h : Rescaled m s y x) (hx : m.Anomalous s x) :
    m.lowerPower s y = m.lowerPower s x ∧ m.upperPower s y = m.upperPower s x := by
  obtain ⟨u, a, b, ha, hb, hu, hd, hs⟩ := h
  let D := m.endDiam s x ∘ u
  let T := m.endScale s x ∘ u
  have hD : Tendsto D _ atTop := hx.tendsto_diameter.comp hu.le
  have hT : Tendsto T _ atTop := (m.endScale_tendsto s x).comp hu.le
  have hL := log_equiv ha hD hd
  have heq : m.power s y ~[(m.vf d).endFilter s y] m.power s x ∘ u :=
    hL.div (log_equiv hb hT hs)
  have hp := (hD.eventually (eventually_ge_atTop 1)).and (hT.eventually (eventually_ge_atTop 1))
  have hp' : ∀ᶠ t in (m.vf d).endFilter s y, 0 ≤ (m.power s x ∘ u) t :=
    hp.mono fun _ ht => div_nonneg (Real.log_nonneg ht.1) (Real.log_nonneg ht.2)
  obtain ⟨hi, hj⟩ := extremes_le heq hp'
  obtain ⟨hi', hj'⟩ := extremes_le heq.symm (heq.eventually_nonneg hp')
  constructor
  · rw [Mass.lowerPower, Mass.lowerPower, ← hu, ← liminf_comp]
    exact hi'.antisymm hi
  · rw [Mass.upperPower, Mass.upperPower, ← hu, ← limsup_comp]
    exact hj'.antisymm hj

lemma scale_pow {F : Filter ℝ} {T T' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hT : Tendsto T F atTop) (hs : T' =ᶠ[F] fun t => b * T t) (β : ℝ) :
    (fun t => T' t ^ β) =ᶠ[F] fun t => b ^ β * T t ^ β := by
  filter_upwards [hs, hT.eventually (eventually_ge_atTop 0)] with t he ht
  rw [he]; exact Real.mul_rpow hb.le ht

public lemma Rescaled.theta (h : Rescaled m s y x) {β : ℝ}
    (hv : m.endDiam s x =Θ[(m.vf d).endFilter s x] fun t => m.endScale s x t ^ β) :
    m.endDiam s y =Θ[(m.vf d).endFilter s y] fun t => m.endScale s y t ^ β := by
  obtain ⟨u, a, b, ha, hb, hu, hd, hs⟩ := h
  have hT := (m.endScale_tendsto s x).comp hu.le
  apply hd.isTheta.trans
  refine IsTheta.trans ?_ (scale_pow hb hT hs β).symm.isTheta
  rw [isTheta_const_mul_left ha.ne', isTheta_const_mul_right (Real.rpow_pos_of_pos hb β).ne']
  exact ⟨hv.1.comp_tendsto hu.le, hv.2.comp_tendsto hu.le⟩

lemma Rescaled.law (H : Rescaled m s y x) {l : Law}
    (hl : l.Valid n (explInterior n d) False) (hx : m.Explosive s x)
    (h : l.Holds m s x) :
    l.Holds m s y := by
  obtain ⟨hlow, hupp, hr⟩ := h
  obtain ⟨e, e'⟩ := H.powers (.inr hx)
  refine ⟨e.trans hlow, e'.trans hupp, ?_⟩
  cases l with
  | unbounded => trivial
  | exp | doubleExp => exact hl.2.elim
  | finite => exact fun h => H.theta (hr h)
  | stretched β =>
    obtain ⟨u, a, b, ha, hb, hu, hd, hs⟩ := H
    have hL := log_equiv ha (hx.2.2.comp hu.le) hd
    have hT := (m.endScale_tendsto s x).comp hu.le
    obtain ⟨c, hc, h⟩ := hr
    refine ⟨_, div_pos hc (Real.rpow_pos_of_pos hb β), ?_⟩
    exact (hL.div (scale_pow hb hT hs β).isEquivalent).symm.tendsto_nhds
      (((h.comp hu.le).div_const (b ^ β)).congr fun t => by
        simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, Function.comp_apply, mul_assoc]; rfl)

public lemma rescaled_shift (he : m.Explosive s x) (ht : t ∈ (m.vf d).times x) :
    Rescaled m s ((m.vf d).flow t x) x := by
  have he' := (Mass.explosive_flow ht).mpr he
  refine ⟨Equiv.addRight (s.time t), 1, 1, zero_lt_one, zero_lt_one,
    (m.vf d).map_endFilter s ht, ?_, ?_⟩
  · filter_upwards [(m.vf d).eventually_time_mem_times s he'.1] with u hu
    rw [Equiv.coe_addRight, Mass.endDiam, Mass.endDiam, Side.time_add, Side.time_time, one_mul,
        ((m.vf d).flow_add_pair ht hu.2).2]
  · refine Eventually.of_forall fun u => ?_
    simp only [Mass.endScale, Equiv.coe_addRight]
    rw [ite_eq_right he'.2.1, ite_eq_right he.2.1, one_mul,
        (m.vf d).toReal_life_flow he.2.1 ht, add_comm u, ← sub_sub]

public lemma rescaled_similarity (ha : 0 < a) :
    Rescaled m s (similarity a x) x := by
  have hp := pow_pos ha 3
  have hb := inv_pos.mpr hp
  refine ⟨Equiv.mulLeft₀ _ hb.ne', a ^ 2, if (m.vf d).life s x = ∞ then a ^ 3 else (a ^ 3)⁻¹, ?_⟩
  rw [Equiv.mulLeft₀_apply]
  refine ⟨pow_pos ha 2, by split <;> assumption, ?_, ?_, ?_⟩
  · rw [VF.endFilter, VF.endFilter, map_mul_endFilter hb, m.life_similarity ha, ← mul_assoc,
        ← ENNReal.ofReal_mul hb.le, inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]
  · refine Eventually.of_forall fun u => ?_
    have eq : s.time u / a ^ 3 = s.time ((a ^ 3)⁻¹ * u) := by
      rw [div_eq_inv_mul]; cases s <;> simp [Side.time]
    simp only [Mass.endDiam, m.flow_similarity ha, eq, similarity_fst, diameter_smul,
      abs_of_pos (pow_pos ha 2)]
  · refine Eventually.of_forall fun u => ?_
    simp only [Mass.endScale, m.life_similarity ha, ENNReal.mul_eq_top,
      ne_eq, (ENNReal.ofReal_pos.mpr hp).ne', not_false_eq_true, ENNReal.ofReal_ne_top,
      true_and, false_and, or_false]
    split
    · rw [mul_inv_cancel_left₀ hp.ne']
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ← mul_inv, mul_sub,
        mul_inv_cancel_left₀ hp.ne']

public lemma Rescaled.theta_exp (h : Rescaled m s y x)
    (hv : ∃ c : ℝ, 0 < c ∧
      m.endDiam s x =Θ[(m.vf d).endFilter s x] fun t => Real.exp (c * m.endScale s x t)) :
    ∃ c : ℝ, 0 < c ∧
      m.endDiam s y =Θ[(m.vf d).endFilter s y] fun t => Real.exp (c * m.endScale s y t) := by
  obtain ⟨u, a, b, ha, hb, hu, hd, hs⟩ := h
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨c / b, div_pos hc hb, hd.isTheta.trans ?_⟩
  rw [isTheta_const_mul_left ha.ne']
  refine IsTheta.trans ⟨hv.1.comp_tendsto hu.le, hv.2.comp_tendsto hu.le⟩ (EventuallyEq.isTheta ?_)
  filter_upwards [hs] with t ht
  simp only [Function.comp_apply, ht, ← mul_assoc, div_mul_cancel₀ _ hb.ne']

/-- A Borel family of two-ended explosions invariant by time translations
and similarity. -/
public structure Invariant (m : Mass (Fin n)) (S : Set (Phase (Fin n) d)) : Prop where
  meas : MeasurableSet S
  expl ⦃x : Phase (Fin n) d⦄ : x ∈ S → ∀ s, m.Explosive s x
  shift ⦃x : Phase (Fin n) d⦄ ⦃t : ℝ⦄ : x ∈ S → t ∈ (m.vf d).times x → (m.vf d).flow t x ∈ S
  scale ⦃x : Phase (Fin n) d⦄ ⦃a : ℝ⦄ : x ∈ S → 0 < a → similarity a x ∈ S

variable {S : Set (Phase (Fin n) d)}

lemma Invariant.sim_image (h : Invariant m S) (ha : 0 < a) : similarity a '' S = S := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hx => h.scale hx ha) fun x hx => ?_
  refine ⟨_, h.scale hx (inv_pos.mpr ha), ?_⟩
  rw [similarity_similarity, mul_inv_cancel₀ ha.ne', similarity_one]

lemma selected_galilean (w : V d × V d) :
    galilean w x ∈ selected m g ↔ x ∈ selected m g := by
  apply forall_congr' fun s => ?_
  have h := m.sameEnd_galilean s x w
  simp only [h.explosive, Law.Holds, h.lowerPower, h.upperPower, h.endDiam, h.endScale,
    VF.endFilter, h.life]

lemma measurable_selected : MeasurableSet (selected (d := d) m g) := by
  rw [selected, ofPred_forall]
  refine MeasurableSet.iInter fun s => ?_
  rw [ofPred_and]
  refine (m.measurableSet_explosive s).inter ?_
  cases g s with
  | none => simp
  | some l => simpa using l.measurableSet_holds (d := d) m s

lemma invariant_selected (hg : Valid n d g) :
    Invariant m (selected (d := d) m g) where
  meas := measurable_selected
  expl _ hx s := (hx s).1
  shift x t hx ht s := by
    obtain ⟨he, hl⟩ := hx s
    exact ⟨(Mass.explosive_flow ht).mpr he, fun l h =>
      (rescaled_shift he ht).law (hg s l h) he (hl l h)⟩
  scale x a hx ha s := by
    obtain ⟨he, hl⟩ := hx s
    exact ⟨(Mass.explosive_similarity ha).mpr he, fun l h =>
      (rescaled_similarity ha).law (hg s l h) he (hl l h)⟩

/-! ## Averaging over time origins -/

lemma transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (X : VF E) (μ : Measure E) [SFinite μ]
    (hc : ∀ t, Carries μ μ (X.flow t) (X.source t))
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ t in X.times x, f (X.flow t x) ∂volume ∂μ) =
      ∫⁻ y, f y * volume (X.times y) ∂μ := by
  have swap (w : ℝ × E → ℝ≥0∞) (hw : Measurable w) :
      (∫⁻ x, ∫⁻ t in X.times x, w (t, x) ∂volume ∂μ) =
        ∫⁻ t, ∫⁻ x in X.source t, w (t, x) ∂μ := by
    let F := X.domain.indicator w
    calc
      _ = ∫⁻ x, ∫⁻ t, F (t, x) ∂volume ∂μ :=
        lintegral_congr fun x => (lintegral_indicator (X.isOpen_times x).measurableSet _).symm
      _ = ∫⁻ t, ∫⁻ x, F (t, x) ∂μ :=
        (lintegral_lintegral_swap (f := fun t x => F (t, x))
          (hw.indicator X.isOpen_domain.measurableSet).aemeasurable).symm
      _ = _ := lintegral_congr fun t => lintegral_indicator (X.isOpen_source t).measurableSet _
  simp_rw [← setLIntegral_const]
  refine (swap (fun p => f (X.flow p.1 p.2)) (hf.comp X.measurable_flow)).trans
    (Eq.trans ?_ (swap (fun p => f p.2) (hf.comp measurable_snd)).symm)
  refine Eq.trans ?_ (lintegral_neg_eq_self _)
  apply lintegral_congr
  intro t
  dsimp only
  rw [← (hc t).lintegral_image, (X.bijOn_flow t).image_eq]

def duration (m : Mass (Fin n)) (x : Phase (Fin n) d) :=
  (lifetimes m x).1 + (lifetimes m x).2

lemma measurable_lifetimes : Measurable (lifetimes (d := d) m) :=
  ((m.vf d).measurable_life _).ennreal_toReal.prodMk
    ((m.vf d).measurable_life _).ennreal_toReal

lemma measurable_duration : Measurable (duration (d := d) m) :=
  measurable_lifetimes.fst.add measurable_lifetimes.snd

lemma life_pos (hx : ∀ s, m.Explosive s x) (s : Side) :
    0 < ((m.vf d).life s x).toReal :=
  ENNReal.toReal_pos ((m.vf d).life_pos s (hx s).1).ne' (hx s).2.1

lemma duration_pos (hx : ∀ s, m.Explosive s x) : 0 < duration m x :=
  add_pos (life_pos hx _) (life_pos hx _)

lemma times_eq (hx : ∀ s, m.Explosive s x) :
    (m.vf d).times x = Ioo (-(lifetimes m x).1) (lifetimes m x).2 := by
  have h (s) (u) : ofReal u < (m.vf d).life s x ↔ u < ((m.vf d).life s x).toReal :=
    by rw [← ENNReal.ofReal_lt_ofReal_iff (life_pos hx s),
      ENNReal.ofReal_toReal (hx s).2.1]
  ext t
  rw [VF.mem_times_iff, mem_Ioo, and_comm, neg_lt]
  exact and_congr (h .past _) (h .future _)

-- Time-average identity.
lemma average (hm : m.Pos) (H : Invariant m S)
    (hA : MeasurableSet A) (hq : A ⊆ Ioi 0 ×ˢ Ioi 0)
    (l : Level d) :
    m.vol l (S ∩ lifetimes m ⁻¹' A) =
      ∫⁻ x in S, fraction A (Real.log (duration m x)) ∂m.vol l := by
  let X := m.vf d
  let B := S ∩ lifetimes m ⁻¹' A
  have hB : MeasurableSet B := H.meas.inter (measurable_lifetimes hA)
  let f := B.indicator (fun y => (ofReal (duration m y))⁻¹)
  have hf : Measurable f := measurable_duration.ennreal_ofReal.inv.indicator hB
  refine Eq.trans ?_ ((transport X _ (hm.carries_flow l) hf).symm.trans ?_)
  · rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun y => ?_
    by_cases h : y ∈ B
    · rw [indicator_of_mem h, show f y = _ from indicator_of_mem h _,
        show X.times y = _ from times_eq (H.expl h.1), Real.volume_Ioo, sub_neg_eq_add, add_comm]
      exact (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (duration_pos (H.expl h.1))).ne'
        ENNReal.ofReal_ne_top).symm
    · simp only [f, indicator_of_notMem h, zero_mul]
  rw [← lintegral_indicator H.meas]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator (X.isOpen_times x).measurableSet]
  by_cases hx : x ∈ S
  swap
  · rw [indicator_of_notMem hx, ← lintegral_zero]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ X.times x
    · rw [indicator_of_mem ht]
      apply indicator_of_notMem
      intro h
      obtain ⟨ht', he⟩ := X.neg_pair ht
      exact hx (he ▸ H.shift h.1 ht')
    · rw [indicator_of_notMem ht]
  rw [indicator_of_mem hx]
  let p := (lifetimes m x).1
  let D₀ := duration m x
  let D := {u | (u, D₀ - u) ∈ A}
  have hD : MeasurableSet D := (measurable_id'.prodMk (measurable_const.sub measurable_id')) hA
  calc
    _ = ∫⁻ t, D.indicator (fun _ => (ofReal D₀)⁻¹) (p + t) := by
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ X.times x
      swap
      · rw [indicator_of_notMem ht, indicator_of_notMem]
        intro h
        have hu : 0 < p + t := (hq h).1
        have hv : 0 < D₀ - (p + t) := (hq h).2
        apply ht
        rw [show X.times x = _ from times_eq (H.expl hx)]
        refine ⟨neg_lt_iff_pos_add'.mpr hu, ?_⟩
        exact lt_of_add_lt_add_left (sub_pos.mp hv)
      have he : lifetimes m (X.flow t x) = (p + t, D₀ - (p + t)) := by
        dsimp only [lifetimes, X, D₀, duration, p]
        rw [X.toReal_life_flow (H.expl hx _).2.1 ht, X.toReal_life_flow (H.expl hx _).2.1 ht]
        simp only [X, Side.time, sub_neg_eq_add, add_sub_add_left_eq_sub]
      have hsel : X.flow t x ∈ S := H.shift hx ht
      have hmD : X.flow t x ∈ B ↔ p + t ∈ D := by
        simp only [B, mem_inter_iff, hsel, true_and, mem_preimage, he]
        rfl
      rw [indicator_of_mem ht]
      by_cases h : p + t ∈ D
      · unfold f
        rw [indicator_of_mem h, indicator_of_mem (hmD.mpr h)]
        rw [duration, he]
        simp only [add_sub_cancel]
      · unfold f
        rw [indicator_of_notMem h, indicator_of_notMem (mt hmD.mp h)]
    _ = _ := by
      rw [lintegral_add_left_eq_self, lintegral_indicator hD, setLIntegral_const,
          fraction, Real.exp_log (duration_pos (H.expl hx)), div_eq_mul_inv, mul_comm]
      rfl

/-! ## Dilation -/

lemma log_duration_sim (ha : 0 < a) (hx : ∀ s, m.Explosive s x) :
    Real.log (duration m (similarity a x)) =
      Real.log (duration m x) + 3 * Real.log a := by
  have h : duration m (similarity a x) = a ^ 3 * duration m x := by
    simp only [duration, lifetimes, m.life_similarity ha, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.le 3), mul_add]
  rw [h, Real.log_mul (pow_pos ha 3).ne' (duration_pos hx).ne', Real.log_pow, add_comm]
  rfl

/-- Square-window density hypothesis used to give infinite volume in every
interval of durations. -/
@[expose] public def Squares (m : Mass (Fin n)) (l : Level d) (S : Set (Phase (Fin n) d)) :=
  ∀ I : Set ℝ, MeasurableSet I → I ⊆ Ioi 0 → 0 < volume I →
    m.vol l (S ∩ lifetimes m ⁻¹' (I ×ˢ I)) = ∞

lemma dense_duration (H : Invariant m S) (l : Level d) (hs : Squares m l S)
    (u v : ℝ) (huv : u < v) :
    (m.vol l).restrict S ((Real.log ∘ duration m) ⁻¹' Ioo u v) = ∞ := by
  let I := Ioo (Real.exp u / 2) (Real.exp v / 2)
  rw [Measure.restrict_apply' H.meas]
  apply top_unique
  rw [← hs I measurableSet_Ioo (fun _ h => lt_trans (by positivity) h.1)
    (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr
      ((div_lt_div_iff_of_pos_right zero_lt_two).mpr (Real.exp_lt_exp.mpr huv))))]
  apply measure_mono
  rintro x ⟨hx, h₁, h₂⟩
  have hp := duration_pos (H.expl hx)
  exact ⟨⟨(Real.lt_log_iff_exp_lt hp).mpr
    ((add_halves _).symm.trans_lt (add_lt_add h₁.1 h₂.1)),
    (Real.log_lt_iff_lt_exp hp).mpr
      ((add_lt_add h₁.2 h₂.2).trans_eq (add_halves _))⟩, hx⟩

lemma selected_squares (hn : 6 ≤ n) (hg : Valid n d g) (l : Level d)
    (hr : RealizationAt m l) :
    Squares m l (selected m g) := by
  intro I hm hsub hv
  let p (s : Side) := Prescription.explosive ((g s).getD (.stretched 1)) I
  have hp (s : Side) : (p s).Valid n d := by
    refine ⟨?_, hsub, hm, hv⟩
    cases e : g s with
    | none => exact ⟨hn, zero_lt_one, isAlgebraic_one⟩
    | some l => exact hg s l e
  apply top_unique
  rw [← hr _ _ (hp .past) (hp .future)]
  apply measure_mono
  intro x hx
  have hs (s) : (p s).Holds m s x := by
    cases s
    · exact hx.2
    · exact hx.1
  have he : x ∈ selected m g := by
    intro s
    obtain ⟨he, hl, _⟩ := hs s
    refine ⟨he, fun l h => ?_⟩
    rw [show g s = some l from h] at hl
    exact hl
  exact ⟨he, (hs .past).2.2, (hs .future).2.2⟩

public lemma dilate (hm : m.Pos) (H : Invariant m S)
    (hA : MeasurableSet A) (hq : A ⊆ Ioi 0 ×ˢ Ioi 0)
    (l : Level d) (hr : volume A ≠ 0 → Squares m l S) :
    ∀ᵐ a : ℝ, 0 < a →
      m.vol (l.scale a) (S ∩ lifetimes m ⁻¹' A) = volume A * ∞ := by
  obtain ⟨hf, hb, hv⟩ := fraction_props hA hq
  have ht := translate (Real.measurable_log.comp measurable_duration) hf hb hv
    (fun h => dense_duration H l (hr h))
  have hd : DifferentiableOn ℝ (fun t : ℝ => Real.exp (t / 3)) univ :=
    (differentiable_id.div_const _).exp.differentiableOn
  refine (ae_back hd ht).mono fun a ht ha => ?_
  have he := ht (3 * Real.log a) (mem_univ _) (by
    rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num), Real.exp_log ha])
  have hs := m.transform_similarity l ha
  have hc := hs.carries_vol.mono H.meas (subset_univ _)
  have move := hc.lintegral_image (fun x => fraction A (Real.log (duration m x)))
  rw [H.sim_image ha] at move
  rw [average hm H hA hq, move, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  refine Eq.trans (congrArg (_ * ·) (Eq.trans (setLIntegral_congr_fun H.meas
    (fun x hx => congrArg _ (log_duration_sim ha (H.expl hx)))) he)) ?_
  rw [mul_left_comm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs.pos).ne']

/-! ## Returning to laboratory levels

Here we use the joint-level disintegration directly, rather than via
centered energy rays. It suffices to have the result on a.e. centered joint:
the centered joint parameters mix absolutely continuously even on a fixed
lab joint. Fubini converts the result on a.e. dilate of each joint to just
such a statement.
-/

lemma pick_pos {P : ℝ → Prop} (h : ∀ᵐ a, P a) : ∃ a, 0 < a ∧ P a :=
  let hp : ∃ᵐ a : ℝ, 0 < a := frequently_ae_iff.mpr (by change volume (Ioi _) ≠ 0; simp)
  (hp.and_eventually h).exists

/-- If a property of centered joint parameters holds on almost every
dilate of each joint, then it holds almost everywhere. -/
public lemma ae_joint {M : ℝ × Biv d → Prop} (hM : MeasurableSet {p | M p})
    (h : ∀ p : ℝ × Biv d, ∀ᵐ a : ℝ, 0 < a → M (p.1 / a ^ 2, a • p.2)) :
    ∀ᵐ p, M p := by
  let scale (a : ℝ) (p : ℝ × Biv d) := (p.1 / a ^ 2, a • p.2)
  have h' : ∀ᵐ a, ∀ᵐ p, 0 < a → M (scale a p) := by
    rw [Measure.ae_ae_comm]
    · exact Eventually.of_forall h
    · refine (measurable_fst measurableSet_Ioi).imp (hM.preimage ?_)
      exact (measurable_snd.fst.div (measurable_fst.pow_const _)).prodMk
        (measurable_fst.smul measurable_snd.snd)
  obtain ⟨a, ha, h⟩ := pick_pos h'
  have hd : Differentiable ℝ (scale a) := by
    unfold scale
    simp only [div_eq_mul_inv]
    exact (differentiable_fst.mul_const _).prodMk ((differentiable_const a).smul differentiable_snd)
  refine (ae_back (s := univ) hd.differentiableOn h).mono fun p hp => ?_
  have e : scale a (p.1 * a ^ 2, a⁻¹ • p.2) = p :=
    Prod.ext (mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')) (smul_inv_smul₀ ha.ne' _)
  exact e ▸ hp _ (mem_univ _) e ha

/-- Conclusion using Theorem B only for the positive-area assertion.
In particular taking a null target gives an unconditional proof. -/
public theorem conclusion_of (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (hg : ∀ s, ∀ r ∈ g s, r.Valid n (explInterior n d) False)
    (hA : MeasurableSet A) (hq : A ⊆ Ioi 0 ×ˢ Ioi 0)
    (hr : volume A ≠ 0 → Realization)
    (l : Level d) : Conclusion m g A l := by
  let B := selected m g ∩ (lifetimes (d := d) m ⁻¹' A)
  have hB : MeasurableSet B := measurable_selected.inter (measurable_lifetimes hA)
  have dil (l : Level d) := dilate hm (invariant_selected hg) hA hq l
    (fun h => selected_squares hn hg l (Realization.anyMass (hr h) l (by omega) hd hm))
  refine ⟨hB, ?_, dil l⟩
  rintro (hl | hl)
  swap
  · obtain ⟨a, ha, h⟩ := pick_pos (dil l)
    have e : l.scale a = l := by rcases hl with rfl | rfl | rfl <;> simp [Level.scale]
    exact e ▸ h ha
  have gal (w) : galilean w ⁻¹' B = B := by
    ext x
    simp only [B, mem_inter_iff, mem_preimage, selected_galilean, lifetimes, m.life_galilean]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdil : ∀ᵐ p : ℝ × Biv d, m.vol (.joint p.1 p.2) B = volume A * ∞ :=
    ae_joint (measurableSet_eq_fun (m.measurable_vol_joint hB) measurable_const)
      fun p => dil (.joint p.1 p.2)
  have hae := ae_of_ae_map (Trunk.measurable_energy.prodMk Trunk.measurable_angular).aemeasurable
    (hdil.filter_mono (l.map_base_absolutelyContinuous hd hl).ae_le)
  rw [hm.vol_disintegrate hd l hB]
  simp_rw [gal]
  rw [lintegral_congr_ae hae, lintegral_const, mul_assoc, ENNReal.top_mul l.base_pos.ne']

end Dilation

public theorem Realization.twoLifetimes (h : Realization) : TwoLifetimes := by
  intro n d m hn hd hm g hg A hA hq l
  exact Dilation.conclusion_of hn hd hm hg hA hq (fun _ => h) l

end OAI.MathematicalPhysics.NewtonianGravity.One
