module

public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.Volume
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.One.Units

/-!
# Volume of high-speed trajectories (Paper I)

Statement of the theorem for four and five arbitrary positive masses.
Here we work with collision-free centered phase volume and its regular
conditionals: prescribing energy, angular momentum, or both, as in
“Volume of high-speed trajectories.” Our exponent in the spatial
five-body case is 1/28 (stronger than taking c < 10/377); the bound
in the planar five-body case is O(1/log W), likewise stronger.

The bound concerns speeds at *any* ordinary time in the given window,
not necessarily a survivor through the whole window.

Final argument of Paper I § “High speeds in bounded time” and following sections.
Input (`CountSpec`): the forward bounds on **all** centered regular joint volumes,
uniformly in both prescribed values; total mass one; one speed threshold per scale.

* `joint_forward`, `joint_bound`: choose the scale as a function of requested speed,
  change units to allow arbitrary total mass, reverse velocities to cover the past as well.
* `marginal_bounds`, `all_centered`: to prescribe fewer integrals, first disintegrate on the
  base (here centered phase volume) to bound the volume per energy-angular-momentum box.
  The rank lemma makes this step lossless. For each marginal we then narrow the slab in
  its constraint; on open sets this gives the bound **at every value**, not just a.e.
* `tail`: apply that procedure on an open neighborhood of the compact launch set,
  intersected with the (open) high-speed event.
* Finally Borel-measure nullity of finite lifetimes follows by letting speed tend to
  infinity on each compact neighborhood, and using compact-set continuation.

See Count for the final proof.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux

open Filter MeasureTheory Set

@[expose] public section

/-- Some particle has speed greater than `W` at a time in `I`.
Of course this includes only times on the ordinary trajectory. -/
def Fast {ι : Type} [Fintype ι] {d : ℕ} (m : Mass ι)
    (I : Set ℝ) (W : ℝ) (z : Phase ι d) : Prop :=
  ∃ t ∈ I, t ∈ (m.vf d).times z ∧ ∃ i, W < ‖((m.vf d).flow t z).2 i‖

variable {n d : ℕ}

/-- Centered conditional with only angular momentum prescribed. Same
conventions as for `m.vol (.joint E J)` etc., on the regular part of
the prescribed level (including center variables in the constraints). -/
def angular (m : Mass (Fin n)) (J : Biv d) : Measure (Phase (Fin n) d) :=
  m.scaling d • (fiberVol (fun z => (m.com z, m.J z)) (0, J)).restrict ordinary

open scoped FastNormed FastBox FastVolume in
/-- Jacobi-coordinate interpretation for the angular measure in
the high-speed theorem, analogous to `Jacobi.vol_joint`. -/
theorem angular_eq_map {κ : Type} [Fintype κ]
    (j : Jacobi (Fin n) κ) {m : Mass (Fin n)} (hm : m.Pos) (J : Biv d) :
    angular m J = Measure.map (j.write m)
      ((fiberVol (m.J ∘ j.write m) J).restrict (j.dom m d)) :=
  j.fiberVol_com hm (fun _ _ => m.contDiff_J.contDiffAt) J

/-- One of the centered volumes. -/
inductive Centered (m : Mass (Fin n)) : Measure (Phase (Fin n) d) → Prop where
  | phase : Centered m (m.vol .centered)
  | energy (E : ℝ) : Centered m (m.vol (.energy E))
  | angularMomentum (J : Biv d) : Centered m (angular m J)
  | joint (E : ℝ) (J : Biv d) : Centered m (m.vol (.joint E J))

def decay (n d : ℕ) (W : ℝ) : ℝ :=
  if n = 4 then
    if d = 2 then W ^ (-1 / 7 : ℝ) else W ^ (-1 / 2 : ℝ)
  else
    if d = 2 then (Real.log W)⁻¹ else W ^ (-1 / 28 : ℝ)

/-- For fixed masses; `K` need not be restricted to centered states,
as the measures already are. -/
structure HighSpeedsAt (d : ℕ) (m : Mass (Fin n)) : Prop where
  tail {K : Set (Phase (Fin n) d)} (hk : IsCompact K) (ord : K ⊆ ordinary)
      (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop, ∀ ν, Centered m ν →
      ν {z ∈ K | Fast m (Set.Icc (-T) T) W z} ≤ ENNReal.ofReal (C * decay n d W)
  complete (ν) (h : Centered m ν) : ∀ᵐ z ∂ν, ∀ s, (m.vf d).life s z = ⊤

def HighSpeeds : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)}, n = 4 ∨ n = 5 → d = 2 ∨ d = 3 →
    m.Pos → HighSpeedsAt d m

theorem HighSpeeds.ae_joint (h : HighSpeeds) {m : Mass (Fin n)}
    (hn : n = 4 ∨ n = 5) (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (e : ℝ) (j : Biv d) :
    ∀ᵐ z ∂m.vol (.joint e j), ∀ s, (m.vf d).life s z = ⊤ :=
  (h hn hd hm).complete _ (.joint e j)

open Real in
/-- In particular we have the bounds stated in the manuscript. -/
theorem HighSpeedsAt.tail_paper {m : Mass (Fin n)} (h : HighSpeedsAt d m)
    {K : Set (Phase (Fin n) d)} (hk : IsCompact K) (ord : K ⊆ ordinary)
    {T : ℝ} (hT : 0 < T) {c : ℝ} (hc : c < 10 / 377) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℝ in atTop, ∀ ν, Centered m ν →
      ν {z ∈ K | Fast m (Set.Icc (-T) T) W z} ≤ ENNReal.ofReal (C *
        if n = 4 then (if d = 2 then W ^ (-1 / 7 : ℝ) else W ^ (-1 / 2 : ℝ))
        else if d = 2 then ((log (log W)) ^ (2 : ℕ))⁻¹ else W ^ (-c)) := by
  obtain ⟨C, hC, ht⟩ := h.tail hk ord T hT
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht, eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    tendsto_log_atTop.eventually (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).eventuallyLE]
    with W h hW hlog hle ν hν
  refine (h ν hν).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
  unfold decay
  split
  · exact le_rfl
  split
  · rw [rpow_two, rpow_one, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (zero_lt_one.trans hlog).le] at hle
    exact inv_anti₀ (pow_pos (log_pos hlog) _) hle
  · exact rpow_le_rpow_of_exponent_le hW ((show (-1 : ℝ) / 28 ≤ -(10 / 377) by norm_num).trans
      (neg_le_neg hc.le))

/-!
## Fast-orbit count on a prescribed joint

Interface within `Flux/` to the quantitative estimate. Here for convenience
the speed threshold is a power of an auxiliary real `x`:

 n | d | threshold | cost
---|---|-----------|-----
 4 | 2 | x²⁸ | x⁻⁴
 4 | 3 | x¹⁶ | x⁻⁸
 5 | 2 | x⁴⁸ | (log x)⁻¹
 5 | 3 | x²⁸ | x⁻¹

The same constant works for all prescribed energies and angular momenta.
The last two lines are stronger than the range in the manuscript theorem.
-/

def threshold (n d : ℕ) (x : ℝ) : ℝ :=
  if n = 4 then (if d = 2 then x ^ 28 else x ^ 16)
  else if d = 2 then x ^ 48 else x ^ 28

def rate (n d : ℕ) (x : ℝ) : ℝ :=
  if n = 4 then (if d = 2 then (x ^ 4)⁻¹ else (x ^ 8)⁻¹)
  else if d = 2 then (Real.log x)⁻¹ else x⁻¹

/-- Uniform estimate for reaching a large speed within time `T`. -/
def CountSpec : Prop :=
  ∀ {n d : ℕ}, n = 4 ∨ n = 5 → d = 2 ∨ d = 3 →
  ∀ {m : Mass (Fin n)}, m.Pos → m.total = 1 →
  ∀ {K : Set (Phase (Fin n) d)}, IsCompact K → K ⊆ ordinary →
  ∀ {T : ℝ}, 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, ∀ e j,
      m.vol (.joint e j) {z ∈ K | Fast m (Set.Icc 0 T) (threshold n d x) z}
        ≤ ENNReal.ofReal (C * rate n d x)

end

open scoped Topology ENNReal FastNormed FastBox FastVolume

/-! ## Reparametrizing the thresholds -/

def Compatible (threshold rate decay : ℝ → ℝ) : Prop :=
  Tendsto decay atTop (𝓝 0) ∧
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ x : ℝ → ℝ, Tendsto x atTop atTop ∧
    ∀ᶠ W in atTop, threshold (x W) ≤ a * W ∧ rate (x W) ≤ C * decay W

lemma power_case (k p : ℕ) (r : ℝ) (hk : 0 < k) (hr : r < 0)
    (e : r = -((k : ℝ)⁻¹ * p)) :
    Compatible (fun x => x ^ k) (fun x => (x ^ p)⁻¹) (fun W => W ^ r) := by
  refine ⟨?_, fun a ha => ⟨a ^ r, Real.rpow_pos_of_pos ha _,
    fun W => (a * W) ^ (k : ℝ)⁻¹,
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_id.const_mul_atTop ha), ?_⟩⟩
  · rw [← neg_neg r]
    exact tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with W hW
  have pos := mul_nonneg ha.le hW
  refine ⟨(Real.rpow_inv_natCast_pow pos hk.ne').le, ?_⟩
  rw [← Real.mul_rpow ha.le hW, e, Real.rpow_neg pos, Real.rpow_mul_natCast pos]

open Real in
lemma plane_case :
    Compatible (fun x => x ^ (48 : ℕ)) (fun x => (log x)⁻¹)
      (fun W => (log W)⁻¹) := by
  let b : ℝ := 1 / 96
  have hb : 0 < b := by unfold b; positivity
  refine ⟨tendsto_log_atTop.inv_tendsto_atTop, fun a ha => ⟨b⁻¹, inv_pos.mpr hb,
    _, tendsto_rpow_atTop hb, ?_⟩⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop (1 / a))] with W hW haW
  constructor
  · rw [← rpow_mul_natCast hW.le, show b * ↑(48 : ℕ) = 1 / 2 by norm_num [b],
      ← sqrt_eq_rpow]
    have le := mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp haW) (sqrt_nonneg W)
    rwa [one_mul, mul_assoc, mul_self_sqrt hW.le] at le
  · rw [log_rpow hW, mul_inv]

lemma compatible (n d : ℕ) : Compatible (threshold n d) (rate n d) (decay n d) := by
  by_cases hn : n = 4 <;> by_cases hd : d = 2 <;> unfold threshold rate decay <;>
    simp only [hn, hd, ite_true, ite_false]
  · exact power_case _ _ _ (by decide) (by norm_num) (by norm_num)
  · exact power_case _ _ _ (by decide) (by norm_num) (by norm_num)
  · exact plane_case
  · simpa only [pow_one] using (power_case 28 1 (-1 / 28)
      (by decide) (by norm_num) (by norm_num))

/-! ## Uniform bound on joint volumes -/

variable {n d : ℕ} {m : Mass (Fin n)} {K : Set (Phase (Fin n) d)} {T : ℝ}

section

variable (hc : CountSpec) (hn : n = 4 ∨ n = 5) (hd : d = 2 ∨ d = 3)
  (hm : m.Pos) (hk : IsCompact K) (ho : K ⊆ ordinary) (hT : 0 < T)

include hc hn hd hm hk ho hT

/-- Work first forward, absorbing the unit change when parametrizing the threshold. -/
lemma joint_forward :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ W in atTop, ∀ e j,
      m.vol (.joint e j) {z ∈ K | Fast m (Icc 0 T) W z} ≤
        C * ENNReal.ofReal (decay n d W) := by
  obtain ⟨m', a, hu, htot⟩ := UnitChange.normalize (by omega) hm
  obtain ⟨r, _, hvol⟩ := hu.joint d
  obtain ⟨c, cpos, bound⟩ := hc hn hd hu.mass' htot
    (hk.image (continuous_id'.const_smul a))
    (image_subset_iff.mpr fun z hz => (hu.regular z).mpr (ho hz)) hT
  obtain ⟨b, bpos, x, hx, estimates⟩ := (compatible n d).2 _ hu.pos
  refine ⟨ENNReal.ofReal r * ENNReal.ofReal (c * b),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [estimates, hx.eventually bound] with W h hW e j
  have incl : {z ∈ K | Fast m (Icc 0 T) W z} ⊆ (a • ·) ⁻¹'
      {z ∈ (a • ·) '' K | Fast m' (Icc 0 T) (threshold n d (x W)) z} := by
    rintro z ⟨hz, t, ht, htime, i, hi⟩
    refine ⟨⟨z, hz, rfl⟩, t, ht, by rwa [(hu.equations z).1], i, ?_⟩
    rw [(hu.equations z).2, Prod.smul_snd, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hu.pos.le]
    exact h.1.trans_lt (mul_lt_mul_of_pos_left hi hu.pos)
  refine (measure_mono incl).trans ?_
  rw [hvol, mul_assoc, ← ENNReal.ofReal_mul (mul_pos cpos bpos).le, mul_assoc]
  exact mul_le_mul' le_rfl ((hW _ _).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left h.2 cpos.le)))

lemma joint_bound :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ W in atTop, ∀ e j,
      m.vol (.joint e j) {z ∈ K | Fast m (Icc (-T) T) W z} ≤
        C * ENNReal.ofReal (decay n d W) := by
  obtain ⟨c, hcf, hf⟩ := joint_forward hc hn hd hm hk ho hT
  obtain ⟨c', hcb, hb⟩ := joint_forward hc hn hd hm (hk.image reversePhase.continuous)
    (image_subset_iff.mpr fun _ hz => reversePhase_mem.mpr (ho hz)) hT
  refine ⟨c + c', ENNReal.add_lt_top.mpr ⟨hcf, hcb⟩, ?_⟩
  filter_upwards [hf, hb] with W h h' e j
  have incl : {z ∈ K | Fast m (Icc (-T) T) W z} ⊆
      {z ∈ K | Fast m (Icc 0 T) W z} ∪
      reversePhase ⁻¹' {z ∈ reversePhase '' K | Fast m (Icc 0 T) W z} := by
    rintro z ⟨hz, t, ht, htime, i, hi⟩
    rcases le_total 0 t with ht' | ht'
    · exact .inl ⟨hz, t, ⟨ht', ht.2⟩, htime, i, hi⟩
    right
    refine ⟨⟨z, hz, rfl⟩, -t, ⟨neg_nonneg.mpr ht', neg_le.mp ht.1⟩, ?_, i, ?_⟩
    · rwa [Mass.times_reversePhase, neg_neg]
    · rwa [Mass.flow_reversePhase, neg_neg, reversePhase_snd, Pi.neg_apply, norm_neg]
  refine (measure_mono incl).trans ((measure_union_le ..).trans ?_)
  rw [(m.transform_reverse _).vol_preimage_one, add_mul]
  exact add_le_add (h _ _) (h' e (-j))

end

/-! ## Omitting constraints via slabs -/

/-- For an open set in a bounded range of values, a uniform joint bound also gives
uniform bounds when omitting either constraint (even across critical values), on the
respective regular loci. We need joint regularity a.e. only relative to the base. -/
lemma marginal_bounds
    {E A B C : Type} [FastBox E] [FastBox A] [FastBox B] [FastBox C]
    [FastVolume E] [FastVolume A] [FastVolume B] [FastVolume C]
    (f : E → A) (g : E → B) (h : E → C) (a : A)
    {s : Set E} (hs : IsOpen s) {u : Set B} {v : Set C}
    (hu : MeasurableSet u) (hv : MeasurableSet v)
    (hgu : MapsTo g s u) (hhv : MapsTo h s v)
    (hreg : ∀ᵐ x ∂fiberVol f a, x ∈ s → x ∈ regularSet (fun y => (f y, g y, h y)))
    {D : ℝ≥0∞} (hj : ∀ b c, fiberVol (fun y => (f y, g y, h y)) (a, b, c) s ≤ D) :
    fiberVol f a s ≤ D * (volume u * volume v) ∧
      (∀ b, fiberVol (fun y => (f y, g y)) (a, b) s ≤ D * volume v) ∧
      (∀ c, fiberVol (fun y => (f y, h y)) (a, c) s ≤ D * volume u) := by
  have slab {U : Set B} {V : Set C} (hU : MeasurableSet U) (hV : MeasurableSet V) :
      fiberVol f a (s ∩ (fun x => (g x, h x)) ⁻¹' (U ×ˢ V)) ≤ D * (volume U * volume V) := by
    have prod : volume (U ×ˢ V) = _ := Measure.prod_prod U V (μ := volume) (ν := volume)
    rw [← prod, ← setLIntegral_const]
    let j := fun x => (g x, h x)
    refine le_trans ?_ ((setLIntegral_fiberVol_prod_apply f j a
      hs.measurableSet (hU.prod hV)).ge.trans (lintegral_mono fun p => hj p.1 p.2))
    exact measure_mono_ae (hreg.mono fun x h hx => ⟨hx, h hx.1⟩)
  refine ⟨(measure_mono ?_).trans (slab hu hv),
    fun b => fiberVol_prod_le_of_slab hs (.of_forall fun r => ?_),
    fun c => fiberVol_prod_le_of_slab hs (.of_forall fun r => ?_)⟩
  · exact fun x hx => ⟨hx, hgu hx, hhv hx⟩
  · rw [mul_assoc, mul_comm (volume v)]
    exact (slab measurableSet_ball hv).trans' (measure_mono (fun _ hx => ⟨hx.1, hx.2, hhv hx.1⟩))
  · rw [mul_assoc]
    exact (slab hu measurableSet_ball).trans' (measure_mono (fun _ hx => ⟨hx.1, hgu hx.1, hx.2⟩))

lemma all_centered [Nontrivial (Fin n)] (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hk : IsCompact K) (ho : K ⊆ ordinary) :
    ∃ P : ℝ≥0∞, P < ∞ ∧ ∀ ⦃s : Set (Phase (Fin n) d)⦄, IsOpen s → s ⊆ K →
      ∀ ⦃D : ℝ≥0∞⦄, (∀ e j, m.vol (.joint e j) s ≤ D) →
        ∀ ν, Centered m ν → ν s ≤ D * P := by
  let u := m.H '' K
  let v := m.J '' K
  have hu : IsCompact u := hk.image_of_continuousOn fun _ hx =>
    (m.differentiableAt_H (ho hx)).continuousAt.continuousWithinAt
  have hv : IsCompact v := hk.image m.differentiable_J.continuous
  let P := max (max 1 (volume u * volume v)) (max (volume u) (volume v))
  have hP : P < ∞ := by
    simp only [P, max_lt_iff]
    exact ⟨⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hu.measure_lt_top hv.measure_lt_top⟩,
      hu.measure_lt_top, hv.measure_lt_top⟩
  refine ⟨P, hP, fun s hs hsk D hj ν hν => ?_⟩
  have hso : s ⊆ ordinary := hsk.trans ho
  have hn := (hm.scaling_pos d).ne'
  have ht := (m.scaling_lt_top d).ne
  have hreg : ∀ᵐ x ∂(fiberVol (m.com (d := d)) 0).restrict ordinary,
      x ∈ regularSet m.trunk := by
    have h := hm.ae_regular_trunk hd .centered
    rw [Mass.vol, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left hn
  rw [ae_restrict_iff' isOpen_ordinary.measurableSet] at hreg
  have joint (e : ℝ) (j : Biv d) :
      fiberVol m.trunk (0, e, j) s ≤ D / m.scaling d := by
    have h := hj e j
    rw [Mass.vol_apply, inter_eq_self_of_subset_left hso, mul_comm] at h
    exact (ENNReal.le_div_iff_mul_le (.inl hn) (.inl ht)).mpr h
  obtain ⟨h1, h2, h3⟩ := marginal_bounds m.com m.H m.J 0 hs hu.measurableSet hv.measurableSet
    (fun _ hx => ⟨_, hsk hx, rfl⟩) (fun _ hx => ⟨_, hsk hx, rfl⟩)
    (hreg.mono fun _ hr hx => hr (hso hx)) joint
  have scale {μ : Measure (Phase (Fin n) d)} {b : ℝ≥0∞}
      (hμ : μ s ≤ D / m.scaling d * b) (hb : b ≤ P) :
      (m.scaling d • μ.restrict ordinary) s ≤ D * P := by
    rw [Measure.smul_apply, Measure.restrict_apply' isOpen_ordinary.measurableSet,
      inter_eq_self_of_subset_left hso, smul_eq_mul]
    refine (mul_le_mul_right hμ _).trans ?_
    rw [← mul_assoc, ENNReal.mul_div_cancel hn ht]
    exact mul_le_mul_right hb D
  cases hν with
  | phase => exact scale h1 (le_max_of_le_left (le_max_right _ _))
  | energy e => exact scale (h2 e) (le_max_of_le_right (le_max_right _ _))
  | angularMomentum j => exact scale (h3 j) (le_max_of_le_right (le_max_left _ _))
  | joint e j =>
    apply scale (b := 1) _ (le_max_of_le_left (le_max_left _ _))
    rw [mul_one]
    exact joint e j

lemma isOpen_fast (m : Mass (Fin n)) (d : ℕ) (I : Set ℝ) (W : ℝ) :
    IsOpen {z : Phase (Fin n) d | Fast m I W z} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨t, ht, htime, i, hi⟩
  have heval : Continuous (fun q : Config (Fin n) d => q i) := continuous_apply i
  have hc : ContinuousAt (fun z => ‖((m.vf d).flow t z).2 i‖) z :=
    (heval.continuousAt.comp ((m.vf d).continuousAt_flow_const htime).snd).norm
  filter_upwards [((m.vf d).isOpen_source t).eventually_mem htime, hc (lt_mem_nhds hi)]
    with x hx hx'
  exact ⟨t, ht, hx, i, hx'⟩

lemma tail (hc : CountSpec) (hn : n = 4 ∨ n = 5) (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hk : IsCompact K) (ho : K ⊆ ordinary) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W in atTop, ∀ ν, Centered m ν →
      ν {z ∈ K | Fast m (Icc (-T) T) W z} ≤ ENNReal.ofReal (C * decay n d W) := by
  obtain ⟨L, hL, hK, hLo⟩ := exists_compact_between hk isOpen_ordinary ho
  obtain ⟨D, hD, hj⟩ := joint_bound hc hn hd hm hL hLo hT
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨P, hP, h⟩ := all_centered hd hm hL hLo
  obtain ⟨C, hC, hlt, -⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.mul_lt_top hD hP)
  refine ⟨C, ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hlt), ?_⟩
  filter_upwards [hj] with W hW ν hν
  have hbound := h (isOpen_interior.inter (isOpen_fast m d (Icc (-T) T) W))
    (inter_subset_left.trans interior_subset)
    (fun e j => (hW e j).trans' (measure_mono fun _ hz => ⟨interior_subset hz.1, hz.2⟩)) ν hν
  refine (measure_mono ?_).trans (hbound.trans ?_)
  · exact fun _ hz => ⟨hK hz.1, hz.2⟩
  · rw [mul_right_comm, ENNReal.ofReal_mul hC]
    exact mul_le_mul_left hlt.le _

/-! ## Continuation and completeness -/

/-- Bounded speed on the ordinary part of the window implies survival throughout it:
trap in a compact set using the speed bound and energy. -/
lemma survive [Nontrivial (Fin n)] (hm : m.Pos) (hT : 0 < T)
    {z : Phase (Fin n) d} (hz : z ∈ ordinary) {W : ℝ} (hW : 0 ≤ W)
    (hf : ¬Fast m (Icc (-T) T) W z) : Icc (-T) T ⊆ (m.vf d).times z := by
  let s := Icc (-T) T ∩ (m.vf d).times z
  have hvel u (hu : u ∈ s) : ‖((m.vf d).flow u z).2‖ ≤ W :=
    (pi_norm_le_iff_of_nonneg hW).mpr fun i =>
      le_of_not_gt fun h => hf ⟨u, hu.1, hu.2, i, h⟩
  have zero : 0 ∈ s :=
    ⟨⟨neg_nonpos.mpr hT.le, hT.le⟩, (m.vf d).zero_mem_times.mpr hz⟩
  let A : Set (Phase (Fin n) d) :=
    {y | m.minMass ^ 2 ≤ (m.K y.2 - m.H z) * minSep y.1}
  have closed : IsClosed A :=
    isClosed_le continuous_const
      ((((m.contDiff_K (n := 1)).continuous.comp continuous_snd).sub continuous_const).mul
        (continuous_minSep.comp continuous_fst))
  have ord : A ⊆ ordinary := by
    intro y hy
    have pos := lt_of_lt_of_le (pow_pos hm.minMass_pos 2) hy
    have hne := right_ne_zero_of_mul pos.ne'
    exact minSep_pos_iff.mp ((minSep_nonneg _).lt_of_ne hne.symm)
  intro t ht
  refine (m.vf d).mem_times_of_compact hz (((isCompact_closedBall z.1 (W * T)).prod
    (isCompact_closedBall 0 W)).inter_right closed) (inter_subset_right.trans ord) ?_
  intro u hu htime
  have hs : u ∈ s :=
    ⟨uIcc_subset_Icc zero.1 ht ⟨hu.1.le, hu.2.le⟩, htime⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc : Convex ℝ s := (convex_Icc ..).inter ((m.vf d).ordConnected_times z).convex
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (m.hasDerivAt_flow_fst hv.2).hasDerivWithinAt) hvel zero hs
    rw [VF.flow_zero, sub_zero, Real.norm_eq_abs] at h
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs.1) hW)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hvel u hs
  · have sep := minSep_pos_iff.mpr ((m.vf d).flow_mem htime)
    simp only [A, mem_ofPred]
    rw [m.K_eq_H_add_U, m.H_flow, add_sub_cancel_left]
    exact (div_le_iff₀ sep).mp hm.le_U_minSep

lemma ae_survive (hc : CountSpec) (hn : n = 4 ∨ n = 5) (hd : d = 2 ∨ d = 3)
    (hm : m.Pos) (hT : 0 < T) (ν : Measure (Phase (Fin n) d)) (hν : Centered m ν) :
    ∀ᵐ z ∂ν, Icc (-T) T ⊆ (m.vf d).times z := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ord : ∀ᵐ z ∂ν, z ∈ ordinary := by
    cases hν <;> exact Measure.ae_smul_measure (ae_restrict_mem isOpen_ordinary.measurableSet) _
  rw [ae_iff, ← measure_inter_conull (show ν ordinaryᶜ = 0 from ord)]
  refine measure_null_of_locally_null _ fun z hz => ?_
  obtain ⟨K, hk, hz, ho⟩ := exists_compact_subset isOpen_ordinary hz.2
  obtain ⟨C, _, bound⟩ := tail hc hn hd hm hk ho hT
  have ht := ENNReal.tendsto_ofReal ((compatible n d).1.const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at ht
  refine ⟨_, inter_mem_nhdsWithin _ (mem_interior_iff_mem_nhds.mp hz),
    le_bot_iff.mp (ge_of_tendsto ht ?_)⟩
  filter_upwards [bound, eventually_ge_atTop 0] with W h hW
  exact (h ν hν).trans' (measure_mono fun x hx =>
    ⟨hx.2, by_contra fun hf => hx.1.1 (survive hm hT hx.1.2 hW hf)⟩)

public theorem CountSpec.highSpeeds (hc : CountSpec) : HighSpeeds := by
  intro n d m hn hd hm
  refine ⟨fun hk ho _ hT => tail hc hn hd hm hk ho hT, fun ν hν => ?_⟩
  have h (k : ℕ) := ae_survive hc hn hd hm (T := (k : ℝ) + 1) (by positivity) ν hν
  filter_upwards [ae_all_iff.mpr h] with z hz s
  refine (m.vf d).life_top_iff.mpr fun t _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt |s.time t|
  exact hz k (abs_le.mp (hk.le.trans (le_add_of_nonneg_right zero_le_one)))

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux
