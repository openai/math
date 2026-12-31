module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Estimates
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Calibration

Probes under instantaneous observation at consumption knots.
Calibration gives the single-step motion estimates and correct
reading at markers (Paper IV).
Trim/measurement estimates also available at higher regularity for
secant pricing in Paper V.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.IncompressibleFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober

/-! ## Basic trimming at a port -/

open Analysis.AsymptoticField Set Metric
open scoped Analysis.VectorCalculus.FastVector ContDiff Topology

section

variable {f g : Flow} {x : R3} {A : ℝ}

variable [Scale] [p : Params]

variable {k : ℕ} (hk : k ≤ m + 2)
variable {i : ℕ} {b : Mark} (hw : b.Width i)
include hw

lemma inner_pos : 0 < b.r := lt_of_lt_of_le (inv_pos.mpr (scalePower_pos ..)) hw.inner

lemma wider : b.r < b.R :=
  lt_of_lt_of_le (lt_mul_of_one_lt_left (inner_pos hw) (by norm_num)) hw.gap

lemma outer_pos : 0 < b.R := (inner_pos hw).trans (wider hw)

lemma core_cover : b.core ⊆ b.cover := closedBall_subset_closedBall (wider hw).le

lemma cover_band : b.cover ⊆ b.band :=
  closedBall_subset_closedBall (le_mul_of_one_le_left (outer_pos hw).le (by norm_num))

lemma Safe.read (h : Safe f) : Safe (b.read f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (Bog.trim_full ℝ b.c
    (inner_pos hw) (wider hw)).smooth le_rfl (fun _ _ => h.smooth.contDiffAt) x trivial),
    Bog.trim_solution (inner_pos hw) (wider hw)
      (fun _ _ => (h.smooth.of_le (by simp)).contDiffAt) (fun x _ => congrFun h.sol x)⟩

lemma Safe.read_sub (hf : Safe f) (hg : Safe g) :
    b.read (f - g) = b.read f - b.read g := by
  apply eq_sub_iff_add_eq.mpr
  have e : b.read ((f - g) + g) = b.read (f - g) + b.read g :=
    funext fun _ => (Bog.trim_full ℝ _ (inner_pos hw) (wider hw)).add
      (hf.sub hg).smooth.continuous.continuousOn hg.smooth.continuous.continuousOn trivial
  rw [← e, sub_add_cancel]

lemma Safe.read_smul (hf : Safe f) (c : ℝ) :
    b.read (c • f) = c • b.read f :=
  funext fun _ => (Bog.trim_full ℝ _ (inner_pos hw) (wider hw)).smul c
    hf.smooth.continuous.continuousOn trivial

lemma read_core (f) : EqOn (b.read f) f b.core :=
  Bog.trim_inside (inner_pos hw) (wider hw)

lemma read_cover (f) : Function.support (b.read f) ⊆ b.cover :=
  Bog.trim_support (inner_pos hw) (wider hw)

lemma read_off (f) (hx : x ∉ b.cover) : b.read f x = 0 :=
  not_ne_iff.mp (fun h => hx (read_cover hw f h))

lemma read_core_near (f) (hx : dist x b.c < b.r) :
    b.read f =ᶠ[𝓝 x] f := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with _ h
  exact read_core hw f (ball_subset_closedBall h)

lemma read_off_near (f) (hx : x ∉ b.cover) :
    b.read f =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with _ h
  exact read_off hw f h

/-! ### Rates in a sufficiently late world -/

variable [sep : Separated p] [Funded i]
include sep

lemma near_band (hx : x ∈ b.cover) : closedBall x (microRadius i) ⊆ b.band := by
  have h : microRadius i ≤ 0.01 * b.R := by bank [hw.inner, wider hw]
  exact closedBall_subset_closedBall' (le_trans (add_le_add h (mem_closedBall.mp hx))
    (by rw [← add_one_mul]; norm_num))

lemma ring_gap : vpow (-4) i ≤ b.R - b.r := by
  have h : vpow (-4) i ≤ 0.01 * b.r := by bank [hw.inner]
  linarith only [h, hw.gap]

private theorem costly : Bog.trimCost Bog.totalCost b.r b.R ≤ vpow 20 i := by
  unfold Bog.trimCost
  bank [ring_gap hw, hw.outer, outer_pos hw, Bog.totalCost_le, Bog.one_le_totalCost]

section
include hk

private theorem priced_read {s t : Set R3}
    (h : Bog.On ℝ (b.read) s t (Bog.trimCost Bog.totalCost b.r b.R) ((b.R - b.r) / Bog.totalCost))
    (hf : JetBoundOn k 1 1 f s A) (hA : 0 ≤ A) :
    JetBoundOn k 1 1 (b.read f) t (high 940 i * A) := by
  have hr : (vpow 10 i)⁻¹ ≤ (b.R - b.r) / Bog.totalCost := by
    bank [ring_gap hw, Bog.totalCost_le, Bog.one_le_totalCost]
  intro x hx
  have hg := h.jetOn le_rfl (by bank []) hr
    (hf.mono le_rfl (by norm_num) (by bank [])) x hx
  have h1 : (k : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hk
  have hw₀ : 1 ≤ vpow 11 i := by bank []
  have hj := ((hg.lower 1).shrink
    (by bank [h1, Nat.cast_nonneg (α := ℝ) k] : (vpow 11 i)⁻¹ ≤ _)).scale hw₀
  rw [mul_inv_cancel₀ (scalePower_pos ..).ne'] at hj
  exact hj.weaken (by bank [costly hw, hA, pow_le_pow_right₀ hw₀ hk, one_le_pow₀ (n := k) hw₀])

lemma jet_read (hf : JetBoundOn k 1 1 f b.cover A) :
    JetBoundOn k 1 1 (b.read f) univ (high 940 i * A) :=
  priced_read hk hw (Bog.trim_full ℝ _ (inner_pos hw) (wider hw)) hf
    (hf.nonneg ⟨_, mem_closedBall_self (outer_pos hw).le⟩)

/-- Removing a local trim. Need only estimates on the exterior of
the excised hole (including the boundary of the hole). -/
lemma jet_pierce (hA : 0 ≤ A)
    (hb : JetBoundOn k 1 1 f (b.cover \ ball b.c b.r) A)
    (hx : b.r ≤ dist x b.c → JetBoundAt k 1 1 f x A) :
    JetBoundAt k 1 1 (f - b.read f) x (high 941 i * A) := by
  rcases lt_or_ge (dist x b.c) b.r with h | h
  · have e : (f - b.read f) =ᶠ[𝓝 x] 0 := by
      filter_upwards [read_core_near hw f h] with _ he using sub_eq_zero.mpr he.symm
    exact (JetBoundAt.zero.congr e).weaken (by bank [hA])
  · have hr := priced_read hk hw (Bog.trim_tail ℝ _ (inner_pos hw) (wider hw)) hb hA
    exact ((hx h).sub (hr x (fun hk => (mem_ball.mp hk).not_ge h))).weaken (by bank [hA])

end

lemma read_bound (h : Continuous f) (hA : 0 ≤ A)
    (hf : ∀ x ∈ b.cover, ‖f x‖ ≤ A) (x) :
    ‖b.read f x‖ ≤ vpow 20 i * A :=
  ((Bog.trim_full ℝ _ (inner_pos hw) (wider hw)).norm_le
    h.continuousOn hf x trivial).trans
    (mul_le_mul_of_nonneg_right (costly hw) hA)

lemma read_rim (h : Continuous f) (hA : 0 ≤ A)
    (hf : ∀ x ∈ b.cover \ ball b.c b.r, ‖f x‖ ≤ A) (hx : x ∉ ball b.c b.r) :
    ‖b.read f x‖ ≤ vpow 20 i * A :=
  ((Bog.trim_tail ℝ _ (inner_pos hw) (wider hw)).norm_le
    h.continuousOn hf x hx).trans
    (mul_le_mul_of_nonneg_right (costly hw) hA)

omit hw
include hk

/-- High-derivative packet pricing: interpolate the residual
between observations (a derivative to spare) and prediction
(only the half-order bonus on a local ball). -/
private theorem packet
    (hf : JetBoundOn (k + 1) 1 1 f (closedBall x (microRadius i)) (high 952 i))
    (hg : HolderJetOn k 0.5 1 g (closedBall x (microRadius i)) (high 951 i))
    (ht : ∀ y ∈ closedBall x (microRadius i), ‖(f - g) y‖ ≤ A) :
    JetBoundAt k 1 1 (f - g) x (high 953 i * A ^ (0.0000001 : ℝ)) := by
  have hk' : (k : ℝ) ≤ 1000002 := by exact_mod_cast hk
  have hf : HolderJetOn k 0.5 1 (f - g) (closedBall x (microRadius i)) (high 952.1 i) :=
    ((hf.holder (convex_closedBall ..) ⟨by norm_num, by norm_num⟩ zero_lt_one).sub hg).weaken
      (by bank [hk', Nat.cast_nonneg (α := ℝ) k])
  have hs : 1 ≤ high 951 i := by bank []
  have hr : 0 < microRadius i := by bank []
  have hA := (norm_nonneg _).trans (ht x (mem_closedBall_self hr.le))
  have hj := ((hf.shrink (by norm_num) (by bank [] : microRadius i ≤ 1)).interp
    hr (by norm_num) ht
    (by norm_num : (0 : ℝ) ≤ 1 - 0.0000001) (by norm_num)
    le_rfl (by linarith only [hk'])).scale hs
  rw [mul_inv_cancel₀ (scalePower_pos ..).ne', sub_sub_cancel] at hj
  refine hj.weaken ?_
  have h := one_le_interpCost 1
  unfold holderInterpCost
  bank [hA, h, interpCost_one_le, pow_le_pow_right₀ h hk, one_le_pow₀ (n := k) h,
    pow_le_pow_right₀ hs hk, one_le_pow₀ (n := k) hs]

end

open Calendar Lens Score
variable [Scale] [p : Params]
variable {i a j k : ℕ}

/-! ## Probe estimates -/

section

variable {x : R3}

lemma gate_small (hx : x ∈ (gate i).cover) : ‖x‖ ≤ 0.93 * acr 1068 i :=
  le_trans (by simpa only [Mark.cover, gate, mem_closedBall, dist_zero_right] using hx)
    (mul_le_mul_of_nonneg_right (by norm_num : (0.8 : ℝ) ≤ 0.93) (scalePower_pos ..).le)

lemma gate_cabin : (gate i).cover ⊆ cabin i :=
  fun _ hx => (gate_small hx).trans (mul_le_of_le_one_left (scalePower_pos ..).le (by norm_num))

section
variable [Calendar]

lemma core_gate (hx : x ∈ fit i a j) : dist x (gate i).c < (gate i).r := by
  simp only [gate, dist_zero_right]
  linarith only [hx.1, (show 0 < acr 1068 i from scalePower_pos ..)]

end

variable [sep : Separated p] [Funded i]

lemma gate_width : (gate i).Width i := by
  constructor
  · change _ ≤ 0.4 * acr 1068 i
    bank []
  · change _ * (0.4 * _) ≤ 0.8 * acr 1068 i
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (scalePower_pos ..).le
  · change 0.8 * acr 1068 i ≤ _
    bank []

variable [Calendar]

lemma hole_width : (hole i a j).Width i := by
  constructor
  · simp only [hole]; bank []
  · simp only [hole, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (radius_pos i).le
  · simp only [hole]; bank []

lemma Safe.punch {e} (he : Safe e) : Safe (punch i a j e) := by
  rw [PhysicalCascade.punch]
  split
  · exact he
  exact he.sub (he.read (hole_width (i := i) (a := a) (j := j)))

lemma Safe.probe {e} (he : Safe e) : Safe (probe i a j e) :=
  he.punch.read gate_width

lemma probe_near (e) (hx : x ∈ fit i a j) :
    probe i a j e =ᶠ[𝓝 x] e := by
  rw [probe, punch]
  refine (read_core_near gate_width _ (core_gate hx)).trans ?_
  split
  · exact Filter.EventuallyEq.rfl
  rename_i ha
  have hfar : x ∉ (hole i a j).cover := by
    intro hb
    exact (mem_closedBall.mp hb).not_gt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 8) (radius_pos i))
      (hx.2 (Nat.pos_of_ne_zero ha)))
  change e - (hole i a j).read e =ᶠ[𝓝 x] e
  filter_upwards [read_off_near hole_width e hfar] with y hy
  rw [Pi.sub_apply, hy, Pi.zero_apply, sub_zero]

variable [Almanac] [Stamped i]

lemma hole_small (ha : 0 < a) (hx : x ∈ (hole i a j).cover) :
    ‖x‖ ≤ 0.93 * acr 1068 i := by
  have hd : ‖x - star i a j‖ ≤ 4 * Lens.radius i := by rw [← dist_eq_norm]; exact hx
  exact (norm_le_norm_sub_add x (star i a j)).trans
    (by bank [hd, small_star (i := i) (j := j) ha])

/-- Vent estimate (velocity residuals). -/
theorem jet_probe (hk : k ≤ m + 2) {v : Flow}
    (ht : VentPrice i a j k v) :
    JetBoundOn k 1 1 (probe i a j v) univ (high 956.2 i)⁻¹ := by
  have res {x} (hx : ‖x‖ ≤ 0.93 * acr 1068 i)
      (hfar : 0 < a → (hole i a j).r ≤ dist x (star i a j)) :
      JetBoundAt k 1 1 v x (high 956.6 i)⁻¹ := by
    have hb : closedBall x (microRadius i) ⊆ work i a j :=
      buffer hx fun hpos => le_trans
        (mul_le_mul_of_nonneg_right (by norm_num : (2.7 : ℝ) ≤ 3) (radius_pos i).le)
        (hfar hpos)
    exact ht (ball_subset_closedBall.trans hb)
  rw [probe]
  refine (jet_read hk gate_width (A := (high 956.5 i)⁻¹) ?_).weaken (by bank [])
  intro x hx
  rw [punch]; split
  · exact (res (gate_small hx) (by omega)).weaken (by bank [])
  rename_i hn
  refine (jet_pierce hk hole_width (by bank []) ?_
    (fun hd => res (gate_small hx) (fun _ => hd))).weaken (by bank [])
  intro y hy
  exact res (hole_small (Nat.pos_of_ne_zero hn) hy.1)
    (fun _ => le_of_not_gt fun hd => hy.2 (mem_ball.mpr hd))

/-- Edit estimate (vorticity residuals). Only need the base price for
the readout to pass the filter. -/
theorem jet_read_hit [Markers] (hk : k ≤ m + 2)
    {d : Plan} {b : Mark} (hw : b.Width i) (hb : b.band ⊆ bay i 0 j 0.2) {f g : Flow}
    (hf : JetBoundOn (k + 1) 1 1 f (arena i 0 j) (high 952 i))
    (hg : HolderJetOn k 0.5 1 g b.band (high 951 i))
    (ht : ∀ x, hits d i 0 j x ((f - g) x)) :
    JetBoundOn k 1 1 (b.read (f - g)) univ (Real.exp (-(xFund i ^ (0.992 : ℝ)))) := by
  refine (jet_read hk hw (A := high 953 i * baseCap d i ^ (0.0000001 : ℝ)) ?_).weaken ?_
  swap
  · rw [xpow_eq]
    cases d <;> bank []
  intro x hx
  have hs := near_band hw hx
  have hb' := hs.trans hb
  refine Prober.packet hk
    (hf.subset ((hb'.trans (bay_mono (by norm_num))).trans bay_arena))
    (hg.subset hs) (fun y hy => ?_)
  exact (ht y).mild (Nat.zero_le _) (Nat.zero_le _)
    (bay_mono (by cases d <;> norm_num [Plan.price]) (hb' hy))

end

/-!
## Screening of measurements

Every measured positive slice passes its velocity reading through
the console (at active ages). Calibration gives then the single-step
motion estimate needed for the vorticity audit.
-/

variable [Calendar] [Almanac] [Markers] [Cinema]

/-- Working at a consumption knot under immersed observation and budget. -/
structure Reading (i : ℕ) (p : GeoBudget) (a j : ℕ) (f : Film) (u : Flow) : Prop where
  cost : Cost i p
  roll : Roll i a f
  knot : j ≤ K i
  obs : Observation i p a j f u

variable {g : GeoBudget} {f : Film} {u : Flow} {x : R3}

namespace Reading

variable (h : Reading i g a j f u)
include h

lemma seen : Seen i a j (f a j) := h.roll.seen h.knot

lemma u_safe : Safe u := ⟨h.obs.smooth, funext h.obs.sol⟩

lemma u_bound [Separated p] : JetBoundOn (m + 8) 1 1 u (arena i a j) (high 950.1 i) := by
  rw [← h.cost.k]
  exact h.obs.bound.weaken h.cost.payroll

section
variable [Profile i] (hj : Positive i j)
include hj

lemma focus : Focused i a j (f a j) := Profile.focus h.seen hj
lemma inner_safe : Safe ((f a j).inner i a) := ⟨(h.focus hj).smooth, (h.focus hj).sol⟩

end

variable [Snapshots i]

lemma rate : Armed i a j (f a j) := Snapshots.armed h.seen

lemma stock : Stored i (f a j).q := Snapshots.store h.seen

lemma q_safe : Safe (f a j).q := ⟨h.stock.smooth, h.stock.sol⟩

lemma safe : Safe ((f a j).error u) :=
  h.u_safe.curl.sub h.q_safe

variable [Separated p] [Funded i]

omit [Snapshots i] in
lemma curl_bound : JetBoundOn (m + 7) 1 1 (curl u) (arena i a j) (high 950.2 i) :=
  (h.u_bound.curl zero_lt_one).weaken (by rw [pdCost_unit]; push_cast; bank [])

lemma bound (hx : x ∈ arena i a j) :
    JetBoundAt m 1 1 ((f a j).error u) x (pigment i) :=
  (((h.curl_bound x hx).order (by decide)).sub (h.stock.jet x trivial)).weaken (by bank [])

/-! ### Ventilation on active positive steps -/

variable [Stamped i] (hj : Positive i j)
include hj

local notation "e" => (u - Spot.inner (f a j) i a)

section
omit [Snapshots i]
variable [Profile i]

omit [Separated p] [Funded i] [Stamped i] in
private lemma curl_work (hx : x ∈ work i a j) :
    curl e x = (f a j).error u x := by
  rw [curl_op.sub_pi (h.u_safe.diff x) ((h.inner_safe hj).diff x), (h.focus hj).curl hx]
  rfl

lemma probe_curl (hm : Mature i a j) (hx : 0.75 ≤ Almanac.D i (time i a j) x) :
    curl (probe i a j e) x = (f a j).error u x := by
  have hf := fit_d (time_wakes hm.after_land) (le_trans (by norm_num) hx)
  rw [curl_op.congr (probe_near _ hf), h.curl_work hj (fit_work hf)]

lemma probe_price (ha : a ≤ active) (hm : Mature i a j) (hx : 0.75 ≤ Almanac.D i (time i a j) x) :
    ‖curl (probe i a j e) x‖ ≤ deepCap .single i := by
  rw [h.probe_curl hj hm hx]
  exact (show aim i a j x ((f a j).error u x) from h.obs.aims x).deep
    h.roll.age ha hm hx

end

variable (ha : a ≤ active)
include ha

omit [Funded i] in
lemma residual (hx : x ∈ work i a j) : ‖e x‖ ≤ (high 958 i)⁻¹ := by
  rw [← h.cost.fine]
  exact (h.obs.ready (ha.trans h.cost.D.ge) (h.rate.duration_pos.mpr hj)).1 _
    ⟨arena_zone (work_arena hx), hx.1⟩

variable [Profile i]

lemma gust (hk : k ≤ m + 2)
    (hq : JetBoundOn k 1 1 (f a j).q univ (high 951 i)) :
    JetBoundOn k 1 1 (probe i a j e) univ (high 956.2 i)⁻¹ := by
  apply jet_probe hk
  intro x hx
  have s := h.u_safe.sub (h.inner_safe hj)
  refine (Profile.elliptic hk s.smooth s.sol zero_le_one
    (fun y hy => (h.residual hj ha (hx hy)).trans (by bank [])) ?_).weaken (by bank [])
  intro y hy
  have hc := h.curl_bound.order (show k ≤ _ by omega) _ (work_arena (hx hy))
  refine ((hc.sub (hq y trivial)).weaken (by bank [])).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with _ hz using h.curl_work hj (hx hz)

lemma admits : AdmitsVent i a j (probe i a j e) := by
  have hs : Safe (probe i a j e) := (h.u_safe.sub (h.inner_safe hj)).probe
  refine ⟨hs.smooth, hs.sol, ?_, ?_, ?_⟩
  · rw [probe]
    exact (read_cover gate_width _).trans gate_cabin
  · exact (h.gust hj ha (by decide) (h.stock.jet.weaken (by bank []))).weaken (by bank [])
  intro x hm hx
  exact (h.probe_price hj ha hm hx).trans (by bank [])

lemma vent_eq : vent i a j (f.raw a j) = probe i a j e := by
  have he : (f.raw a j).1 = probe i a j e := by rw [← h.obs.assay (ha.trans h.cost.D.ge)]; rfl
  rw [vent, he, ite_eq_left ⟨ha, h.admits hj ha⟩]

omit ha

lemma exposure (hx : x ∈ arena i a j) : PulseTest i a j f u x where
  pos := hj
  rate := h.rate
  point := (small (arena_zone hx).1).trans (by bank [])
  jet := ((h.u_bound x hx).order (by decide)).weaken (by bank [])
  sol := h.obs.sol x
  image ha hf := by
    rw [Film.tint, Spot.fused, h.vent_eq hj ha]
    filter_upwards [probe_near e hf] with y hy
    rw [Pi.add_apply, hy, Pi.sub_apply, add_sub_cancel]

theorem motion [PaidUp i] (hx : x ∈ arena i a j) :
    ‖Cubature.defect g.ν (f a j).duration u (f a j).q (f a (j + 1)).q x‖ ≤
      (f a j).duration * Score.tier i a := by
  rw [h.cost.ν]
  exact PaidUp.billed h.roll (h.exposure hj hx)

end Reading

/-! ### Calibration at markers -/

variable {b : Mark}

structure Port (i j : ℕ) (f : Film) (b : Mark) : Prop where
  width : b.Width i
  band : b.band ⊆ bay i 0 j 0.2
  holder : HolderJetOn m 0.5 1 (f 0 j).q b.band (high 948 i)

namespace Reading

variable [Separated p]
section
variable (h : Reading i g 0 j f u)
include h

variable [Funded i] [Stamped i]

lemma jet_port (hb : Port i j f b) (hk : k ≤ m + 2)
    (hg : HolderJetOn k 0.5 1 (f 0 j).q b.band (high 951 i)) :
    JetBoundOn k 1 1 (b.read ((f 0 j).error u)) univ (Real.exp (-(xFund i ^ (0.992 : ℝ)))) :=
  jet_read_hit hk hb.width hb.band ((h.curl_bound.order (by omega)).weaken (by bank [])) hg
    h.obs.aims

variable [Snapshots i]

lemma port_admit (hb : Port i j f b) :
    AdmitsEdit i b (b.read ((f 0 j).error u)) := by
  have hr := h.safe.read hb.width
  refine ⟨hr.smooth, hr.sol, read_cover hb.width _, ?_⟩
  refine (h.jet_port hb (by decide) (hb.holder.weaken (by bank []))).weaken ?_
  rw [xpow_eq, xpow_eq]
  bank []

lemma correct (hb : Port i j f b) :
    edit i (f.raw 0 j) b = b.read ((f 0 j).error u) := by
  have he : (f.raw 0 j).2 b = b.read ((f 0 j).error u) := by
    rw [← h.obs.assay (Nat.zero_le _)]
    rfl
  rw [edit, he, ite_eq_left (h.port_admit hb)]

end

variable [Stamped i] [Reserves i] [Snapshots i]

section
variable (h : Reading i g 0 (assign i) f u)
include h

lemma main : Port i (assign i) f (assist i) where
  width := Reserves.assist_width
  band := by
    intro x hx
    apply bay_of_d (Or.inr (land_lt _).le)
    rw [time_assign]
    exact le_trans (by norm_num) (Reserves.main hx)
  holder := Snapshots.main h.roll.paid

end

variable [Laid i]
variable (h : Reading i g 0 (dona i) f u)
include h

lemma donor (hb : b ∈ Markers.donors i) : Port i (dona i) f b where
  width := Laid.width hb
  band := fun _ hx =>
    bay_of_s (le_trans (by norm_num) (Reserves.minus 0
      (clean_mono (by norm_num) (Laid.placed hb hx))))
  holder := Snapshots.minus h.roll.paid hb

end Reading

/-- Through repeats away from instantaneous operations. -/
lemma q_paused [Reserves i] [Snapshots i] (roll : Roll i a f)
    (hj : j < K i) (np : ¬ Positive i j)
    (hx : a = 0 → j = assign i ∧ Almanac.D i 0.18 x < 0.5) :
    (f a (j + 1)).q x = (f a j).q x := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨rfl, low⟩ := hx rfl
    rw [← sub_eq_zero, ← Pi.sub_apply, Snapshots.assign_jump roll.paid]
    by_contra edits
    have cover := (admits_edit i _ (assist i)).support edits
    exact low.not_ge (Reserves.main (cover_band Reserves.assist_width cover))
  · rw [Snapshots.unchanged roll ha hj np]

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober
