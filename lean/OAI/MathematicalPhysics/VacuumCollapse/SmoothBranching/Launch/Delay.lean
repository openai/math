module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Constraint propagation with delayed feedback

We propagate the constraint for the switched interior evolution. Suppose feedback
means the reduced (local) vacuum equation holds so long as constraint measurements
in the past, with fixed positive delay, have returned zero; and the seam has correct
constraint data for physical fields.

Correspondence: Ic1.2 after launch. We also include small cosmological
constants here for reuse. This is the link between
* interior `Service`, solving a specific initial value problem per request,
* actual fields (`IField`, contract `IFacts`).

`vacuum_of_delay` is a propagation lemma for each individual solution — no
perturbation sequence here. The cylinder of radius `R` has an outflow
lateral boundary. In the short extension
to negative time we pay speed times the length of extension. Use compact sets of
dependence going back to the seam. Induction advances half a delay at a time, to
keep an open margin for local PDE identities. The cylinder contains all
the detectors; vanishing there through some time gives local equations
throughout a slightly larger domain, for a further delay.

In application, `stable_box` prepares the cone estimates for any small
perturbation on that cylinder (by periodicity and compactness). By a
preliminary comparison property `IUniform`, the actual launch fields for
late indices always pass this smallness test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

section
open scoped RealArith

open _root_.Set _root_.Filter PDE PDE.Ein
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology

variable {S : V 4 → Settings} {g : V 4 → Mat 4 4} {t T R r Vmax b a : ℝ}

/-- Cylinder truncated to a finite time interval, paying speed times
elapsed negative time. -/
private def box (R Vmax a t : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Icc (-a) t ∧ rad (sp p) ≤ R + Vmax * min 0 (p 0)}

private lemma le_edge (hV : 0 ≤ Vmax) {p : V 4} (hp : p ∈ box R Vmax a t) :
    rad (sp p) ≤ R :=
  hp.2.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hV (min_le_left ..)))

private lemma isCompact_box (hV : 0 ≤ Vmax) : IsCompact (box R Vmax a t) := by
  apply ((isCompact_Icc (a := -a) (b := t)).prod
    (isCompact_rad_le R) |>.image (txCLE 3).continuous).of_isClosed_subset
  · have h := continuous_apply (0 : Fin 4) (A := fun _ => ℝ)
    exact (isClosed_Icc.preimage h).inter
      (isClosed_le (continuous_rad.comp continuous_sp)
        (continuous_const.add (continuous_const.mul (continuous_const.min h))))
  · exact fun p hp => ⟨(p 0, sp p), ⟨hp.1, le_edge hV hp⟩, tx_sp _⟩

private lemma past_rad {x v : V 3} (hx : rad x ≤ R)
    (hd : rad x = R → 0 < x ⬝ᵥ v) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), rad (x - h • v) ≤ R := by
  obtain h|h := hx.lt_or_eq
  · have cont := (continuous_rad.comp (continuous_const (y := x) |>.sub
      (continuous_id.smul (continuous_const (y := v))))).tendsto (0 : ℝ)
    exact eventually_nhdsWithin_of_eventually_nhds
      (cont.eventually (ge_mem_nhds (by simpa using h)))
  · subst R
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.mul (continuous_const (y := v ⬝ᵥ v))).continuousAt.eventually
        (ge_mem_nhds (b := (0 : ℝ) * _) (a := x ⬝ᵥ v) (by simpa only [zero_mul] using hd rfl)))]
      with h (hp : 0 < h) (hsmall : h * _ ≤ _)
    apply le_of_sq_le_sq _ (rad_nonneg _)
    rw [rad_sq, rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, dotProduct_sub, dotProduct_comm v x, dotProduct_smul]
    simp only [smul_eq_mul]
    rarith [hsmall * hp, hp * hd rfl]

private lemma box_depends (hV : 0 ≤ Vmax) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (out : ∀ p ∈ box R Vmax a t, ∀ v, 0 < v 0 → bil (g p) v v < 0 →
      rad (sp v) ≤ Vmax * v 0 ∧ (rad (sp p) = R → 0 < sp p ⬝ᵥ sp v)) :
    Depends g (box R Vmax a t) {p | p 0 = 0} := by
  apply Depends.compact (isCompact_box hV) 0
  intro p hp
  rcases lt_trichotomy 0 (p 0) with h|h|h
  · refine Or.inl (Or.inl ⟨h, ?_⟩)
    intro v hv hv'
    have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * v 0 ≤ p 0 := by
      apply eventually_nhdsWithin_of_eventually_nhds
      exact (continuous_id.mul (continuous_const (y := v 0))).continuousAt.eventually
        (ge_mem_nhds (by simpa using h))
    filter_upwards [past_rad (le_edge hV hp) (out p hp v hv hv').2,
      self_mem_nhdsWithin, small] with s hs (pos : 0 < s) small
    have ht0 : 0 ≤ (p - s • v) 0 := sub_nonneg.mpr small
    refine ⟨⟨(neg_nonpos.mpr ha).trans ht0,
      le_trans (sub_le_self _ (mul_pos pos hv).le) hp.1.2⟩, ?_⟩
    rw [min_eq_left ht0, mul_zero, add_zero]
    exact hs
  · exact .inr h.symm
  · refine Or.inl (Or.inr ⟨h, ?_⟩)
    intro v hv hv'
    have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), p 0 + s * v 0 ≤ 0 := by
      apply eventually_nhdsWithin_of_eventually_nhds
      exact ((continuous_const (y := p 0)).add
        (continuous_id.mul (continuous_const (y := v 0)))).continuousAt.eventually
        (ge_mem_nhds (by simpa using h))
    filter_upwards [self_mem_nhdsWithin, small] with s (pos : 0 < s) small
    have ht0 : (p + s • v) 0 ≤ 0 := small
    refine ⟨⟨hp.1.1.trans (le_add_of_nonneg_right (mul_pos pos hv).le), ht0.trans ht⟩, ?_⟩
    rw [min_eq_right ht0]
    apply (rad_add_le (sp p) (s • sp v)).trans
    rw [rad_smul, abs_of_pos pos]
    change _ ≤ R + Vmax * (p 0 + s * v 0)
    have hh := hp.2
    rw [min_eq_right h.le] at hh
    rarith [hh, pos * (out p hp v hv hv').1]

/-- Constraint propagation when zero constraint through time `t` implies a
local reduced equation through time `t + δ`. -/
public theorem vacuum_of_delay [CauchyAPI] [Evolution] (Λ : ℝ)
    (hb : a < b) (ha : 0 ≤ a) (hV : 0 ≤ Vmax) (hr : R < r)
    (fields : ∀ p : V 4, -b < p 0 → rad (sp p) < r →
      ContDiffAt ℝ 2 S p ∧ ContDiffAt ℝ 3 g p ∧ Sliced (g p))
    (init : ∀ x, rad x < r →
      ConstrainedAtΛ Λ (slice S 0) (slice g 0) (slice (pd 0 g) 0) x)
    (delayed : ∃ δ > 0, ∀ t ≥ (0 : ℝ),
      (∀ p, p 0 ∈ Ico 0 t → rad (sp p) ≤ R → C S g p = 0) →
      ∀ p, p 0 ∈ Ioo (-b) (t + δ) → rad (sp p) < r → FΛ Λ S g p = 0)
    (out : ∀ p : V 4, -a ≤ p 0 → rad (sp p) ≤ R →
      ∀ v, 0 < v 0 → bil (g p) v v < 0 →
      rad (sp v) ≤ Vmax * v 0 ∧ (rad (sp p) = R → 0 < sp p ⬝ᵥ sp v)) :
    ∀ p : V 4, -a ≤ p 0 → rad (sp p) ≤ R - Vmax * a →
      C S g p = 0 ∧ Coord.ricci g p = Λ • g p := by
  obtain ⟨δ, hδ, delayed⟩ := delayed
  let P (t : ℝ) := ∀ p, p 0 ∈ Ico 0 t → rad (sp p) ≤ R → C S g p = 0
  have step (t T : ℝ) (ht : 0 ≤ t) (ih : P t) (hT : 0 ≤ T) (h : T < t + δ) :
      ∀ p ∈ box R Vmax a T, C S g p = 0 ∧ Coord.ricci g p = Λ • g p := by
    let K := box R Vmax a T
    have win (p) (hp : p ∈ K) : ∀ᶠ q in 𝓝 p,
        q 0 ∈ Ioo (-b) (t + δ) ∧ rad (sp q) < r :=
      ((continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds
        ((neg_lt_neg hb).trans_le hp.1.1) (hp.1.2.trans_lt h))).and
        ((continuous_rad.comp continuous_sp).continuousAt.eventually
          (gt_mem_nhds ((le_edge hV hp).trans_lt hr)))
    have hd (p) (hp : p ∈ K) := fields p (win p hp).self_of_nhds.1.1 (win p hp).self_of_nhds.2
    have hs (p) (hp : p ∈ K) :=
      (win p hp).mono fun q hq => (fields q hq.1.1 hq.2).2.2
    have hF (p) (hp : p ∈ K) : FΛ Λ S g =ᶠ[𝓝 p] 0 :=
      (win p hp).mono fun q hq => delayed t ht ih q hq.1 hq.2
    have dep : Depends g K {p | p 0 = 0} :=
      box_depends hV ha hT fun p hp => out p hp.1.1 (le_edge hV hp)
    have jet (p) (hp : p ∈ K) (hz : p 0 = 0) :
        C S g p = 0 ∧ grad (C S g) p = 0 := by
      obtain ⟨x, rfl⟩ : ∃ x, tx 0 x = p := ⟨sp p, hz ▸ tx_sp p⟩
      obtain ⟨hdS, hdg, hsg⟩ := hd _ hp
      apply CauchyAPI.vanish_of_constrainedAtΛ
        ⟨hdg.of_le (by decide), (hs _ hp).mono fun _ h => h.isSymm, hsg.det_ne⟩
        hsg (hdS.of_le (by decide)) (hF _ hp).eq_of_nhds
      have hx := (win _ hp).self_of_nhds.2
      rw [sp_tx] at hx
      exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono init
    have prop := Evolution.vanish Λ (fun p hp => (hd p hp).1) (fun p hp => (hd p hp).2.1)
      hs hF dep (fun p hp => jet p hp.1 hp.2)
    exact fun p hp => ⟨(prop p hp).1, (prop p hp).2.2⟩
  let T (n : ℕ) := n * (δ / 2)
  have half := half_pos hδ
  have pos (n : ℕ) : 0 ≤ T n := mul_nonneg (Nat.cast_nonneg _) half.le
  have ind (n : ℕ) : P (T n) := by
    induction n with
    | zero =>
      intro p hp
      simp only [T, Nat.cast_zero, zero_mul, Ico_self, notMem_empty] at hp
    | succ n ih =>
      intro p hp hr
      have h : T (n+1) < T n + δ := by
        simp only [T, Nat.cast_add, Nat.cast_one]
        rarith [hδ]
      exact (step _ _ (pos _) ih (pos _) h p
        ⟨⟨(neg_nonpos.mpr ha).trans hp.1, hp.2.le⟩, by rwa [min_eq_left hp.1, mul_zero, add_zero]⟩).1
  intro p hp hr
  obtain ⟨n, hn⟩ := exists_nat_gt (p 0 / (δ / 2))
  have h : p 0 < T n := (div_lt_iff₀ half).mp hn
  apply step _ _ (pos n) (ind n) (pos n) (lt_add_of_pos_right _ hδ)
  have hp' := le_min (neg_nonpos.mpr ha) hp
  exact ⟨⟨hp, h.le⟩, by rarith [hr, hV * hp']⟩

/-- Uniform speed and outflow in a neighborhood of periodic normalized coefficients.
Coordinates and cones are physical since scale is positive. -/
public theorem stable_box {P : ℝ} (hP : 0 < P) (per : Function.Periodic g (tx P 0))
    (base : ∀ p, rad (sp p) ≤ R → Sliced (g p) ∧ ContinuousAt g p)
    (out : ∀ p, rad (sp p) = b →
      ∀ v, 0 < v 0 → bil (g p) v v ≤ 0 → 0 < sp p ⬝ᵥ sp v) :
    ∃ M > 0, ∃ ε > 0, ∀ p, rad (sp p) ≤ R → ∀ A : Mat 4 4, ‖A - g p‖ < ε →
      (A.IsSymm → Sliced A) ∧
      ∀ v, 0 < v 0 → bil A v v ≤ 0 →
      rad (sp v) ≤ M * v 0 ∧ (rad (sp p) = b → 0 < sp p ⬝ᵥ sp v) := by
  have small : ∃ s > 0, ∀ᶠ e in 𝓝 (0 : Mat 4 4), ∀ p ∈ box R 0 0 P,
      ((g p + e).IsSymm → Sliced (g p + e)) ∧
      ∀ v, bil (g p + e) v v ≤ 0 → ‖v‖ = 1 → 0 < v 0 →
      s * rad (sp v) ≤ v 0 ∧ (rad (sp p) = b → 0 < sp p ⬝ᵥ sp v) := by
    apply exists_threshold
    apply eventually_forall_compact (isCompact_box le_rfl)
    intro p hp
    have hr := le_edge le_rfl hp
    obtain ⟨hs,hc⟩ := base p hr
    let l := (𝓝 (0:ℝ) ×ˢ 𝓝 (0:Mat 4 4)) ×ˢ 𝓝 p
    have hG : Tendsto (fun z => g z.2 + z.1.2) l (𝓝 (g p)) := by
      rw [← add_zero (g p)]
      exact (hc.tendsto.comp tendsto_snd).add (tendsto_snd.comp tendsto_fst)
    apply (hG.eventually hs.eventually_symm).and
    apply eventually_forall_bil_unit hG
    intro v hv hu
    let l' := l ×ˢ 𝓝 v
    have tv : Tendsto (fun z => z.2 0) l' (𝓝 (v 0)) :=
      ((continuous_apply 0).tendsto v).comp tendsto_snd
    have ne : v 0 ≠ 0 := by
      have ker : SpacelikeKer (g p) (Pi.single 0 1) :=
        hs.spacelikeKer_iff.mpr (by rw [bil_single]; exact hs.inv_neg)
      simpa only [single_one_dotProduct] using ker.dot_ne hv (ne_zero_of_norm_one hu)
    rcases lt_or_gt_of_ne ne with h|h
    · exact (tv.eventually (gt_mem_nhds h)).mono fun _ hh hh' => (not_lt_of_ge hh'.le hh).elim
    have tp : Tendsto (fun z => sp z.1.2) l' (𝓝 (sp p)) :=
      (continuous_sp.tendsto p).comp (tendsto_snd.comp tendsto_fst)
    have ts : Tendsto (fun z => sp z.2) l' (𝓝 (sp v)) :=
      (continuous_sp.tendsto v).comp tendsto_snd
    have tend : Tendsto (fun z => z.1.1.1 * rad (sp z.2)) l' (𝓝 (0 * rad (sp v))) :=
      (tendsto_fst.comp (tendsto_fst.comp tendsto_fst)).mul ((continuous_rad.tendsto _).comp ts)
    have o : ∀ᶠ z in l', rad (sp z.1.2) = b → 0 < sp z.1.2 ⬝ᵥ sp z.2 := by
      rcases ne_or_eq (rad (sp p)) b with hr|hr
      · filter_upwards [((continuous_rad.tendsto _).comp tp).eventually (eventually_ne_nhds hr)]
          with z hz
        exact fun hh => (hz hh).elim
      · exact ((tp.dotProduct ts).eventually (lt_mem_nhds (out p hr v h hv))).mono fun _ hz _ => hz
    filter_upwards [tend.eventually_lt tv (by rwa [zero_mul]), o] with z hz ho
    exact fun _ => ⟨hz.le, ho⟩
  obtain ⟨s,hs,small⟩ := small
  obtain ⟨ε, hε, close⟩ := Metric.eventually_nhds_iff.mp small
  refine ⟨s⁻¹, inv_pos.mpr hs, ε, hε, ?_⟩
  intro p hp A hA
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hP (p 0) 0
  rw [zero_add] at hk
  let q := p - k • tx P 0
  have hq : sp q = sp p := by
    change sp p - k • sp (tx P 0) = _
    rw [sp_tx, smul_zero, sub_zero]
  have q0 : q 0 = p 0 - k • P := by
    change p 0 - k • tx P (0:V 3) 0 = _
    simp
  have hq' : q ∈ box R 0 0 P :=
    ⟨by rw [neg_zero,q0]; exact ⟨hk.1,hk.2.le⟩, by rwa [zero_mul, add_zero, hq]⟩
  rw [← dist_zero_right] at hA
  have good := close hA q hq'
  rw [show g q = g p from per.sub_zsmul_eq _, add_sub_cancel] at good
  obtain ⟨hsym,good⟩ := good
  refine ⟨hsym, ?_⟩
  intro v hv hb
  obtain ⟨r,hr,hv'⟩ := exists_pos_smul_unit (show v ≠ 0 from
    fun e => hv.ne' (congrFun e 0))
  specialize good (r • v) (bil_smul_nonpos hb _) hv' (show 0 < r * v 0 from mul_pos hr hv)
  rw [hq, sp_smul, rad_smul, abs_of_pos hr, mul_left_comm s, dotProduct_smul, smul_eq_mul] at good
  exact ⟨(le_inv_mul_iff₀ hs).mpr ((mul_le_mul_iff_right₀ hr).mp good.1),
    fun h => pos_of_mul_pos_right (good.2 h) hr.le⟩

end

/-! ## Applying at an interior launch -/

section

open _root_.Set _root_.Filter PDE PDE.Ein Interior Interior.Service Merger
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology

section Margin

variable [BaseStation] [Service]

/-- A speed and outflow criterion on perturbations of base fields,
with constants allowing a margin `z` for the negative-time extension. -/
public def HasRoom (z : IZone) : Prop :=
  z.a < margin ∧
  ∃ M > 0, 0.1302 ≤ 0.1303 - M * z.a ∧
    ∃ ε > 0, ∀ p : V 4, rad (sp p) ≤ 0.13035 →
      ∀ A : Mat 4 4, ‖A - BaseStation.i p‖ < ε →
        (A.IsSymm → Sliced A) ∧
        ∀ v, 0 < v 0 → bil A v v ≤ 0 →
          rad (sp v) ≤ M * v 0 ∧
          (rad (sp p) = 0.1303 → 0 < sp p ⬝ᵥ sp v)

/-- Choose the past margin in advance. -/
@[instance_reducible, expose]
public def preparedZone : IZone :=
  @Classical.epsilon _ ⟨⟨1, one_pos⟩⟩ HasRoom

section

variable [BaseOK] [IBase]

/-- Obtain room from the usual station hypotheses,
continuity of the station
and positivity of the service margin. -/
public theorem prepared_room
    (cont : ∀ p, rad (sp p) < 0.1304 → ContinuousAt BaseStation.i p)
    (pos : 0 < margin) : HasRoom preparedZone := by
  obtain ⟨M,hM,ε,hε,stable⟩ := stable_box (R := 0.13035)
    BaseOK.P_pos BaseOK.period_i (fun p hp => by
      have h := hp.trans_lt (show (0.13035:ℝ) < 0.1304 by norm_num)
      exact ⟨IBase.sliced p h, cont p h⟩) IBase.out
  obtain ⟨a,ha,ha'⟩ := exists_between
    (lt_min pos
      (div_pos (by norm_num : (0:ℝ) < 0.1303 - 0.1302) hM))
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  refine Classical.epsilon_spec ⟨⟨a,ha⟩, ha₁, M, hM, ?_, ε, hε, stable⟩
  exact le_sub_comm.mp ((lt_div_iff₀' hM).mp ha₂).le

omit [BaseOK] [IBase] in
public theorem margin_of_room (room : HasRoom preparedZone) : @IMargin preparedZone _ := by
  let := preparedZone
  exact ⟨room.1.le⟩

end

variable [Target] [BaseOK] [BiGauge] [BiSeries] [Scene] [Interior.API] [IBase] [ISeries]

private theorem prepared_sb : HasRoom preparedZone :=
  prepared_room (fun p h => (ISeries.limit p h).contDiffAt.continuousAt) Interior.API.margin_pos

public theorem prepared_margin : @IMargin preparedZone _ :=
  margin_of_room prepared_sb

end Margin

section Field

open WaveRequest

/-- Our actual fields after launching. -/
@[instance_reducible, expose]
public def actual [Service] [WaveRequest] [IZone] : IField where
  i n := (run n (req n)).u
  c n := (run n (req n)).c
  margin := IZone.a
  margin_pos := IZone.pos

public theorem actual_performance [Service] [WaveRequest] [IZone] :
    @IPerformance _ _ actual := by
  let := actual
  exact ⟨fun _ => rfl, fun _ => rfl⟩

public theorem actual_rule [Service] [WaveRequest] [IZone] :
    @IRule _ actual := by
  let := actual
  exact ⟨rfl⟩

end Field

section Exact

variable [Service]

private lemma tube_nhds {p : V 4} (hp : p ∈ tube) : tube ∈ 𝓝 p :=
  ((continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds hp.1)).and
    ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hp.2))

private lemma tube_zero (h : 0 < margin) {x : V 3} (hx : x ∈ disk) : tx 0 x ∈ tube :=
  ⟨by simpa, by rwa [sp_tx]⟩

variable [BiGauge] {s : Solution} {r : Request}

private lemma phys_smooth (hs : Exact r s) {p : V 4} (hp : p ∈ tube) :
    ContDiffAt ℝ ∞ s.phys p :=
  ((contDiff_const.mul ((contDiff_apply ℝ ℝ (0:Fin 4)).neg.add
    (hs.c_smooth.comp (contDiff_apply ℝ ℝ (0:Fin 4))))).exp.contDiffAt).smul
      (hs.smooth.contDiffAt (tube_nhds hp))

private lemma phys_position (hs : Exact r s) (h : 0 < margin)
    (x : V 3) (hx : x ∈ disk) : slice s.phys 0 x = r.d x := by
  simp [slice, Solution.phys, contracting, stamp, hs.c_zero 0 h, hs.data x hx]

private lemma phys_velocity (hs : Exact r s) (h : 0 < margin)
    (x : V 3) (hx : x ∈ disk) : slice (pd 0 s.phys) 0 x = r.physVel x := by
  let e (p : V 4) := Real.exp ((-2) * p 0)
  let p : V 4 := tx 0 x
  have hg : s.phys =ᶠ[𝓝 p] e • s.u := by
    filter_upwards [((continuous_apply (0 : Fin 4)).tendsto p).eventually
      (gt_mem_nhds (by simpa [p] using h : p 0 < margin))] with q hq
    change Real.exp (2 * (-q 0 + s.c (q 0))) • s.u q = Real.exp (-2 * q 0) • s.u q
    rw [hs.c_zero _ hq, add_zero, mul_neg, neg_mul]
  have hd := (((ContinuousLinearMap.proj (0:Fin 4)).hasFDerivAt (x := p)).const_mul
    (-2:ℝ)).exp
  have hp : pd 0 e p = -2 := by
    refine hd.pd.trans ?_
    simp [p]
  have hu := (hs.smooth.contDiffAt (tube_nhds (tube_zero h hx))).differentiableAt (by decide)
  have he : DifferentiableAt ℝ e p := hd.differentiableAt
  change pd (0:Fin 4) s.phys (p : V 4) = _
  refine hg.pd_eq.trans ((pd_smul he hu).trans ?_)
  rw [hp, show e p = 1 by simp [e,p], hs.data x hx,
    neg_smul, one_smul, add_comm]
  exact congrArg (· + -((2:ℝ) • r.d x)) (hs.velocity x hx)

end Exact

section

open WaveRequest
open scoped Assembly.Target

section

variable [Run] [BaseStation] [BiGauge] [BiSeries] [Scene] [Service]
  [WaveRequest] [WaveLaunch] [IUniform] [Evolution] [CauchyAPI]

public theorem actual_solution
    (room : HasRoom preparedZone)
    (serve : ∀ᶠ n in atTop, ∀ r, Ready n r → Exact r (run n r)) :
    letI := preparedZone
    letI := actual
    IFacts ∧ IGauge := by
  let := preparedZone
  let := actual
  suffices h : ∀ᶠ n in atTop,
      (∀ p, -IZone.a < p 0 → rad (sp p) < 0.1302 →
        (ContDiffAt ℝ ∞ (IField.phys n) p ∧ Sliced (IField.phys n p)) ∧
        Coord.ricci (IField.phys n) p = Run.lambda n • IField.phys n p ∧
        (0.124 < rad (sp p) → C BiGauge.i (IField.phys n) p = 0)) ∧
      (∀ x, rad x < 0.1302 →
        let g := IField.phys n
        let G := slice g 0
        (dataH G x, dataK G (slice (pd 0 g) 0) x) = Run.d n x) from
    ⟨⟨h.mono fun _ h p a b => (h.1 p a b).1,
      h.mono fun _ h p a b => (h.1 p a b).2.1,
      h.mono fun _ h => h.2⟩,
      ⟨h.mono fun _ h p a b => (h.1 p a b).2.2⟩⟩

  obtain ⟨hab,M,hM,hR,ε,hε,robust⟩ := room
  have hmargin := IZone.pos.trans hab
  have h₁ : (0.13035:ℝ) < 0.1304 := by norm_num
  have h₂ : (0.1303:ℝ) < 0.13035 := by norm_num
  have h₃ : (0.1302:ℝ) < 0.13035 := by norm_num
  filter_upwards [WaveLaunch.ok, serve, IUniform.close h₁ ε hε]
    with n ok serve close
  simp only [dist_eq_norm] at close
  let s := run n (req n)
  have hs : Exact (req n) s := serve _ ok.ready

  -- Slicing and initial data on a disk through the cylinder face.
  have sliced (p : V 4) (ht : -margin < p 0) (hr : rad (sp p) < 0.13035) :
      Sliced (s.phys p) :=
    ((robust p hr.le (s.u p) (close _ p ht hr.le)).1
      (hs.symm p ⟨ht, hr.trans h₁⟩)).smul (Real.exp_pos _)
  let G := slice s.phys 0
  let H := slice (pd 0 s.phys) 0
  have hdata (x) (hx : x ∈ disk) :
      G =ᶠ[𝓝 x] (req n).d ∧ H =ᶠ[𝓝 x] (req n).physVel := by
    have e : ∀ᶠ y in 𝓝 x, y ∈ disk :=
      continuous_rad.continuousAt.eventually (gt_mem_nhds hx)
    exact ⟨e.mono (phys_position hs hmargin), e.mono (phys_velocity hs hmargin)⟩

  -- Apply constraint propagation.
  have prop := vacuum_of_delay (S := s.S) (g := s.phys) (Run.lambda n)
    hab IZone.pos.le hM.le h₂
    (fun p ht hr =>
      let hp : p ∈ tube := ⟨ht, hr.trans h₁⟩
      ⟨(hs.S_smooth.contDiffAt (tube_nhds hp)).of_le (by decide),
        (phys_smooth hs hp).of_le (by decide), sliced p ht hr⟩)
    (fun x hx => by
      have hx' : x ∈ disk := hx.trans h₁
      have eq : slice s.S 0 x = slice BiGauge.i 0 x :=
        hs.S_eq _ (tube_zero hmargin hx') (Or.inl <| by simpa)
      obtain ⟨hG,hH⟩ := hdata x hx'
      exact (CauchyAPI.constrainedAtΛ_congr eq hG hH).mpr (ok.constrained x hx'))
    ⟨margin, hmargin, fun t _ ih p hp hr => by
      rw [FΛ, symmMat_of_isSymm (sliced p hp.1 hr).isSymm, ← ok.lam_eq]
      apply hs.equation p ⟨hp.1, hr.trans h₁⟩
      right
      intro y _ hyt hyr
      exact ih y ⟨hyt.1.le, hyt.2.trans (sub_lt_iff_lt_add.mpr hp.2)⟩ hyr⟩
    (fun p hp hr v hv hv' => by
      have ht := (neg_lt_neg hab).trans_le hp
      have hr' := hr.trans h₂.le
      rw [Solution.phys, contracting, smul_bil] at hv'
      apply (robust p hr' (s.u p)
        (close _ p ht hr')).2 v hv
      exact (neg_of_mul_neg_right hv' (Real.exp_pos _).le).le)

  constructor
  · intro p hp hr
    obtain ⟨hc,hvac⟩ := prop p hp.le (hr.le.trans hR)
    have ht := (neg_lt_neg hab).trans hp
    have htube : p ∈ tube := ⟨ht, (hr.trans h₃).trans h₁⟩
    refine ⟨⟨phys_smooth hs htube, sliced p ht (hr.trans h₃)⟩, hvac, fun hr' => ?_⟩
    have eq := hs.S_eq p htube (.inr hr'.le)
    unfold C at hc
    rw [eq] at hc
    exact hc
  · intro x hx
    have hx' : x ∈ disk := (hx.trans h₃).trans h₁
    obtain ⟨hG,hH⟩ := hdata x hx'
    refine (Prod.ext ?_ ?_).trans (ok.data x hx')
    · exact congrArg sliceMetric hG.eq_of_nhds
    · exact CauchyAPI.dataK_congr hG hH.eq_of_nhds

end

variable [Run] [BaseStation] [BaseOK] [BiGauge] [BiSeries] [Scene] [Service]
  [WaveRequest] [WaveLaunch] [Interior.API] [IBase] [ISeries] [IUniform]
  [Evolution] [CauchyAPI]

public theorem makeIFacts : @IFacts _ (@actual _ _ preparedZone) :=
  (actual_solution prepared_sb Interior.API.exact).1

public theorem makeIGauge : @IGauge (@actual _ _ preparedZone) _ :=
  (actual_solution prepared_sb Interior.API.exact).2

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Launch.preparedZone SmoothBranching.Launch.prepared_margin
  SmoothBranching.Launch.actual SmoothBranching.Launch.actual_performance SmoothBranching.Launch.actual_rule
  SmoothBranching.Launch.makeIFacts SmoothBranching.Launch.makeIGauge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
