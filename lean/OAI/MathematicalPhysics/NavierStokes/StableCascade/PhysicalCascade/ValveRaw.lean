module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Valve
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Snapshot
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.Water.Optic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar


open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade.Valve

open Analysis.AsymptoticField Set Calendar Mesh Filter Topology Ribbon
open scoped ContDiff FastVector

/-! ## Turning fields through the poses -/

section
open CascadeTransport.Raw.Water

private lemma see_continuous (χ : Screen) (m : ℕ) :
    Continuous (fun z : Optic × Sm (2 * (m + 1)) =>
      (see χ z.1 z.2).atOrder m) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let K : Set (Optic × Sm (2 * (m + 1))) := Metric.closedBall 0 (‖x‖ + 1)
  have P : 1 ≤ ‖x‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
  have bound (z : K) : max ‖z.val.1‖ ‖z.val.2‖ ≤ ‖x‖ + 1 :=
    mem_closedBall_zero_iff.mp z.property
  have h : Soft (fun z : K => z.val.2) :=
    ⟨(Sm.lower (Nat.zero_le _)).uniformContinuous.comp
      (uniformContinuous_snd.comp uniformContinuous_subtype_val),
      _, fun z => le_of_max_le_right (bound z)⟩
  have u := (h.remap (by omega) χ
    (uniformContinuous_fst.comp uniformContinuous_subtype_val)
    P (fun z => le_of_max_le_left (bound z))).half.continuous
  refine ContinuousOn.continuousAt (s := K) ?_
    (Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball, dist_zero_right]; exact lt_add_one _))
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((Sm.lower (Nat.le_succ m)).continuous.comp u)

open Classical in
/-- A scaled tilt of a packet wind during an interval.
No price for movement of poses (or of wind) in time; motion pricing is
elsewhere. The fields are càdlàg in all grades. -/
theorem tilt {a b} {p : ℝ → Seat} {α : ℝ → ℝ}
    (cp : IsCad p) (ca : IsCad α)
    {k R} (f : PktStream k R) {P A B} (hB : 0 ≤ B)
    (hp : ∀ t ∈ Ico a b, (p t).Bounds P)
    (ha : ∀ t ∈ Ico a b, ‖α t‖ ≤ A)
    (fee : A * (P ^ (k + 1) * ‖f‖) ≤ B) :
    ∃ w : Breeze k,
      (∀ t, ⇑(w t) =
        if t ∈ Ico a b then α t • (p t).turn (f t) else 0) ∧ ‖w‖ ≤ B := by
  -- Mask is one everywhere the transformed wind can be active.
  let r := max 0 (P * (R + P))
  let χ : Screen := ⟨r, r + 8192, le_max_left .., by rw [add_sub_cancel_left]⟩
  let w := Breeze.mk (fun t => if t ∈ Ico a b then α t • see χ (hear (p t)) (f t) else 0)
    (fun m => by
      have g := ((cp.map continuous_hear).prod (f.isCad_all _)).map (see_continuous χ m)
      convert (Cad.segment a b (Cad.mk _ ((ca.prod g).map continuous_smul))).isCad using 1
      funext t
      rw [Cad.segment_apply]
      split <;> rfl)
  have hw (t) : ⇑(w t) = if t ∈ Ico a b then α t • (p t).turn (f t) else 0 := by
    simp only [w, Breeze.coe_mk]
    split
    next ht =>
      funext x
      rw [Pi.smul_apply, Sm.smul_apply, see_hear, Seat.turn]
      by_cases h : f t ((p t).place x) = 0
      · rw [h, map_zero, smul_zero]
      · have hx := mem_closedBall_zero_iff.mp (f.support_subset t h)
        have bound := ((hp t ht).home _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left hx _) (hp t ht).nonneg)
        rw [Seat.home_place] at bound
        rw [χ.one (bound.trans (le_max_right ..)), one_smul]
    · rfl
  refine ⟨w, hw, w.norm_le_iff.mpr fun t => ?_⟩
  refine (Sm.norm_le_iff _).mpr ?_
  rw [hw]
  split
  next ht =>
    intro x _
    refine (((hp t ht).turn_jet zero_le_one
      (((f t).jet _).weaken (f.norm_apply_le _))).const_smul (α t)).weaken ?_
    exact (mul_le_mul_of_nonneg_right (ha t ht)
      (mul_nonneg (pow_nonneg (hp t ht).nonneg _) (norm_nonneg _))).trans fee
  · exact (Sm.norm_le_iff (0 : Sm k)).mp (by rwa [norm_zero])

end

open FrameRegistration.Raw (Bundle P α)

private lemma seat_cad [Params] (b : Bundle) : IsCad fun t => (P b t).seat := by
  have chart (x : FrameRegistration.Raw.Chart) : IsCad (FrameRegistration.Raw.lookChart x) :=
    x.1.isCad.prod (x.2.1.isCad.prod x.2.2.isCad)
  have seat : Continuous (fun q => (FrameRegistration.Raw.frame q).seat) := by
    apply Seat.continuous_of_coords
    · simp only [Frame.seat_lin]
      exact (continuous_snd.fst.max continuous_const).smul
        ((FrameRegistration.Raw.contDiff_rot (n := 0)).continuous.comp continuous_fst)
    · exact (EuclideanSpace.equiv _ ℝ).symm.continuous.comp continuous_snd.snd
  exact (chart _).map seat

private theorem curl_norm (F : Frame) (a : ℝ)
    {f : Flow} (hf : Differentiable ℝ f) (y) :
    ‖curl (a • F.seat.turn f) y‖ = ‖a‖ * ‖curl f (F.space y)‖ := by
  have cs (c : ℝ) (g : Flow) : curl (c • g) y = c • curl g y :=
    curl_op.const_smul _ _ _
  rw [F.seat_turn, cs, cs, F.curl_pull hf, norm_smul,
    norm_smul_of_nonneg (sq_nonneg _), F.norm_vort,
    inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ F.ne)]

/-! ## Packets on ballots -/

section
variable {k : ℕ} {f : Flow} {R : ℝ}

private theorem exists_pkt (hf : ContDiff ℝ ∞ f) (hs : coordDivergence f = 0)
    (hu : Function.support f ⊆ {x | ‖x‖ ≤ R}) :
    ∃ p : Pkt k R, ⇑p = f := by
  have sub : Function.support f ⊆ Metric.closedBall 0 R :=
    fun x hx => mem_closedBall_zero_iff.mpr (hu hx)
  have cpt := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) sub
  exact ⟨Pkt.mk (Sm.mk f fun n => contDiff_bc ((contDiff_infty.mp hf) n) cpt) hs sub, rfl⟩

end

variable [Scale] [p : Params] [SlotSession] [Calendar] [Almanac] [Command] [Cabled]
variable {i : ℕ}

private theorem gust_admits (s : Session i) (t : ℝ) :
    ∃ a j, AdmitsVent i a j (gust s t) := by
  rcases Cabled.covered s t with z | ⟨a, ha, j, _, ht⟩
  · rw [z]; exact ⟨0, 0, admits_vent_zero _ _ _⟩
  · rw [Cabled.apply s ha ht]; exact ⟨_, _, admits_vent _ _ _ _⟩

private theorem gust_cad (s : Session i) {k : ℕ} (f : ℝ → Sm k)
    (hf : ∀ t, ⇑(f t) = gust s t) : IsCad f := by
  let g := Function.invFun (fun z : Sm k => (z : Flow))
  have eq : f = fun t => g (gust s t) := by
    funext t
    rw [← hf t]
    exact (Function.leftInverse_invFun DFunLike.coe_injective _).symm
  rw [eq]
  exact Cabled.stepwise s g

/-- Unposed gust fits the staircase ball. Also used on trips. -/
theorem exists_minus (s : Session i) (h : acr 1068 i ≤ cash 218.1 i) :
    ∃ f : PktStream m (cash 218.1 i),
      (∀ t, ⇑(f t) = gust s t) ∧ ‖f‖ ≤ (high 956 i)⁻¹ := by
  have pkt (t) : ∃ g : Pkt m (cash 218.1 i), ⇑g = gust s t := by
    obtain ⟨_, _, hv⟩ := gust_admits s t
    exact exists_pkt hv.smooth hv.sol fun _ hx => le_trans (hv.support hx) h
  choose g hg using pkt
  let f := PktStream.mk (Breeze.mk (fun t => (g t).toSm)
    fun _ => gust_cad s _ hg) (fun t => (g t).divg_eq_zero) fun t => (g t).support_subset
  refine ⟨f, hg, f.norm_le_iff.mpr fun t => (Sm.norm_le_iff _).mpr ?_⟩
  rw [show ⇑(f t) = _ from hg t]
  obtain ⟨_, _, hv⟩ := gust_admits s t
  exact hv.size

end StableCascade.PhysicalCascade.Valve

namespace StableCascade.PhysicalCascade.Slice

open Analysis.AsymptoticField Set Calendar Mesh
open PoseLine (bundle Given)
open scoped FastVector

/-! ## Pose clearance for the seal criteria -/

variable [Scale] [p : Params] {i a j : ℕ} {t : ℝ}

section

variable [Calendar]

theorem first_main (ht : t ∈ slice i a j) (hn : 0.13 ≤ t) :
    time i a j ∈ wakes i :=
  ⟨(slice_after_land (slice_left (slice_positive ht))).mpr
    ((slice_after_land ht).mp hn), (time_lt_last ..).le⟩

theorem known_time {a j} (h : Mature i a j) : 0.18 ≤ time i a j := by
  rcases a.eq_zero_or_pos with rfl | ha
  · exact (time_assign i).ge.trans (time_mono _ _ (h.resolve_left (by omega)).le)
  · exact le_trans (by norm_num) (one_le_time ha _ _)

variable [Separated p] [Tropical.Funded i] [Almanac] [Stamped i]

theorem wave (ht : t ∈ slice i a j) (hn : 0.13 ≤ t) (x) :
    |D i (time i a j) x - D i t x| ≤ 0.001 := by
  refine le_trans (Stamped.d.near (first_main ht hn)
    ⟨hn, le_of_lt (ht.2.trans (time_lt_last ..))⟩ ?_
    (by rw [sub_self, norm_zero]; bank)) (Eyelet.pad_le.trans (by norm_num))
  rw [abs_sub_comm]
  exact (slice_dist ht).trans (by bank)

end

variable [SlotSession] [PoseLine] (s : Session i)

section

variable [Almanac] [FitsMain i]

theorem pose_back (ht : t ∈ FrameRegistration.Raw.main i) {y B}
    (hy : ‖(poseP s t).seat.place y‖ ≤ B) (hB : B ≤ big 284 i) :
    ‖y‖ ≤ (vpow 0.09 i)⁻¹ + B := by
  rw [Frame.seat_place] at hy
  have d := (FitsMain.back s ht).move (hy.trans hB)
  simp at d
  exact (norm_le_norm_sub_add _ _).trans (add_le_add d hy)

variable [Calendar] [Separated p] [Tropical.Funded i] [Stamped i]

/-- Through-time slip, read even in moving coordinates. -/
theorem posed_wave (ht : t ∈ slice i a j) (hm : t ∈ FrameRegistration.Raw.main i) (y) :
    |D i (time i a j) ((poseP s t).space y) - D i t y| ≤ 0.002 :=
  (abs_sub_le _ _ _).trans ((add_le_add (wave ht hm.1 _)
    ((FitsMain.there s hm).mask y)).trans (by norm_num))

omit [Calendar] in
theorem marker {y} (hy : (poseP s 0.18).seat.place y ∈ (assist i).cover) :
    ‖y‖ ≤ 1.42 * dRad i ∧ 0.55 ≤ D i 0.18 y := by
  have hm := marker_time i
  have hy' : ‖(poseP s 0.18).seat.place y‖ ≤ 1.41 * dRad i :=
    mem_closedBall_zero_iff.mp hy
  have h' := pose_back s hm hy' (by bank)
  have eps : (vpow 0.09 i)⁻¹ ≤ 0.01 * dRad i := by bank
  have h'' : ‖y‖ ≤ 1.42 * dRad i := by linear_combination h' + eps
  refine ⟨h'', ?_⟩
  rw [Stamped.rounds ⟨hm.1, hm.2.le⟩
    (le_add_of_le_of_nonneg (by norm_num) (by bank))]
  exact le_max_of_le_right (le_min (by norm_num) (by
    have hd := (div_le_iff₀ (scalePower_pos _ _)).mpr h''
    exact le_trans (by norm_num) (sub_le_sub_left hd _)))

end

/-! ## Effective speed -/

abbrev speed := FrameRegistration.Raw.α (bundle s)

variable [Calendar] [Separated p] [Tropical.Funded i]
variable [Width] [Intake] [Helm.Pinpoint] [FrameRegistration.Score]

theorem speed_safe (P : Given i) (s : Session i) (t : ℝ) :
    FrameRegistration.Raw.Safe (speed s t) :=
  FrameRegistration.Raw.near_one (((P.snug s).rate t).trans (by bank))

theorem speed_le (P : Given i) (s : Session i) (t : ℝ) :
    |speed s t| ≤ 2 := by
  rw [abs_of_pos (speed_safe P s t).pos]
  exact (speed_safe P s t).2

end StableCascade.PhysicalCascade.Slice

namespace StableCascade.PhysicalCascade.Valve

open Analysis.AsymptoticField Set Calendar Mesh Filter Ribbon Slice
open PoseLine (bundle Given)
open scoped FastVector

/-! ## Main chamber ingress -/

section

variable [Scale] [params : Params] [Separated params] [SlotSession] [Almanac] [Calendar]
  [PoseLine] [Command] {i : ℕ} [Tropical.Funded i] [Stamped i] [FitsMain i]

private theorem exists_charge (s : Session i) :
    ∃ g : Pkt m (1.42 * dRad i),
      ⇑g = (poseM s)⁻¹ ^ 2 • (poseP s 0.18).seat.pull (grant s) ∧
      ‖g‖ ≤ Real.exp (-(xFund i ^ (0.98 : ℝ))) ∧
      ∀ y, g y ≠ 0 → 0.55 ≤ D i 0.18 y := by
  let a := (poseM s)⁻¹ ^ 2
  let p := (poseP s 0.18).seat
  let f := a • p.pull (grant s)
  have e : AdmitsEdit i (assist i) (grant s) := admits_edit _ _ _
  have sol : coordDivergence f = 0 := by
    funext y
    refine (coordDivergence_op.const_smul _ _ _).trans ?_
    rw [p.divg_pull (e.smooth.differentiable (by decide) _), e.sol]
    simp
  have supp (y) (hy : f y ≠ 0) : ‖y‖ ≤ 1.42 * dRad i ∧ 0.55 ≤ D i 0.18 y := by
    apply marker s
    apply e.support
    change grant s (p.place y) ≠ 0
    exact fun hz => hy (by simp [f, Seat.pull, hz])
  obtain ⟨g, hg⟩ := exists_pkt (k := m)
    ((p.pull_smooth e.smooth).const_smul a) sol (fun y hy => (supp y hy).1)
  change ⇑g = f at hg
  refine ⟨g, hg, g.norm_le_iff.mpr ?_, by rw [hg]; exact fun y hy => (supp y hy).2⟩
  rw [hg]
  have pp : p.Bounds 2 := (FitsMain.there s (marker_time i)).seat
  intro y _
  refine ((pp.pull_jet zero_le_one (e.size _ trivial)).const_smul a).weaken ?_
  have eq (z : ℝ) : xFund i ^ z = scalePower (params.S 165 * z) i :=
    (Real.rpow_mul (Scale.pos i).le _ _).symm
  rw [eq, eq]
  unfold a
  rw [norm_pow]
  bank [(FitsMain.rate s).1]

variable [Cabled]

private theorem gust_core (s : Session i)
    {t y} (ht : 0.18 ≤ t) (hy : 0.76 ≤ D i t y) :
    ‖curl (gust s t) ((poseP s t).space y)‖ ≤ chilly 0.0025 i := by
  rcases Cabled.covered s t with e | ⟨a, ha, j, _, hj⟩
  · rw [e, curl_op.zero, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le
  · rw [Cabled.apply s ha hj]
    refine (admits_vent _ _ _ _).core ((slice_after_assign hj).mp ht) ?_
    have hm : t ∈ FrameRegistration.Raw.main i :=
      ⟨le_trans (by norm_num) ht, hj.2.trans (time_lt_last ..)⟩
    linear_combination hy + (abs_le.mp (posed_wave s hj hm y)).1

variable [Width] [Intake] [Helm.Pinpoint] [FrameRegistration.Score]

open Classical in
private theorem exists_main (P : Given i) (s : Session i) :
    ∃ g : PktStream m (cash 218.1 i),
      (∀ t, ⇑(g t) = if t ∈ FrameRegistration.Raw.main i then speed s t •
        (poseP s t).seat.turn (gust s t)
        else 0) ∧
      ‖g‖ ≤ (high 955 i)⁻¹ ∧
      ∀ t y, 0.18 ≤ t → 0.76 ≤ D i t y → ‖curl (g t) y‖ ≤ chilly 0.0024 i := by
  obtain ⟨f, hf, hf'⟩ := exists_minus s (by bank)
  have ca : IsCad (speed s) := .add (.const 1) (bundle s).1.1.1.2.1.isCad
  obtain ⟨wind, hw, cost⟩ := tilt (B := (high 955 i)⁻¹) (a := 0.13) (b := lastTime i)
    (seat_cad (bundle s)) ca f (inv_nonneg.mpr (scalePower_pos ..).le)
    (fun _ ht => (FitsMain.there s ht).seat) (fun _ _ => speed_le P s _) (by bank [hf'])
  simp_rw [hf] at hw
  have sol (t) : coordDivergence (wind t) = 0 := by
    rw [hw]
    split
    · rw [← hf t]
      funext y
      refine (coordDivergence_op.const_smul _ _ _).trans ?_
      rw [Seat.divg_turn _ ((f t).differentiable _), f.divg_eq_zero]
      simp
    · exact coordDivergence_op.zero
  have supp (t) : Function.support (wind t) ⊆ Metric.closedBall 0 (cash 218.1 i) := by
    rw [hw]
    split
    next ht =>
      intro y hy
      obtain ⟨_, _, he⟩ := gust_admits s t
      refine mem_closedBall_zero_iff.mpr
        ((pose_back s ht (he.support ?_) (by bank)).trans (by bank))
      exact fun hz => hy (by rw [Pi.smul_apply, Seat.turn, hz, map_zero, smul_zero])
    · simp
  let g := PktStream.mk wind sol supp
  refine ⟨g, hw, cost, fun t y ht hy => ?_⟩
  change ‖curl (wind t) y‖ ≤ _
  rw [hw]
  split
  · rw [curl_norm _ _ (show Differentiable ℝ (gust s t) by
      rw [← hf t]; exact (f t).differentiable)]
    exact (mul_le_mul (speed_le P s t) (gust_core s ht hy)
      (norm_nonneg _) (by norm_num)).trans (by bank)
  · rw [curl_op.zero, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

end

theorem valveStep :
    WStep (PoseLine.Charged Classic Cabled) (Valve : Paid) := by
  filter_upwards [eventually_isSeparated] with params hp
  intros
  classical
  choose! m hm using fun i (_ : Tropical.Funded i) (s : Session i) => exists_minus s (by bank)
  choose! c hc using fun i (_ : Tropical.Funded i) (_ : Stamped i) (_ : FitsMain i) =>
    exists_charge (i := i)
  choose! g hg using fun i (_ : Tropical.Funded i) (_ : Stamped i) (_ : FitsMain i) =>
    exists_main (i := i)
  let v : Valve := ⟨fun {i} => m i, fun {i} => g i, fun {i} => c i⟩
  refine ⟨v, ?_⟩
  constructor
  filter_upwards [eventually_funded, PoseLine.Charged.good, Classic.good]
    with i hi P stamp
  have fits := placing P
  specialize hm i hi
  specialize hc i hi stamp fits
  specialize hg i hi stamp fits P
  rw [← show minus = m i from rfl] at hm
  rw [← show charge = c i from rfl] at hc
  rw [← show main = g i from rfl] at hg
  refine {
    minus_eq := fun s => (hm s).1
    main_eq := fun s {t} ht => ((hg s).1 _).trans (ite_eq_left ht)
    off_main := fun s {t} ht => ((hg s).1 _).trans (ite_eq_right ht)
    charge_eq := fun s => (hc s).1
    minus_le := fun s => (hm s).2
    main_le := fun s => (hg s).2.1
    core := fun s => (hg s).2.2 _ _
    charge_le := fun s => (hc s).2.1
    spot := fun s => (hc s).2.2 _
    past := ?_
    charge_past := ?_
    blank := ?_
  }
  · intro s u a j h t ht
    constructor
    · apply DFunLike.coe_injective
      rw [(hm s).1, (hm u).1, Cabled.velocity h t ht]
    · apply DFunLike.coe_injective
      rw [(hg s).1, (hg u).1, Cabled.velocity h t ht]
      split
      · unfold speed poseP
        rw [(P.past h).rate ht, (P.past h).main ht.le]
      · rfl
  · intro s u a j h h'
    have hb : Before 0 (assign i) a j := by
      unfold Before
      unfold Mature at h'
      omega
    have h₁ : poseM s = poseM u := (P.past h).scale (le_trans (by norm_num) (known_time h'))
    have h₂ : poseP s 0.18 = poseP u 0.18 := (P.past h).main (known_time h')
    apply DFunLike.coe_injective
    rw [(hc s).1, (hc u).1, grant, grant, h₁, h₂, Cabled.control h hb]
  · intro s hs
    refine ⟨Breeze.ext fun t => DFunLike.coe_injective ?_,
      Breeze.ext fun t => DFunLike.coe_injective ?_, DFunLike.coe_injective ?_⟩
    · rw [(hm s).1, Cabled.blank hs]
      rfl
    · rw [(hg s).1, Cabled.blank hs, Seat.turn_zero, smul_zero, ite_self]
      rfl
    · rw [(hc s).1, grant, hs, edit_zero, Seat.pull_zero, smul_zero]
      rfl

end StableCascade.PhysicalCascade.Valve

end

end OAI.MathematicalPhysics.NavierStokes
