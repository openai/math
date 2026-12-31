module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
public import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts


open OAI.Analysis AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Relay.Helm

open AsymptoticField Set PressureFeedback Cadence
open BufferedCylinder (Day Hall)
open Real (exp)
open scoped FastCol

namespace Registry

variable [Scale] [p : Params]

/-! ## Geometry (`Documented`) -/

lemma vector {b h : ℝ} (hh : horiz ≤ h) {v : 𝓡 × AsymptoticVector3} (hv : v ∈ dirs b h) :
    ‖v.2‖ ≤ exp (-horiz) := by
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => (hv.2 j).trans ?_
  split
  · exact Real.exp_le_exp.mpr (neg_le_neg hh)
  · exact le_rfl

lemma height {b h : ℝ} {v : 𝓡 × AsymptoticVector3} (hv : v ∈ dirs b h) :
    ‖v.2 2‖ ≤ exp (-h) := by simpa using hv.2 2

section
variable [HarmonicTransfer.FarApart]

lemma dir {y : AsymptoticVector3} {h : ℝ} (hh : p.B 811 ≤ h)
    (hy : (0, y) ∈ dirs 0 h) :
    ‖y‖ ≤ exp (-p.B 281) ∧ ‖y 2‖ ≤ exp (-p.B 811) :=
  ⟨(vector ((show horiz ≤ p.B 811 by separate).trans hh) hy).trans (by trop []),
    (height hy).trans (Real.exp_le_exp.mpr (neg_le_neg hh))⟩

lemma wide {y : AsymptoticVector3} (hy : (0, y) ∈ dirs 0 Ship.boom) :
    ‖y‖ ≤ exp (-p.B 281) ∧ ‖y 2‖ ≤ exp (-p.B 811) :=
  dir (by separate) hy
end

lemma yardWide [HarmonicTransfer.FarApart] [Material.Farm]
    [YardLaws] (r) : Ship.Wide (yard r) := by
  intro x hx y hy
  apply YardLaws.stable hx
  simpa using (wide hy).1

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion (Room Stage Marker)
open Material (Farm)

section
variable [HarmonicTransfer.FarApart] [LaunchLabels.Address]
  [Material.Farm] [FinalInsertion.Room] [FinalInsertion.Location]

lemma dx (j) :
    ‖Room.world.dx j‖ ≤ exp (if j = 2 then p.B 811.3 else horiz) := by
  rw [FinalInsertion.Location.dx]
  unfold FinalInsertion.labels PortEnvironment.Era.small FinalInsertion.width
  split
  · rw [Geo.norm_rod (Real.rpow_pos_of_pos ((Real.exp_pos _).trans_le GridOK.v.lo) _)]
    trop [GridOK.v.lo, GridOK.v.hi]
  · rw [Geo.norm_rod (Real.exp_pos _)]
    trop []

omit [GridOK] in
lemma da (i) :
    ‖Room.world.da i‖ ≤ exp (Deck.angleRate i) := by
  rw [FinalInsertion.Location.da]
  unfold Deck.angleRate FinalInsertion.width
  beta_reduce
  split
  · rename_i hi
    rw [ite_eq_right (by omega), norm_cpowN]
    trop []
  · rename_i hi
    rw [ite_eq_left (by omega), Geo.norm_rod (Real.exp_pos _)]
    trop []

end

private lemma start_lt : t2.start nodeV < PressureLaw.hand (-1) :=
  (Atlas.start_neck Atlas.nodeV_le).trans <| GridOK.neck_lt.trans <|
    (by norm_num : (0.295 : 𝓡) < 0.299).trans (PressureLaw.hand_bounds (by simp)).1

private lemma start_pos [Calendar] [Routes] : 0 < t2.start nodeV :=
  (by norm_num : (0 : 𝓡) < 0.28).trans <|
    Calendar.two.margin Atlas.nodeV_le (Atlas.start_screen Atlas.nodeV_le).2

lemma window [HarmonicTransfer.FarApart] : exp (-p.B 811) < ‖kappa‖⁻¹ := by trop [GridOK.norm_kappa]

variable [HarmonicTransfer.FarApart] [LaunchLabels.Address]
  [Material.Farm] [FinalInsertion.Marker] [FinalInsertion.Stage] [Helm]
variable [VorticityClearance.Rough] [Fitted] [Aligned]

section
wvariable FinalInsertion.Location Calendar Routes FinalInsertion.Zoned

/-- Docking: sector covers the watch lanes; rate and cutoff. -/
lemma room :
    Within deck Room.world where
  start := by rw [Fitted.start, FinalInsertion.Location.start]; rfl
  times := by
    rw [Watch.span, Fitted.start, Fitted.stop, FinalInsertion.Location.U]
    exact Atlas.watch_screen
  lanes := Aligned.lanes.symm ▸ FinalInsertion.Leader.Forecast.lanes_in
  dx j := (Registry.dx j).trans (by split <;> trop [])
  da := Registry.da
  margin := by
    rw [FinalInsertion.Location.W, Aligned.lanes, Fitted.W]
    obtain ⟨φ, reg, jet, onL, offL⟩ := FinalInsertion.Zoned.pad
    refine ⟨φ, reg.mono (subset_univ _), fun x _ => (jet x).mono_set ?_, onL, ?_⟩
    · intro y hy
      have h := dir (h := vert) (by separate) hy
      exact ⟨h.1, h.2.trans (by trop [])⟩
    · exact fun _ hx => offL _ fun hl => hx.2 ⟨yard_mono (by norm_num : (7.6 : ℝ) ≤ 8) hx.1, hl⟩

end

section
variable [FinalInsertion.Zoned] [VorticityPreparation.LaunchDepth.Cabinet]
  [FinalInsertion.Issued] [FinalInsertion.LongitudeLaw] [WindingPlacement.ArcOK] [YardLaws]

/-- Curved carrier data, workspace margins (including off lanes). -/
lemma yardPiece : ship.Yard deck where
  reed := Aligned.reed.symm ▸ FinalInsertion.Issued.ready
  phase := by rw [Aligned.phase, Aligned.reed]
  ne := by rw [Fitted.W]; exact YardLaws.nonempty (by norm_num)
  space := by rw [Fitted.W]; exact YardLaws.region _
  rim := by
    rw [Fitted.W]
    intro x hx y hy
    exact YardLaws.stable hx (by simpa using (dir le_rfl hy).1)
  core := by rw [Fitted.core]; exact yardWide _
  active := by
    rw [Aligned.active]
    intro x hx y hy
    refine ⟨yardWide _ _ hx.1 y hy, ?_⟩
    have h : ‖(x + y) 2 - x 2‖ < ‖kappa‖⁻¹ := by
      simpa using (wide hy).2.trans_lt window
    exact WindingPlacement.ArcOK.active_local h hx.2
  lanes := by
    rw [Aligned.lanes]
    intro x hx y hy
    apply FinalInsertion.Zoned.lanes.nearby hx
    · simpa using (wide hy).1
    · simpa using (wide hy).2.trans (show _ ≤ exp (-p.B 810.4) by trop [])
  active_core := by rw [Aligned.active, Fitted.core]; exact inter_subset_left
  lanes_core := by rw [Aligned.lanes, Fitted.core]; exact inter_subset_left
  inset := by
    rw [Fitted.W, Fitted.core]
    exact YardLaws.margin (by norm_num) (by norm_num)
  radius := by
    rw [Fitted.W]
    exact fun _ hx => (YardLaws.size (by norm_num) hx).trans (by trop [])
  sector := by
    rw [Aligned.reed, Aligned.lanes, FinalInsertion.Issued.reed]
    intro x hx y hy
    change FinalInsertion.longitude y = FinalInsertion.longitude (x 2)
    have hl := (FinalInsertion.Zoned.lanes_inner hx).2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hl
    have hiy : (fun _ => y) ∈ WindingPlacement.lane (some i) :=
      WindingPlacement.ArcOK.lane_local _ (hy.trans_lt (by
      trop [GridOK.norm_kappa])) hi
    exact (FinalInsertion.LongitudeLaw.axis (WindingPlacement.ArcOK.halo_left _ hiy)).trans
      (FinalInsertion.LongitudeLaw.axis (WindingPlacement.ArcOK.halo_left _ hi)).symm
end

section
variable [FinalInsertion.MarkerLaw]

omit [BufferedCylinder.Hall] [Encore] [GridOK]
  [HarmonicTransfer.FarApart] [VorticityClearance.Rough] [Fitted] in
private lemma focus_sub (x y : 𝓡) :
    ‖ship.focus y - ship.focus x‖ ≤ ‖y - x‖ * exp (p.B 810.2) := by
  rw [Aligned.focus]
  have hk := FinalInsertion.MarkerLaw.focus_regular
  exact (hk.ni.mono (subset_univ _)).norm_sub_le
    (fun x _ => by
      rw [dirDerivWithin_one, derivWithin_univ]
      exact (differentiableOn_univ.mp hk.diff x).hasDerivAt)
        (fun x _ => FinalInsertion.MarkerLaw.deriv x)

wvariable Calendar Routes FinalInsertion.Zoned

/-- Growth bounds tied to the focus, with spare spatial locality. -/
lemma grows : ship.Grows deck where
  start := by rw [Fitted.start, Fitted.early]; exact start_lt
  early := by rw [Fitted.early, Fitted.stop]; exact (PressureLaw.hand_lt_finish (by simp)).le
  short := by
    rw [Fitted.stop, Fitted.start, PressureLaw.finish, ← Slot.norm_last]
    exact AsymptoticField.norm_mono
      (sub_nonneg.mpr (start_lt.trans (PressureLaw.hand_lt_finish (by simp))).le)
      (sub_le_self _ start_pos.le)
  level := by
    rw [Aligned.lanes, Aligned.focus]
    exact fun _ hx _ hy => FinalInsertion.Zoned.level hx _ (hy.trans (by trop []))
  locality x y h t := congrArg Real.log (ShearAmplifier.norm_rise_eq (by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact (focus_sub _ _).trans (by trop [h])))
  low x t h := by
    rw [Ship.rise, Aligned.focus, ShearAmplifier.rise_pre, norm_one, Real.log_one]
    exact h.trans (Fitted.early.symm ▸ FinalInsertion.MarkerLaw.low _)
  delta _ _ := Aligned.delta _

end
end Registry

theorem register : WStep
    (HarmonicTransfer.FarApart YardLaws GridOK Calendar Routes WindingPlacement.ArcOK
      FinalInsertion.Location FinalInsertion.Zoned FinalInsertion.Issued
        FinalInsertion.LongitudeLaw FinalInsertion.MarkerLaw
      Fitted Aligned)
    (: Documented) := by
  filter_upwards
  intros
  exact ⟨Registry.yardPiece, Registry.grows, Registry.room⟩

namespace Boarding

open NonlinearStack MovingDomain DifferentialLayer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion (Room Stage)
open scoped Matrix Matrix.Norms.Elementwise

section Supply

/-!
## Opening the depot

Root frame in absolute coordinates; comparison of spin.
Aperture occupancy seen from the watch lanes.
-/

variable [Scale]

abbrev clear [VorticityClearance.Rough] := VorticityClearance.Rough.y
/-- The cleared absolute frame pair. -/
abbrev rough [VorticityClearance.Rough] := Geo.reel clear
/-- Eulerian strain of cleared motion. -/
abbrev roughD [VorticityClearance.Rough] := MovingDomain.jacY clear (MovingDomain.dot clear)
/-- Sector workspace (without phases). -/
abbrev berth [FinalInsertion.Room] := Room.world.U ×ˢ Room.world.W

theorem spin_eq {Y : SupplementaryPaths.Motion} {z} (h : RegularAt Y z) :
    spin Y z = DifferentialLayer.beta (Geo.reel Y z) := by
  have e : dirDerivWithin univ (1, 0) (MovingDomain.frame Y) z =
    MovingDomain.frame (MovingDomain.dot Y) z := MovingDomain.dot_frame h
  rw [spin, e]; rfl

private theorem beta_skew (F : DifferentialLayer.Defo 𝓡) :
    DifferentialLayer.beta F = F.1ᵀ * F.2 - (F.1ᵀ * F.2)ᵀ := by
  rw [DifferentialLayer.beta, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem horiz (F : DifferentialLayer.Defo 𝓡) :
    DifferentialLayer.beta F 0 1 = -axial (F.1ᵀ * F.2) 2 := by
  rw [beta_skew, Matrix.sub_apply, Matrix.transpose_apply, axial_apply, neg_sub]
  rfl

variable [p : Params]

/-- Station workspace (without phases). -/
abbrev chart [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
    [Material.Farm] := FinalInsertion.span ×ˢ FinalInsertion.arena

section
wvariable VorticityClearance.Across

lemma movement : MovingDomain.Move chart clear := VorticityClearance.Across.run.euler.move

lemma open_chart : IsOpen chart := movement.op.isOpen

lemma clear_reg {z} (hz : z ∈ chart) :
    RegularAt clear z := movement.reg.regAt (open_chart.mem_nhds hz)

end

section
wvariable FinalInsertion.Location

lemma room_span : Room.world.U = FinalInsertion.span := FinalInsertion.Location.U

lemma sub : berth ⊆ chart := prod_mono room_span.subset FinalInsertion.room_arena

theorem sub_floor : Room.world.S ⊆ FinalInsertion.floor.S :=
  prod_mono room_span.subset (prod_mono FinalInsertion.room_arena Subset.rfl)

theorem watch [Helm] [Documented] : deck.span ⊆ FinalInsertion.span :=
  Documented.room.times.trans room_span.subset
end

section
wvariable Atlas.Premium

private theorem flux {z} (hz : z ∈ chart) :
    axial ((rough z).1ᵀ * (rough z).2) = Atlas.brand 0 z.2 :=
  Atlas.Premium.rough.spin z hz

/-- Through the whole station, horizontal component of cleared skew form vanishes. -/
lemma tangent {z} (hz : z ∈ chart) : DifferentialLayer.beta (rough z) 0 1 = 0 := by
  rw [horiz, flux hz, Atlas.Premium.rough.level z hz, neg_zero]

wvariable FinalInsertion.Location
variable {z : Tx}

private lemma quiet (hz : z ∈ berth) :
    axial ((rough z).1ᵀ * (rough z).2) = 0 :=
  (Atlas.Premium.rough.flag.lane z.2 (FinalInsertion.Location.W.subset hz.2)).quiet z.1
    (room_span.subset hz.1)

lemma symmetric (hz : z ∈ berth) : (roughD z).IsSymm := by
  apply (axial_eq_zero _).mp
  calc
    _ = MovingDomain.frame clear z *ᵥ Atlas.brand 0 z.2 := Atlas.Premium.rough.cauchy z (sub hz)
    _ = 0 := by rw [← flux (sub hz), quiet hz, Matrix.mulVec_zero]

/-- Spin invariant under conversion on sector (symmetric velocity correction). -/
lemma beta_released (hz : z ∈ berth) (F : DifferentialLayer.Defo 𝓡) :
    DifferentialLayer.beta (FinalInsertion.released z F) = DifferentialLayer.beta F := by
  change F.1ᵀ * (F.2 + roughD z * F.1) - (F.2 + roughD z * F.1)ᵀ * F.1 = _
  rw [Matrix.transpose_add, Matrix.transpose_mul, (symmetric hz).eq,
    add_mul, mul_add, mul_assoc, add_sub_add_right_eq_sub]
  rfl

wvariable VorticityClearance.Across
lemma spin_zero (hz : z ∈ berth) : spin clear z = 0 := by
  rw [spin_eq (clear_reg (sub hz)), beta_skew]
  exact sub_eq_zero.mpr ((axial_eq_zero _).mp (quiet hz)).symm

end

section
wvariable Aligned FinalInsertion.QMandate FinalInsertion.PortMandate FinalInsertion.Zoned

/-- Apertures for either score are confined to lanes. -/
theorem active {d i x} (hx : x.1 ∈ Room.world.W)
    (h : (FinalInsertion.score d).Active i x) : x.1 ∈ deck.lanes := by
  rw [Aligned.lanes]
  exact FinalInsertion.Zoned.inset (FinalInsertion.Leader.Forecast.active_angle hx h)

wvariable Fitted Documented FinalInsertion.Agreement
  FinalInsertion.Opened FinalInsertion.Tuned FinalInsertion.Location
  Atlas.Publish Atlas.Premium VorticityClearance.Across

/-- Audit of leading score and flight, including launch match. -/
theorem depot : Depot ship deck (FinalInsertion.score true) FinalInsertion.Chosen.flight := by
  refine ⟨Documented.room, FinalInsertion.Tuned.ok _, rfl, rfl, rfl, ?_,
    (fun _ _ hx _ => Boarding.active hx), ?_, FinalInsertion.Agreement.path,
      FinalInsertion.Agreement.ticket, ?_, ?_⟩
  · rw [Aligned.reed]
    intro k x hx t ht
    ext j
    exact (FinalInsertion.Tuned.heading true).fits.grad_apply 1 k j
      (show (t, x) ∈ Room.world.S from ⟨ht, Documented.room.lanes hx, trivial⟩)
  · intro x hx a
    exact .inr ⟨rfl, fun _ hk => Pi.single_eq_of_ne hk _⟩
  · rw [Fitted.CY]
    intro x hx t ht
    exact congrArg Prod.fst (FinalInsertion.Leader.Forecast.root_movie
      (Documented.room.lanes hx) x.2 (watch ht))
  · rw [Fitted.CY]
    rintro ⟨x, θ⟩ hx t ht
    change _ = spin clear (t, x)
    rw [spin_zero ⟨Documented.room.times ht, Documented.room.lanes hx⟩,
      World.path_beta,
      FinalInsertion.Leader.Forecast.root_movie (Documented.room.lanes hx) θ (watch ht)]
    simp [DifferentialLayer.beta]

end

end Supply

section Aperture

/-!
## A common aperture

Take a common large temporal rate through flight and clearance.
Spatial widths of deck (slightly padded).
-/

variable [Scale] [p : Params]

/-- Log vertical rate for comparison aperture. -/
abbrev altitude := p.B 811.3
variable {q : Tx} {z : Pt}

variable [FinalInsertion.Room]

/-- Fixed cap log temporal rate. -/
def rate := max Room.world.bt (-Real.log (Ports.horizon / Atlas.big 356))
abbrev window := dirs rate altitude
abbrev hood := Deck.cap rate altitude

lemma slotTime : exp (-rate) ≤ exp (-Room.world.bt) :=
  Real.exp_le_exp.mpr (neg_le_neg (le_max_left ..))

lemma slotBreadth (t) : exp (-rate) ≤ Atlas.breadth t := by
  have h := Real.exp_le_exp.mpr (neg_le_neg (show _ ≤ rate from le_max_right ..))
  rw [neg_neg, Real.exp_log (div_pos Ports.horizon_pos (Real.exp_pos _))] at h
  exact h.trans (div_le_div_of_nonneg_right (Ports.horizon_le_reach _) (Real.exp_pos _).le)

section
variable [HarmonicTransfer.FarApart]

wvariable GridOK

lemma paper (t) : window ⊆ Atlas.grid t Atlas.paperX Atlas.paperZ := by
  intro q h
  refine ⟨h.1.trans (slotBreadth t), ?_, ?_⟩
  · exact ((norm_hor_le _).trans (Registry.vector (by separate) h)).trans (by trop [])
  · exact (Registry.height h).trans (by trop [GridOK.v.lo, GridOK.v.hi])

end

lemma slotStamp : cpowN (-rate) • ((1, 0) : Tx) ∈ window := by
  constructor
  · simp
  · intro j
    simpa using (Real.exp_pos _).le

lemma slotSide [HarmonicTransfer.FarApart] (j : Fin 3) {a : ℝ} (ha : altitude ≤ a) :
    cpowN (-a) • ((0, asymptoticUnitVec j) : Tx) ∈ window := by
  simpa using (dirs_space (b := rate) (x := cpowN (-a) • asymptoticUnitVec j)
    (by simp [norm_smul, norm_asymptoticUnitVec]) ha
      ((show Relay.horiz ≤ altitude by separate).trans ha))

lemma glass_side [HarmonicTransfer.FarApart] (hz : z ∈ hood) :
    z.2.1 ∈ FinalInsertion.Master.window := by
  constructor
  · exact ((norm_hor_le _).trans (Registry.vector (by separate) hz.1)).trans (by trop [])
  · exact (Registry.height hz.1).trans (by trop [])

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [Material.Farm]

section
wvariable FinalInsertion.Location GridOK HarmonicTransfer.FarApart

lemma roof : hood ⊆ FinalInsertion.floor.dirs := by
  intro x h
  refine ⟨h.1.1.trans slotTime, ?_⟩
  change max ‖Room.world.dx * x.2.1‖ ‖Room.world.da * x.2.2‖ ≤ 1
  refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
  · rw [Pi.mul_apply]
    trop [Registry.dx j, h.1.2 j]
  · rw [Pi.mul_apply]
    trop [Registry.da i, h.2 i]

end

omit [FinalInsertion.Room] in
lemma skirting [Helm] [VorticityClearance.Rough] [Fitted] : deck.W ⊆ FinalInsertion.arena := by
  rw [Fitted.W]
  exact FinalInsertion.Leader.Forecast.workspace_large

wvariable FinalInsertion.Location FinalInsertion.Opened

lemma time_add {t s} (ht : t ∈ FinalInsertion.span) (hs : ‖s‖ < exp (-rate)) :
    t + s ∈ FinalInsertion.span := by
  rw [← room_span] at ht ⊢
  exact FinalInsertion.Opened.ok.u_add ht (hs.trans_le slotTime)

lemma thick [HarmonicTransfer.FarApart] [YardLaws] : JetThick chart window := by
  intro x hx v hv c hc
  constructor
  · refine time_add hx.1 ?_
    rw [Prod.smul_fst, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (Real.exp_pos _) hc)
  · apply YardLaws.stable hx.2
    simpa using (Registry.vector (by separate) (dirs_smul hv hc.le)).trans
      (show _ ≤ exp (-p.B 281) by trop [])

wvariable Documented

lemma clockface : deck.sea rate ⊆ FinalInsertion.span := by
  rintro t ⟨s, hs, d⟩
  simpa using time_add (watch hs) d

wvariable Fitted

lemma area : deck.area rate ⊆ chart := prod_mono clockface skirting
lemma labels : deck.labels rate ⊆ FinalInsertion.floor.S :=
  prod_mono clockface (prod_mono skirting Subset.rfl)

end Aperture

section Cabin

/-!
## Comparing passengers

On the aperture window, interpolate velocity as well as position.
Thus the corresponding deformation pairs too are close in
the absolute frame.

-/

variable [Scale] [p : Params]

variable {q : Tx} [FinalInsertion.Room]

section
variable [HarmonicTransfer.FarApart]

private lemma cost {f : SupplementaryPaths.Motion} {C : ℝ} (h : JetBound window f q C) :
    ‖MovingDomain.frame f q‖ ≤ C / exp (-altitude) := by
  apply (Matrix.norm_le_iff (div_nonneg h.nonneg (Real.exp_pos _).le)).mpr
  intro i j
  rw [MovingDomain.frame_apply h.reg]
  apply (norm_le_pi_norm ..).trans
  simpa only [norm_cpowN] using
    (h.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' (slotSide j le_rfl)).norm

private lemma wide : dirs rate vert ⊆ window := dirs_mono le_rfl (by separate)

wvariable Atlas.Premium GridOK

theorem clear_jet (hq : q ∈ chart) : JetBound window clear q 1 :=
  (Atlas.Premium.rough.glass.paper q hq).position.mono_set (paper q.1)

theorem velocity (hq : q ∈ chart) :
    JetBound window (MovingDomain.dot clear) q (Atlas.big 356) :=
  (Atlas.Premium.rough.glass.paper q hq).velocity.mono_set (paper q.1)

theorem scale_rough (hq : q ∈ chart) : ‖rough q‖ ≤ exp (p.B 811.5) :=
  max_le ((cost (clear_jet hq)).trans (by trop []))
    ((cost (velocity hq)).trans (by trop []))

wvariable VorticityClearance.Across

open scoped MatRules in
theorem scale_strain (hq : q ∈ chart) :
    ‖roughD q‖ ≤ exp (p.B 811.6) := by
  have d : (rough q).1.det = 1 := movement.vol q hq
  change ‖(rough q).2 * (rough q).1⁻¹‖ ≤ _
  rw [inv_of_det_one d]
  trop [scale_rough hq]

wvariable FinalInsertion.Location FinalInsertion.Opened Documented Fitted

theorem speed_clear : deck.Speed rate clear :=
  ⟨movement.reg.mono area, 1, fun _ h => (clear_jet (area h)).mono_set wide⟩

end

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Passenger (Y)

private lemma insert (z : Tx) :
    PositiveOrderJetBound window (fun q => (q.1, q.2, 0)) z hood :=
  PositiveOrderJetBound.of_clm (.prod (.fst ..) (.prod (.snd ..) 0))
    Deck.zero_mem_cap
    (fun _ hx => ⟨hx, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩)

wvariable FinalInsertion.Embarked

lemma rider_reg : RegularOn Y chart :=
  FinalInsertion.Embarked.nice.reg.comp (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const 0)))
    (fun _ h => ⟨h.1, h.2, trivial⟩)

wvariable FinalInsertion.Location GridOK HarmonicTransfer.FarApart

lemma rider : ∃ C, ∀ q ∈ chart, JetBound window Y q C := by
  obtain ⟨C, j⟩ := FinalInsertion.Embarked.nice.jet
  exact ⟨C, fun q h => (j (q.1, q.2, 0) ⟨h.1, h.2, trivial⟩).comp
    (f := fun q : Tx => (q.1, q.2, 0)) ((insert q).mono roof)⟩

wvariable FinalInsertion.Opened

lemma speed_root [Helm] [Fitted] [Documented] : deck.Speed rate Y :=
  ⟨rider_reg.mono area, rider.imp fun _ j _ h => (j _ (area h)).mono_set wide⟩

wvariable VorticityClearance.Across Atlas.Premium YardLaws

/-- Difference of deformation pairs through the entire station. -/
theorem nearby (hq : q ∈ chart) :
    ‖Geo.reel Y q - rough q‖ ≤ exp (-p.B 820) := by
  have h {f g : SupplementaryPaths.Motion} {C D : ℝ}
      (f' : RegularOn f chart) (g' : RegularOn g chart)
      (fc : ∀ y ∈ chart, JetBound window f y C) (gc : ∀ y ∈ chart, JetBound window g y D)
      (near : ∀ y ∈ chart, ‖f y - g y‖ ≤ exp (-p.B 823)) :
      ‖MovingDomain.frame f q - MovingDomain.frame g q‖ ≤ exp (-p.B 820) := by
    rw [← MovingDomain.frame_sub (fc q hq).reg (gc q hq).reg]
    have j := (f'.sub g').interp open_chart Subset.rfl thick.step
      (fun y hy => (fc y hy).sub (gc y hy)) near q hq
    exact (cost j).trans (by trop [])
  obtain ⟨_, c⟩ := rider
  have k := FinalInsertion.Embarked.near
  exact max_le
    (h rider_reg movement.reg c (fun _ => clear_jet)
      (fun y hy => (k y hy).1.trans (by trop [])))
    (h (rider_reg.cds_univ open_chart [(1, 0)]) (movement.reg.cds_univ open_chart [(1, 0)])
      (fun y hy => (c y hy).dirDerivWithin_of_smul_mem (cpowN_pos _).ne' slotStamp)
      (fun _ => velocity) (fun y hy => (k y hy).2))

end Cabin

section Display

/-!
## Display at the station

Frame symbols through the watch and collar.
With quiet established, all that is required here is differentiation,
including interpolation after probe translations.
-/

variable [Scale] [p : Params]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Nominal (picture)

variable [FinalInsertion.Room] [Helm]

lemma runwork [Documented] [FinalInsertion.Master.Law] : ship.reed.Works :=
  FinalInsertion.Master.Law.works _ Documented.yard.reed

lemma planereg [Documented] [FinalInsertion.Master.Law] : Regular deck.phase :=
  Documented.yard.phase.symm ▸ runwork.reg

lemma workopen [Documented] : IsOpen deck.W := Documented.yard.space.isOpen
lemma worklabels [Documented] : IsOpen (deck.labels rate) := deck.isOpen_labels workopen _
lemma lanesclosed [Documented] : IsClosed deck.lanes := Documented.yard.lanes.isClosed

/-- Jacobian read at phases. -/
def display (u : Pt → AsymptoticVector3) (z : Pt) : AsymptoticMatrix3 :=
  Matrix.of fun i j => deck.tack j u z i

abbrev pedal (u : Pt → AsymptoticVector3) := dirDerivWithin univ (1, 0) u

section
variable [HarmonicTransfer.FarApart] [Documented] [FinalInsertion.Master.Law]
variable {z : Pt}

/-- Price for section lift. -/
lemma phase_direction {x} (hx : x ∈ deck.W) (j) :
    JetBound FinalInsertion.Master.window
      (dirDerivWithin univ (asymptoticUnitVec j) deck.phase) x (exp (p.B 837)) := by
  have step : cpowN (-altitude) • asymptoticUnitVec j ∈ FinalInsertion.Master.window :=
    glass_side (z := (0, cpowN (-altitude) • asymptoticUnitVec j, 0))
      ⟨by simpa using slotSide j le_rfl, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩
  rw [Documented.yard.phase]
  exact ((runwork.jet (Documented.yard.radius x hx)).dirDerivWithin_of_smul_mem
    (cpowN_pos _).ne' step).mono (by rw [norm_cpowN]; trop [])

/-- Phase correction coefficient in spatial differentiation of a section. -/
lemma pitch_symbol (j) :
    deck.Symbol rate altitude
      (fun z => dirDerivWithin univ (asymptoticUnitVec j) deck.phase z.2.1) where
  reg := by
    have grad : Regular (dirDerivWithin univ (asymptoticUnitVec j) deck.phase) :=
      planereg.cds_univ isOpen_univ [asymptoticUnitVec j]
    exact grad.after RegularOn.id.snd.fst
  periodic _ _ _ := by simp
  quiet _ _ _ _ _ _ := rfl
  jet := by
    refine ⟨_, fun z hz => (phase_direction hz.2.1 j).comp (f := fun z : Pt => z.2.1) ?_⟩
    let l : Pt →L[𝓡] AsymptoticVector3 := .comp (.fst ..) (.snd ..)
    change PositiveOrderJetBound hood l z FinalInsertion.Master.window
    refine PositiveOrderJetBound.of_clm l ?_ ?_
    · exact glass_side (z := 0) Deck.zero_mem_cap
    · intro w hw
      exact glass_side hw

lemma pitch_slot (hz : z ∈ deck.labels rate) (j) :
    cpowN (-p.B 838) • deck.line j z.2.1 ∈ hood := by
  constructor
  · simpa [Deck.line] using (slotSide (a := p.B 838) j (by separate))
  · intro i
    change ‖cpowN _ * dirDerivWithin univ (asymptoticUnitVec j) deck.phase z.2.1 i‖ ≤ _
    have h := (norm_le_pi_norm _ i).trans (phase_direction hz.2.1 j).norm
    rw [norm_mul, norm_cpowN]
    unfold Deck.angleRate
    split <;> trop [h]

lemma display_symbol {u : Pt → AsymptoticVector3} (hu : deck.Symbol rate altitude u) :
    deck.Symbol rate altitude (display u) :=
  Deck.Symbol.pi fun i => Deck.Symbol.pi fun j =>
    (hu.tack workopen lanesclosed j (pitch_symbol j)).apply i

/-- Probe estimate after label differentiation; width loss for lifting.
No width in time is charged in this step. -/
lemma display_osc {u : Pt → AsymptoticVector3} {P : ℝ} (hP : 0 ≤ P)
    (hu : deck.Symbol rate altitude u)
    (h : ∀ z ∈ deck.labels rate, ∀ ξ, ‖Deck.cycle u z ξ - u z‖ ≤ P)
    (hz : z ∈ deck.labels rate) (ξ) :
    ‖Deck.cycle (display u) z ξ - display u z‖ ≤ P / exp (-p.B 838) := by
  have r : deck.Symbol rate altitude (fun z => u (Deck.roll z ξ)) := by
    simp_rw [Deck.roll_eq]
    exact hu.slide _
  have j := (r.sub hu).sharpen Documented.yard (by separate) (fun x hx => h x hx ξ) z hz
  apply (Matrix.norm_le_iff (div_nonneg hP (Real.exp_pos _).le)).mpr
  intro i k
  let d := deck.line k z.2.1
  change ‖dirDerivWithin univ d u (Deck.roll z ξ) i - dirDerivWithin univ d u z i‖ ≤ _
  have m := worklabels.mem_nhds hz
  rw [← Deck.dirDerivWithin_roll, ← Pi.sub_apply,
    ← (r.reg.regAt m).cdr.dirDerivWithin_sub (hu.reg.regAt m).cdr]
  apply (norm_le_pi_norm ..).trans
  simpa only [norm_cpowN] using
    (j.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' (pitch_slot hz k)).norm
end

section
variable [Documented] [FinalInsertion.Master.Law]
variable {θ : Ang} {t : 𝓡} {x : AsymptoticVector3}

/-- At any offset. -/
lemma Jacobian {u : Pt → AsymptoticVector3}
    (hu : deck.Symbol rate altitude u)
    (hz : (t, x) ∈ deck.area rate) :
    MovingDomain.frame (deck.sect θ u) (t, x) = deck.sect θ (display u) (t, x) := by
  have r := hu.reg.regAt (x := (t, x, deck.phase x + θ))
    (worklabels.mem_nhds ⟨hz.1, hz.2, trivial⟩)
  ext i j
  rw [MovingDomain.frame_apply (Deck.sect_regular planereg θ r), Deck.sect_tack planereg θ r]
  rfl

lemma full_frame {u : Pt → AsymptoticVector3}
    (hu : deck.Symbol rate altitude u)
    (hz : (t, x) ∈ deck.area rate) :
    Geo.reel (deck.sect θ u) (t, x) =
    (deck.sect θ (display u) (t, x),
      deck.sect θ (display (pedal u)) (t, x)) := by
  have h : EqOn (MovingDomain.dot (deck.sect θ u)) (deck.sect θ (pedal u)) (deck.area rate) :=
    fun _ h => Deck.sect_time planereg θ (hu.reg.regAt (worklabels.mem_nhds ⟨h.1, h.2, trivial⟩))
  apply Prod.ext (Jacobian hu hz)
  exact (MovingDomain.frame_congr
    (h.eventuallyEq_of_mem ((deck.isOpen_area workopen _).mem_nhds hz))).trans
    (Jacobian (hu.cd workopen lanesclosed _) hz)

end

section
variable [Documented]

lemma display_tame {u : Pt → AsymptoticVector3}
    (hu : deck.Symbol rate altitude u)
    (h : FinalInsertion.Tuneful u (deck.labels rate)) {z} (hz : z ∈ deck.labels rate) (i j) :
    StdBandR (fun ξ => Deck.cycle (display u) z ξ i j) := by
  have hs (ξ) := hu.reg.regAt (worklabels.mem_nhds (show Deck.roll z ξ ∈ deck.labels rate from
    ⟨hz.1, hz.2.1, trivial⟩))
  change StdBandR (fun ξ => dirDerivWithin univ (deck.line j z.2.1) u (Deck.roll z ξ) i)
  simp_rw [← fun ξ => (hs ξ).cdr.dirDerivWithin_apply i]
  exact Deck.band_cycle_dirDerivWithin worklabels (fun _ => deck.add_angle_mem_labels)
    (hu.reg.apply i) (fun z hz => h z hz i) hz (deck.line j z.2.1)

end

section Alignment

variable [FinalInsertion.Stage] [FinalInsertion.Nominal]
wvariable Aligned

omit [FinalInsertion.Room] in
lemma section_pic (θ) :
    deck.sect θ picture.Y = picture.station θ := by
  funext z
  rw [Deck.sect, Aligned.phase]
  rfl

omit [FinalInsertion.Room] in
lemma turn_pic (θ t x) :
    deck.sect θ picture.frame (t, x) =
    Geo.reel (picture.station θ) (t, x) := by
  simp [Deck.sect, Aligned.phase, FinalInsertion.Picture.frame, FinalInsertion.back]

end Alignment

/-- Hypothesis needed for the display symbols, quiet over the lanes'
complement on deck. -/
def Porthole [FinalInsertion.Nominal] : Prop := deck.Blank rate picture.Y

wvariable FinalInsertion.Embarked FinalInsertion.Location
  FinalInsertion.Opened Fitted Documented GridOK HarmonicTransfer.FarApart
variable (hp : Porthole)
include hp

lemma light : deck.Symbol rate altitude picture.Y where
  reg := FinalInsertion.Embarked.shows.nice.reg.mono labels
  jet := FinalInsertion.Embarked.shows.nice.jet.imp fun _ j z hz => (j z (labels hz)).mono_set roof
  periodic i z hz := FinalInsertion.Embarked.shows.nice.loops i z (labels hz)
  quiet := hp

lemma speed : deck.Symbol rate altitude (pedal picture.Y) :=
  (light hp).cd workopen lanesclosed _

wvariable Aligned FinalInsertion.Master.Law

/-- Nominal pair read at independent phases on deck through a collar. -/
lemma display_picture :
    EqOn picture.frame (fun z => (display picture.Y z,
      display (pedal picture.Y) z))
      (deck.labels rate) := by
  rintro ⟨t, x, θ⟩ hz
  obtain ⟨θ, rfl⟩ : ∃ η, θ = deck.phase x + η := ⟨_, (add_sub_cancel _ _).symm⟩
  change deck.sect θ picture.frame (t, x) = _
  rw [turn_pic, ← section_pic]
  exact full_frame (light hp) ⟨hz.1, hz.2.1⟩

lemma frame_symbol : deck.Symbol rate altitude picture.frame :=
  ((display_symbol (light hp)).prod
    (display_symbol (speed hp))).congr workopen (display_picture hp)

/-- Nominal deformation in standard band. -/
lemma sane {z} (hz : z ∈ deck.labels rate) (i j) :
    StdBandR (fun ξ => (Deck.cycle picture.frame z ξ).1 i j) := by
  have h := display_tame (light hp)
    (fun y hy => FinalInsertion.Embarked.shows.tame y (labels hy)) hz i j
  have e (ξ) : (Deck.cycle picture.frame z ξ).1 =
    Deck.cycle (display picture.Y) z ξ :=
    congrArg Prod.fst (display_picture hp (x := Deck.roll z ξ) ⟨hz.1, hz.2.1, trivial⟩)
  simpa only [e] using h

/-- Pair probe oscillation after paying for differentiation. -/
lemma noise {z} (hz : z ∈ deck.labels rate) (ξ) :
    ‖Deck.cycle picture.frame z ξ -
      picture.frame z‖ ≤ exp (p.B 845 - p.B 900 / 2) := by
  change ‖picture.frame (Deck.roll z ξ) - _‖ ≤ _
  rw [display_picture hp hz, display_picture hp (x := Deck.roll z ξ) ⟨hz.1, hz.2.1, trivial⟩]
  exact (max_le
    (display_osc (Real.exp_pos _).le (light hp)
      (fun z hz => FinalInsertion.Embarked.decay z (labels hz)) hz ξ)
    (display_osc (Real.exp_pos _).le (speed hp)
      (fun z hz => FinalInsertion.Embarked.rate z (labels hz)) hz ξ)).trans (by trop [])

end Display

end Boarding

end PressureFeedback.Relay.Helm

end

end OAI.MathematicalPhysics.NavierStokes
