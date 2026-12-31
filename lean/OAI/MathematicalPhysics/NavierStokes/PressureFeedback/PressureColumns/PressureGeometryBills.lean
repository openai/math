module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.PressureSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split

/-!
# Pressure geometry bills for smooth and cleared trajectories
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

section
variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart YardLaws
variable {x y v : AsymptoticVector3} {t : 𝓡} {T year : Set 𝓡} {P : ℝ}

/-!
## Cleared pressure geometry

Take the late motion: rough trajectory relabeled by the static
horizontal chart. It has the same support structure and temporal
charges from the rough (hat) chart. We also verify the early
gain estimate: skew velocity gradient is supported in the B lanes,
where the relative frames cost (up to slack) only a square of
the ratio of depths.
-/

section

open ReferenceMotion Plots

wvariable GridOK WindingPlacement.ArcOK
variable {s : 𝓡} {q : Event} {r : ℝ}

/-! ### Active lanes and spatial domains -/

abbrev lit := ward ∩ activeA

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK] in
lemma lit_rep : OpenRep lit := region.inter (WindingPlacement.ArcOK.lanes_open false)

section

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws]

lemma activeA_tol (hx : x ∈ activeA) (h : ‖y 2 - x 2‖ < (cost 800)⁻¹) : y ∈ activeA :=
  WindingPlacement.ArcOK.lanes_local _ (by rw [GridOK.norm_kappa]; exact h) hx

lemma activeA_add (hx : x ∈ activeA) (h : ‖v 2‖ < (cost 800)⁻¹) : x + v ∈ activeA :=
  activeA_tol hx (by rw [Pi.add_apply, add_sub_cancel_left]; exact h)

lemma activeA_move (hx : x ∈ activeA) (h : y 2 = x 2) : y ∈ activeA :=
  activeA_tol hx (by rw [h, sub_self, norm_zero]; exact inv_pos.mpr (Real.exp_pos _))

lemma activeA_closed : IsClosed activeA :=
  (clopen_of_stable (inv_pos.mpr (Real.exp_pos _)) fun x y hx hy =>
    activeA_tol hx ((norm_le_pi_norm (y - x) 2).trans_lt hy)).1

end

namespace Shade

wvariable Atlas.Premium

/-- The rough motion in hats; shade is that motion in late labels. -/
abbrev rough := VorticityClearance.Rough.y

/-- Ambient domain for both rough and shade geometry. -/
abbrev pad := season ×ˢ field

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [LaunchLabels.Address]
  [WindingPlacement.ArcOK] [WindingPlacement.Interlude] [Plate] [Atlas.Charts]
  [VorticityClearance.Cleared] [VorticityClearance.Rough] [Atlas.Premium] in
lemma season_pad : season ×ˢ ward ⊆ pad := prod_mono .rfl ward_field

section

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [WindingPlacement.ArcOK]

lemma packet : Atlas.Packet pad nodeV rough push (Atlas.brand 0) := Atlas.Premium.rough

lemma canvas : Atlas.Canvas push := packet.moor.toCanvas

/-! ### Chart -/

lemma push_near : Atlas.Near push := canvas.toNear
lemma pull_near : Atlas.Near pull := canvas.nearUndo

lemma push_field : BijOn push field field := canvas.onto

lemma inverse : InvOn pull push field field := push_field.invOn_invFunOn
lemma pull_field : BijOn pull field field := push_field.symm inverse.symm

end

variable {R : Map}

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
  [Cadence.Act] [GridOK] [LaunchLabels.Address] [WindingPlacement.ArcOK] [WindingPlacement.Interlude]
  [Plate] [Atlas.Charts] [VorticityClearance.Cleared] [VorticityClearance.Rough] [Atlas.Premium] in
lemma near_yard (hn : Atlas.Near R) (hr : r ≤ 8) : MapsTo R (yard r) (yard r) :=
  fun _ hx => YardLaws.stable hx ((hn.jet _ (yard_mono hr hx)).norm.trans (by tfast))

section

omit [GridOK] [WindingPlacement.ArcOK]

lemma push_yard (hr : r ≤ 8) : MapsTo push (yard r) (yard r) := near_yard push_near hr
lemma pull_yard (hr : r ≤ 8) : MapsTo pull (yard r) (yard r) := near_yard pull_near hr

lemma push_ward : MapsTo push ward ward := push_yard (by norm_num)
lemma pull_ward : MapsTo pull ward ward := pull_yard (by norm_num)

lemma pull_bij : BijOn pull ward ward :=
  ⟨pull_ward, pull_field.injOn.mono ward_field,
    fun _ hx => ⟨_, push_ward hx, inverse.left (ward_field hx)⟩⟩

end

lemma push_lit : MapsTo push lit lit :=
  fun _ hx => ⟨push_ward hx.1, activeA_move hx.2 (push_near.axial _ (ward_field hx.1))⟩

omit [YardLaws] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [Cadence.Act] [GridOK]
  [LaunchLabels.Address] [WindingPlacement.ArcOK] [WindingPlacement.Interlude] [Plate]
  [Atlas.Charts] [VorticityClearance.Cleared] [VorticityClearance.Rough] [Atlas.Premium] in
lemma near_det (hn : Atlas.Near R) (hx : x ∈ field) :
    ‖(jac R x).det‖ = 1 ∧ 0 < (jac R x).det := by
  have d : ‖(jac R x).det - 1‖ < 1 := (hn.density _ hx).trans_lt (by tfast)
  refine ⟨by trop [d], lt_of_not_ge fun h => d.not_ge ?_⟩
  rw [norm_sub_rev, ← norm_one (α := 𝓡)]
  exact AsymptoticField.norm_mono zero_le_one ((le_sub_self_iff _).mpr h)

omit [GridOK] [WindingPlacement.ArcOK] in
lemma pull_change : IsChange field pull :=
  ⟨region8, pull_near.reg, pull_field.injOn, fun _ hx => (near_det pull_near hx).2.ne'⟩

omit [GridOK] [WindingPlacement.ArcOK] in
lemma push_change : IsChange field push :=
  ⟨region8, push_near.reg, push_field.injOn, fun _ hx => (near_det push_near hx).2.ne'⟩

/-! ### Trajectory -/

wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates
  Depth₁ Depth₂ VorticityClearance.Across

omit [HarmonicTransfer.FarApart] [YardLaws] [LaunchLabels.Address]
  [WindingPlacement.ArcOK] [WindingPlacement.Interlude] [Plate] [Atlas.Charts]
  [VorticityClearance.Cleared] [VorticityClearance.Rough] [Atlas.Premium]
  [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
  [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] in
lemma high_pad : high ×ˢ ward ⊆ pad := prod_mono high_season ward_field

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
  [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [WindingPlacement.ArcOK] in
lemma rough_regular : Regular rough pad :=
  let e := VorticityClearance.Across.run.euler
  Regular.of_euler e e.move.op Subset.rfl fun _ hq =>
    ⟨_, packet.level _ hq, (packet.cauchy _ hq).symm⟩

section

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [GridOK] [WindingPlacement.ArcOK]

lemma retag : Retag pad rough pad pull where
  path := rough_regular
  travel := travel_stat (LaunchDepth.Track.open_screen t2 _) pull_change
  send _ hq := ⟨hq.1, pull_field.mapsTo hq.2⟩
  density _ hq := (near_det pull_near hq.2).1
  pos _ hq := (near_det pull_near hq.2).2
  axial _ hq := pull_near.axial _ hq.2

lemma regular : Regular shade pad := retag.regular

lemma reframe (hq : q ∈ pad) :
    MovingDomain.frame shade q = MovingDomain.frame rough
      (shift pull q) * jac pull q.2 := retag.reframe hq

lemma density (hq : q ∈ pad) : (MovingDomain.frame shade q).det = (jac pull q.2).det := by
  have vol : (MovingDomain.frame rough (shift pull q)).det = 1 :=
    VorticityClearance.Across.run.euler.move.vol _ (retag.send hq)
  rw [reframe hq, Matrix.det_mul, vol, one_mul]

lemma strain (hq : q ∈ pad) :
    MovingDomain.strainY shade q = MovingDomain.strainY rough (shift pull q) := retag.strain hq

end

section
wvariable Plate.Static Plate.Room

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
  [VorticityClearance.Across] [Plate.Static] [YardLaws] [WindingPlacement.ArcOK] in
lemma seen (hq : q ∈ pad) (ht : q.1 ∈ Atlas.J) : rough q ∈ Plate.seen 0 q.1 8 := by
  refine Plate.Room.buffer (Nat.zero_le _) ht (by norm_num) _ ⟨_, hq.2, rfl⟩ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (packet.legacy.close _ hq ht).trans
  change (cost 305.1)⁻¹ / depth q.1 ≤ Real.exp (-p.B 282) / d₁ 0 q.1
  trop [one_depth q.1, depth_d ht]

omit [Calendar] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [YardLaws] [WindingPlacement.ArcOK] in
lemma rough_space (hq : q ∈ pad) : Space q.1 (rough q) :=
  ⟨VorticityClearance.Across.run.size _ hq, fun ht =>
    room_of_seen (seen hq (high_J (Plate.Static.exposed H_le ht))) ht⟩

omit [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.ArcOK] in
lemma space (hq : q ∈ pad) : Space q.1 (shade q) := rough_space (retag.send hq)

end

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [GridOK] [WindingPlacement.ArcOK] in
lemma spark (hq : q ∈ pad) (hne : skew shade q ≠ 0) : pull q.2 ∈ VorticityClearance.sparkCore := by
  have e : curl shade q = curl rough (shift pull q) := retag.spin hq
  have nonzero : curl rough (shift pull q) ≠ 0 := e ▸ mt skew_eq_zero.mpr hne
  exact (VorticityClearance.Across.run.euler.inside (retag.send hq) nonzero).2

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [GridOK] [WindingPlacement.ArcOK] in
lemma support (hq : q ∈ pad) (hne : skew shade q ≠ 0) : q.2 ∈ yard 6.28 :=
  inverse.right hq.2 ▸ push_yard (by norm_num) (spark hq hne).1

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma latch (hq : q ∈ pad) (ha : q.2 ∈ activeA) : skew shade q = 0 :=
  not_ne_iff.mp fun hne =>
    disjoint_left.mp WindingPlacement.ArcOK.disjoint
      (activeA_move ha (pull_near.axial _ hq.2)) (Sloop.spark_lanes (spark hq hne))

section
wvariable Plots

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [GridOK] [WindingPlacement.ArcOK] in
lemma holds (sub : T ⊆ season) : (board T).Holds site.W shadow.B :=
  fun t ht x hx hne => Plots.border_range.inside <| yard_mono (by norm_num) <|
    support (q := (t, x)) (season_pad ⟨sub ht, hx⟩) hne

end

/-! ### Temporal bills and early gain -/

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [Depth₂] [YardLaws] [GridOK] [WindingPlacement.ArcOK] in
lemma rough_chrono (ht : t ∈ season) : Chrono rough field t (pulse t) (tint t) := by
  have sub : field ⊆ MovingDomain.fibre pad t := fun _ hx => ⟨ht, hx⟩
  have fee := (pulse_tint ht).le
  have cap : ∀ x ∈ field, ‖rough (t, x)‖ ≤ 1 :=
    fun _ hx => VorticityClearance.Across.run.size _ (sub hx)
  have reg : ∀ x ∈ field, RegularAt rough (t, x) := fun _ hx => rough_regular.regAt ⟨ht, hx⟩
  by_cases deep : deep t
  · refine .caught (packet.dawn.low _ ht deep) ?_ ?_ sub fee cap reg
    · rw [pulse_deep deep]; exact le_of_eq (by rw [margin, norm_cpowN, Real.exp_neg])
    · rw [tint_deep deep]
  refine .caught (packet.dawn.through _ ht) ?_ ?_ sub fee cap reg
  · exact (pulse_other deep).trans_le (normal_breadth _)
  · rw [tint_other deep]

section

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [GridOK] [WindingPlacement.ArcOK]

lemma chrono (ht : t ∈ season) : Chrono shade field t (pulse t) (tint t) :=
  retag.chrono (rough_chrono ht) pull_field.mapsTo fun _ hx => ⟨ht, hx⟩

lemma vortex (hq : q ∈ pad) : ‖skew shade q‖ ≤ cost 355 / depth q.1 := by
  have e : ‖skew shade q‖ = ‖curl shade q‖ := (norm_axial_eq _).symm
  rw [e, show curl shade q = _ from retag.spin hq]
  exact packet.legacy.vortex _ (retag.send hq)

lemma ratio (ht : t ∈ season) (hs : s ∈ season) (le : s ≤ t)
    (hx : x ∈ field) (hb : pull x ∈ activeB) :
    ‖MovingDomain.frame shade (s, x) * (MovingDomain.frame shade (t, x))⁻¹‖ ≤
      cost 501 * (depth s ^ 2 / depth t ^ 2) := by
  have f := packet.moor.blueRate _ ⟨pull_field.mapsTo hx, hb⟩ _ ht _ hs
  rw [max_eq_left le, min_eq_right le] at f
  beta_reduce at f
  rw [inv_div_inv] at f
  exact (congrArg norm (retag.ratio (t := s) (s := t) ⟨hs, hx⟩ ⟨ht, hx⟩)).trans_le f

end

omit [WindingPlacement.ArcOK] in
/-- Stability through the prefix with contraction factor `[520]⁻¹`. -/
lemma gain (ht : t ∈ early) (hs : s ∈ Icc entry t) (hx : x ∈ field) :
    weight t * ‖((MovingDomain.frame shade (t, x))⁻¹)ᵀ * (MovingDomain.frame shade (s, x))ᵀ *
      skew shade (s, x)‖ ≤ (cost 520)⁻¹ * weight s := by
  have year := full_season (early_full ht)
  have point : (s, x) ∈ pad := ⟨ord_season.out entry_season year hs, hx⟩
  by_cases zero : skew shade (s, x) = 0
  · rw [zero, mul_zero, norm_zero, mul_zero]
    trop [(weight_mem s).1]
  have amp := ratio year point.1 hs.2 hx (Sloop.spark_lanes (spark point zero))
  have force : ‖skew shade (s, x)‖ ≤ cost 355 / depth s := vortex point
  have mono : depth t ≤ depth s := Depth₂.anti _ hs.2
  have deep := depth_large (ht.2.trans tail_hand)
  change depth t ^ (1.3 : ℝ) * _ ≤ _ * depth s ^ (1.3 : ℝ)
  rw [← Matrix.transpose_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_matMul_le _ _)
    (Real.rpow_nonneg ((one_depth t).trans' zero_le_one) _))
  rw [Matrix.norm_transpose]
  trop [amp, force, mono, deep]

end Shade
end

/-!
## Paying for pressure geometry

Calendar and footprint interface to the single-anchor calculation.
A `Stencil` works through an interval and on a fixed footprint,
with spatial directions tested there. A `Run` coordinates a collar
and a (typically closed) time span. A `Job` requests a price for
a particular drum: time widths should fit the calendar pulses;
spatial widths, on each footprint, should fit (with slack) the
spatial stencil.
-/

section
wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂

abbrev booth (t : 𝓡) (U : Set AsymptoticVector3) (A : Axes) (P : ℝ) : Room :=
  ⟨t, pulse t, tint t, U, A.cap, P⟩

structure Stencil (Y : Path) (T : Set 𝓡) (U : Set AsymptoticVector3) (A : Axes) (P : ℝ) : Prop where
  price : cost 500 ≤ P
  room : ∀ t ∈ T, Workshop Y (booth t U A P)

structure Run (Y : Path) (year T : Set 𝓡) : Prop where
  boardOK : (board year).OK
  regular : Regular Y (board year).dom
  valid : year ⊆ season
  span : T ⊆ year
  tail : tailI ∈ T
  ord : T.OrdConnected

def Tested (Y : Path) (t : 𝓡) (x : AsymptoticVector3) (D : Set AsymptoticVector3) (P : ℝ) :=
  ∃ U A, x ∈ U ∧ Workshop Y (booth t U A P) ∧ A.Seats (P ^ 4) D

def Hours (T : Set 𝓡) (pace : 𝓡 → Set 𝓡) :=
  ∀ t ∈ T, pace t ⊆ taps (pulse t)

structure Job (Y : Path) (year : Set 𝓡) (d : Drum) (P : ℝ) : Prop extends Run Y year d.span where
  price : cost 500 ≤ P
  grade : d.grade = 0
  hours : Hours d.span d.pace
  fit : ∀ t ∈ d.span, ∀ x ∈ ward, Tested Y t x (d.thin x) P

variable {Y : Path} {U D : Set AsymptoticVector3} {A : Axes} {Q : ℝ} {d : Drum} {pace : 𝓡 → Set 𝓡}

namespace Stencil

omit [HarmonicTransfer.Material.Farm] [YardLaws] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma create
    {S : Set Event} {V : Set AsymptoticVector3}
    (price : cost 500 ≤ P)
    (term : Term T)
    (regular : Regular Y S) (fits : T ×ˢ V ⊆ S)
    (chrono : ∀ t ∈ T, Chrono Y V t (pulse t) (tint t))
    (size : ∀ p ∈ T ×ˢ V, ‖MovingDomain.frame Y p‖ ≤ P)
    (op : OpenRep U) (axes : DiscRegion 𝓡 U A.cap) (sub : U ⊆ V)
    (space : ∀ t ∈ T, ∃ B, ∀ x ∈ U, JetBound A.cap (slice Y t) x B) :
    Stencil Y T U A P := by
  refine ⟨price, fun t ht => ?_⟩
  have h {s} (hs : s ∈ Metric.ball t (pulse t)) := (mem_ball_iff_norm.mp hs).le
  have time : Metric.ball t (pulse t) ⊆ T := fun _ hs => term.stable _ ht _ (h hs)
  have place := prod_mono time sub
  exact {
    radius := pulse_pos t
    price := (one_le_cost _).trans price
    cost := (tint_le t).trans ((show cost 356 ≤ cost 500 by tfast).trans price)
    axes
    regular := regular.mono ((OpenRep.ball ..).prod op) (place.trans fits)
    temporal s hs := by
      have c := (chrono s (time hs)).restrict sub
      have ts := tick (term.year ht) (h hs)
      rw [(tick_eq ts).1, (tick_eq ts).2] at c
      exact c
    size _ hp := size _ (place hp)
    spatial _ hs := space _ (time hs) }

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws] [GridOK]
  [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma tested (s : Stencil Y T U A P) (ht : t ∈ T) (hx : x ∈ U)
    (fit : A.Seats (P ^ 4) D) : Tested Y t x D P :=
  ⟨U, A, hx, s.room _ ht, fit⟩

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws] [GridOK]
  [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma shifts_fit (fit : A.Seats (P ^ 4) D) (hr : pace t ⊆ taps (pulse t)) :
    shifts D pace t ⊆ (booth t U A P).dirs :=
  union_subset_union (prod_mono .rfl (fun _ hv => fit _ hv)) (prod_mono hr .rfl)

variable (s : Stencil Y T ward A P)
include s

omit [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma border : (booth t ward A P).Border := by
  intro x hx y hy
  apply YardLaws.stable hx
  apply (mem_ball_iff_norm.mp hy).le.trans
  change P⁻¹ ≤ _
  trop [s.price]

variable [Geo.CollarTheory]

omit [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma move {I} (sub : I ⊆ T) (hours : Hours I pace)
    (fit : A.Seats (P ^ 4) D) :
    Movement ward I (shifts D pace) Y :=
  fun t ht _ hx _ hy => JetBound.mono_set
    ((s.room _ (sub ht)).move s.border hx hy) (shifts_fit fit (hours t ht))

omit [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma apart (ht : t ∈ T) (hx : x ∈ ward) (hy : y ∈ ward) :
    ‖x - y‖ ≤ P ^ 4 * ‖Y (t, x) - Y (t, y)‖ :=
  (s.room _ ht).separation s.border (fun _ hz =>
    (YardLaws.size8 (ward_field hz)).trans
      ((show HarmonicTransfer.Material.fieldCost ≤ cost 500 by tfast).trans s.price)) hx hy

end Stencil

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma hours_calendar : Hours wide geometryPace :=
  fun _ ht _ hx => pace_fits (high_season (wide_high ht)) hx

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws] [GridOK]
  [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma hours_space : Hours T (fun _ => ∅) := fun _ _ => empty_subset _

abbrev make (Y : Path) := (scan Y).build tailI

section

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂]

lemma Run.ok (r : Run Y year T) : (scan Y).OK (board year) :=
  r.regular.ok Subset.rfl

lemma Run.vie (r : Run Y year T) : (make Y).OK (board year) :=
  Build.ok r.boardOK r.ok (r.span r.tail)

lemma Run.restrict {U} (r : Run Y year T) (sub : U ⊆ T) (tail : tailI ∈ U)
    (ord : U.OrdConnected) : Run Y year U :=
  ⟨r.boardOK, r.regular, r.valid, sub.trans r.span, tail, ord⟩

end

omit [YardLaws] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma Run.short (r : Run Y year T) (ht : t ∈ T) : ‖t‖ ≤ 1 :=
  Ports.norm_hours (season_hours (r.valid (r.span ht)))

namespace Job

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma of_stencil (r : Run Y year d.span) (grade : d.grade = 0) (hours : Hours d.span d.pace)
    (s : Stencil Y T ward A P) (sub : d.span ⊆ T) (f : ∀ x, A.Seats (P ^ 4) (d.thin x)) :
    Job Y year d P :=
  ⟨r, s.price, grade, hours, fun _ ht _ hx => s.tested (sub ht) hx (f _)⟩

variable (j : Job Y year d P)
include j

omit [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma drum : d.OK (board year) where
  interval := j.ord
  subset := j.span
  size _ := j.short
  slow t ht _ hw :=
    have h : pulse t * tint t ≤ 1 := (pulse_tint (j.valid (j.span ht))).le
    le_trans (j.hours t ht hw) <|
      (le_mul_of_one_le_right (pulse_pos t).le (tint_one t)).trans h

section

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]

lemma one : 1 ≤ P := (one_le_cost _).trans j.price

lemma enter (ht : t ∈ d.span) (hx : x ∈ ward) :
    ∃ U A, x ∈ U ∧ Workshop Y (booth t U A P) ∧
      (d.box (board year)).thin (t, x) ⊆ (booth t U A P).dirs :=
  let ⟨_, _, hx', w, fit⟩ := j.fit t ht x hx
  ⟨_, _, hx', w, Stencil.shifts_fit fit (j.hours _ ht)⟩

lemma tab {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : FieldOn E}
    (reg : RegularOn f (board year).dom) (nonneg : 0 ≤ Q)
    (wage : ∀ (t) (_ : t ∈ d.span) (U A),
      Workshop Y (booth t U A P) → ∀ x ∈ U,
      JetBound (booth t U A P).large f (t, x) Q) :
    Tab (d.box (board year)) f Q :=
  .of_cjet j.grade reg nonneg fun _ hp ht =>
    let ⟨_, _, hx, w, thin⟩ := j.enter ht hp.2
    (wage _ ht _ _ w _ hx).mono_set (thin.trans w.sub)

lemma position : Tab (d.box (board year)) Y 1 :=
  j.tab j.regular.reg zero_le_one fun _ _ _ _ w _ hx => w.position (w.point hx)

end

omit [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma strain (cheap : ∀ t ∈ d.span, tint t ≤ Q) :
    Tab (d.box (board year)) (MovingDomain.strainY Y) Q :=
  j.tab j.regular.reg_strainY (zero_le_one.trans ((tint_one _).trans (cheap _ j.tail)))
    fun _ ht _ _ w _ hx => (w.grad_fee (w.point hx)).mono (cheap _ ht)

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma speed : Tab (d.box (board year)) (MovingDomain.dot Y) P :=
  j.tab j.regular.reg_dot (zero_le_one.trans j.one)
    fun _ _ _ _ w _ hx => (w.speed (w.point hx)).mono w.cost

omit [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma stream_rate : (scan Y).Rate (d.box (board year)) P where
  Y := j.position.mono j.one
  F := j.tab j.regular.reg_frame (zero_le_one.trans j.one)
    fun _ _ _ _ w _ hx => w.fee (w.point hx)
  A := j.strain fun _ _ => (tint_le _).trans ((show cost 356 ≤ cost 500 by tfast).trans j.price)
  invertible p hp _ := by
    change ‖((MovingDomain.frame Y p).det)⁻¹‖ ≤ _
    rw [norm_inv, j.regular.density _ hp, inv_one]
    exact j.one
  relative _ hp ht :=
    let ⟨_, _, hx, w, thin⟩ := j.enter ht hp.2
    (w.relative hx).mono_set thin

omit [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma rate (h : P ^ 100 ≤ Q) : (make Y).Rate (d.box (board year)) Q :=
  Build.rate j.boardOK j.drum j.grade j.ok j.tail j.one j.stream_rate h

end Job
end

/-!
## Through the late collars

Pay spatial rates, also through mixed jets, on fixed footprints:
for sun just the ward; for shade also its lit part.
Use the EP single-slice geometry and the pairing in the late atlas.
Both have modest price on the high collar even after taking off
the depth weight. For shade the same procedure covers the longer
collar (`after`) with a secondary price.
-/

abbrev primary := cost 539
abbrev secondary := cost 703
abbrev maximum := cost 811.9

-- Sun, shade, shade on active A margin, shade on full season.
def large : Axes := ⟨(cost 530)⁻¹, (cost 530)⁻¹⟩
def dim : Axes := ⟨(cost 530)⁻¹, (cost 811.5)⁻¹⟩
def bright : Axes := ⟨(cost 530)⁻¹, (cost 800.05)⁻¹⟩
def relay : Axes := ⟨Real.exp (-Relay.horiz), Real.exp (-Relay.vert)⟩

section

omit [HarmonicTransfer.Material.Farm] [YardLaws]

lemma primary_base : cost 500 ≤ primary := by tfast
lemma secondary_base : cost 500 ≤ secondary := by tfast
lemma maximum_base : cost 500 ≤ maximum := by tfast

lemma dim_bright : dim.cap ⊆ bright.cap := Axes.mono le_rfl (by tfast)

end

omit [HarmonicTransfer.FarApart] in
lemma wardRegion {A : Axes} (hx : 0 < A.x) (hz : 0 < A.z) (h : A.x ≤ Real.exp (-p.B 281)) :
    DiscRegion 𝓡 ward A.cap :=
  Axes.region hx hz fun _ hw _ hv => YardLaws.add hw (hv.1.trans h)

lemma large_region : DiscRegion 𝓡 ward large.cap := by apply wardRegion <;> tfast
lemma dim_region : DiscRegion 𝓡 ward dim.cap := by apply wardRegion <;> tfast
lemma relay_region : DiscRegion 𝓡 ward relay.cap := by apply wardRegion <;> tfast

omit p [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma cap_window {A : Axes} {a b : ℝ} (hx : A.x ≤ a) (hz : A.z ≤ b) :
    A.cap ⊆ WindingPlacement.window a b :=
  fun _ hv => ⟨(norm_hor_le _).trans (hv.1.trans hx), hv.2.trans hz⟩

section

omit [HarmonicTransfer.Material.Farm] [YardLaws]

lemma width_large : large.Seats (primary ^ 4) width := Axes.seats_hor (by tfast) (by tfast)
lemma width_dim : dim.Seats (primary ^ 4) width := Axes.seats_hor (by tfast) (by tfast)

lemma Sun.drill : large.Seats (primary ^ 4) (ball (cost 545)) :=
  Axes.seats_ball (by tfast) (by tfast)

end

structure Spread (P H V : ℝ) : Prop where
  base : dim.Seats (P ^ 4) (PressureLaw.hor H)
  tall : bright.Seats (P ^ 4) (ball V)

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma cloud : Spread primary (cost 545) (cost 800.2) :=
  ⟨Axes.seats_hor (by tfast) (by tfast), Axes.seats_ball (by tfast) (by tfast)⟩

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma pose : Spread secondary bandwidth Stage.budget :=
  ⟨Axes.seats_hor (by tfast) (by tfast), Axes.seats_ball (by tfast) (by tfast)⟩

namespace Shade

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma mixed : dim.Seats (secondary ^ 4) Stage.mixed :=
  pose.base.union (Axes.seats_ball (by tfast) (by tfast))

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma highSeats : relay.Seats (maximum ^ 4) Stage.high :=
  Axes.seats_ball (by tfast) (by tfast)

end Shade

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁]
  [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma dim_window : dim.cap ⊆ WindingPlacement.window Atlas.fineX Atlas.paperZ :=
  cap_window (by tfast) (by change (cost 811.5)⁻¹ ≤ _; trop [Atlas.vega_lo, Atlas.vega_hi])

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
  [Cadence.Act] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma bright_window : bright.cap ⊆ WindingPlacement.window Atlas.fineX Atlas.smoothZ :=
  cap_window (by tfast) (by tfast)

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Encore] [Cadence.Act] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma written {Y : Path} {C : Set AsymptoticVector3} {a b : ℝ}
    (h : Atlas.Written Y (t, x) a b) (sub : C ⊆ WindingPlacement.window a b) :
    JetBound C (slice Y t) x 1 :=
  h.position.right fun _ hv =>
    ⟨norm_zero.trans_le (Atlas.breadth_pos t).le, sub hv⟩

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws]
  [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] in
/-- Removing the depth weight after taking the evening collar. -/
lemma unbar {M : AsymptoticMatrix3} (ht : t ∈ Atlas.J)
    (price : depth t ^ 2 * cost 500 ≤ P)
    (bound : ‖Geo.bar (d₁ 0 t) M‖ ≤ cost 500) : ‖M‖ ≤ P := by
  rw [← depth_d ht] at bound
  exact (Atlas.norm_unbar (one_depth t) M).trans
    ((mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans price)

omit [HarmonicTransfer.Material.Farm] [YardLaws]
  [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma high_price (ht : t ∈ high) : depth t ^ 2 * cost 500 ≤ primary := by
  trop [depth_high ht, one_depth t]

omit [HarmonicTransfer.Material.Farm] [YardLaws] [Calendar]
  [Routes] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma after_price (ht : t ∈ after) : depth t ^ 2 * cost 500 ≤ secondary := by
  trop [depth_after ht, one_depth t]

namespace Sun

omit [HarmonicTransfer.Material.Farm] [YardLaws]
  [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma fit (ht : t ∈ high) (hv : v ∈ large.cap) :
    ((0 : 𝓡), v) ∈ Geo.cone (d₁ 0 t) (Geo.Final.time t) Geo.Final.space := by
  refine ⟨norm_zero.trans_le (by trop [Ports.reach_pos t]),
    hv.1.trans (by tfast), hv.2.trans ?_⟩
  change (cost 530)⁻¹ ≤ _
  rw [← depth_d (high_J ht)]
  trop [depth_high ht, one_depth t]

abbrev morning := Icc (hand (-12)) (hand 32)

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm] [YardLaws]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Encore] [Cadence.Act] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma morning_wide : morning ⊆ wide :=
  Icc_subset_Icc_right (hand_lt_finish (by rw [norm_ofNat_col])).le

omit [HarmonicTransfer.Material.Farm] [YardLaws] [Encore] [Cadence.Act]
  [GridOK] [Calendar] [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma morning_high : morning ⊆ high := morning_wide.trans wide_high

omit [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma cheap (t) (ht : t ∈ morning) : tint t ≤ startup :=
  (tint_deep (hand_deep ht.2)).trans_le (by tfast)

wvariable Plots Playbill.Premiered Geo.Final.Premium

omit [Plots] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
  [Playbill.Premiered] [YardLaws] [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma size (ht : t ∈ high) (hx : x ∈ field) : ‖MovingDomain.frame sun (t, x)‖ ≤ primary :=
  unbar (high_J ht) (high_price ht) (((rate ht).hero.frame _ hx).norm.trans (by tfast))

omit [Plots] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma stencil : Stencil sun high ward large primary :=
  .create primary_base high_term regular (prod_mono high_J Subset.rfl)
    (fun _ => chrono) (fun _ h => size h.1 h.2) region large_region ward_field
    fun _ ht => ⟨_, fun _ hx =>
      ((rate ht).hero.position _ (ward_field hx)).right (fun _ => fit ht)⟩

omit [Calendar] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [Plots] in
lemma wideRun : Run sun high wide :=
  ⟨high_board, regular.mono (high_rep.prod region) high_pad, high_season,
    wide_high, tail_wide, ordConnected_Icc⟩

omit [Plots] in
lemma work : Job sun high sunny primary :=
  .of_stencil wideRun rfl hours_calendar stencil wide_high fun _ => drill

omit [Plots] in
lemma check : Job sun high comparison primary :=
  .of_stencil wideRun rfl hours_space stencil wide_high fun _ => width_large

omit [Calendar] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [Plots] in
lemma morningRun : Run sun high morning :=
  wideRun.restrict morning_wide ⟨tail_wide.1, tail_hand⟩ ordConnected_Icc

omit [Plots] in
lemma dawnJob : Job sun high dawn primary :=
  .of_stencil morningRun rfl hours_space stencil morning_high fun _ => drill

omit [Plots] in
lemma pinkJob : Job sun high pink primary := by
  refine .of_stencil morningRun rfl ?_ stencil morning_high fun _ => Axes.seats_empty
  intro t ht v hv
  change ‖v‖ ≤ pulse t
  rw [pulse_deep (hand_deep ht.2)]
  exact hv

lemma day [Geo.CollarTheory] : Day site smooth where
  venue := site_ok
  vie := wideRun.vie
  support := holds
  rate := work.rate (by tfast)
  dawn_A := dawnJob.strain cheap
  move := stencil.move wide_high hours_calendar drill

end Sun

/-! ### Two footprints for the cleared pressures -/

wvariable WindingPlacement.ArcOK

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma bright_region : DiscRegion 𝓡 lit bright.cap := by
  refine Axes.region (by tfast) (by tfast) fun _ hx _ hv => ?_
  exact ⟨YardLaws.add hx.1 (hv.1.trans (by tfast)),
    activeA_add hx.2 (hv.2.trans_lt (by tfast))⟩

omit p [HarmonicTransfer.FarApart] [YardLaws] [HarmonicTransfer.BufferedCylinder.Hall]
  [Encore] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [WindingPlacement.Interlude] [Depth₂] [WindingPlacement.ArcOK] in
lemma lit_field : lit ⊆ field := inter_subset_left.trans ward_field

omit p [HarmonicTransfer.FarApart] [YardLaws] [HarmonicTransfer.BufferedCylinder.Hall]
  [Encore] [GridOK] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [WindingPlacement.Interlude] [Depth₂] [WindingPlacement.ArcOK] in
lemma lit_active (hx : x ∈ lit) : x ∈ WindingPlacement.active := Or.inl hx.2

/-- Pose prices: horizontal everywhere; more vertical room on the active A footprint. -/
abbrev wings (H V : ℝ) (x : AsymptoticVector3) :=
  {d | d ∈ PressureLaw.hor H ∨ x ∈ activeA ∧ d ∈ ball V}

variable {H V : ℝ}

omit [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [WindingPlacement.ArcOK] [HarmonicTransfer.Material.Farm] [YardLaws] in
lemma Spread.lit (f : Spread P H V) (x : AsymptoticVector3) :
    bright.Seats (P ^ 4) (wings H V x) := by
  rintro d (h | ⟨_, h⟩) _ hc
  · exact dim_bright (f.base _ h _ hc)
  · exact f.tall _ h _ hc

omit p [HarmonicTransfer.FarApart] [HarmonicTransfer.Material.Farm]
  [YardLaws] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK]
  [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁]
  [WindingPlacement.Interlude] [Depth₂] [WindingPlacement.ArcOK] in
lemma off (h : x ∉ activeA) : wings H V x ⊆ PressureLaw.hor H := by
  rintro _ (hv | ⟨ha, _⟩)
  · exact hv
  exact False.elim (h ha)

namespace Shade

wvariable VorticityClearance.Across Atlas.Premium Atlas.Poster

omit [HarmonicTransfer.FarApart] [YardLaws] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [WindingPlacement.ArcOK] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Premium] in
lemma pair : Atlas.Pairing shade sun := Atlas.Poster.pairing

structure Leaves (T : Set 𝓡) (P : ℝ) : Prop where
  outer : Stencil shade T ward dim P
  inner : Stencil shade T lit bright P

section

omit [HarmonicTransfer.BufferedCylinder.Dates]

lemma leaves (price : cost 500 ≤ P) (term : Term T) (late : T ⊆ Atlas.J)
    (size : ∀ t ∈ T, depth t ^ 2 * cost 500 ≤ P) : Leaves T P := by
  have bound : ∀ p ∈ T ×ˢ field, ‖MovingDomain.frame shade p‖ ≤ P :=
    fun _ h => unbar (late h.1) (size _ h.1) (pair.size (late h.1) h.2).1
  have time := fun t (ht : t ∈ T) => chrono (term.year ht)
  have fits := prod_mono term.year (Subset.refl field)
  constructor
  · exact .create price term regular fits time bound region dim_region ward_field
      fun _ ht => ⟨_, fun _ hx => written (pair.bill (late ht) (ward_field hx)) dim_window⟩
  · exact .create price term regular fits time bound lit_rep bright_region lit_field
      fun _ ht => ⟨_, fun _ hx =>
        written (pair.active (late ht) ⟨lit_field hx, lit_active hx⟩) bright_window⟩

lemma peakLeaves : Leaves high primary :=
  leaves primary_base high_term high_J (fun _ => high_price)

lemma extra : Leaves after secondary :=
  leaves secondary_base after_term after_J (fun _ => after_price)

end

omit [VorticityClearance.Motif] [Playbill.FinalID] [Atlas.Poster]
  [Calendar] [Depth₁] [Depth₂] [WindingPlacement.ArcOK] in
lemma wideRun : Run shade high wide :=
  ⟨high_board, regular.mono (high_rep.prod region) high_pad, high_season,
    wide_high, tail_wide, ordConnected_Icc⟩

lemma check : Job shade high comparison primary :=
  .of_stencil wideRun rfl hours_space peakLeaves.outer wide_high fun _ => width_dim

omit [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Premium]
  [VorticityClearance.Motif] [Playbill.FinalID] [Atlas.Poster] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [WindingPlacement.ArcOK] [YardLaws] in
lemma Leaves.tested (s : Leaves T P) (f : Spread P H V) (ht : t ∈ T) (hx : x ∈ ward) :
    Tested shade t x (wings H V x) P := by
  by_cases h : x ∈ activeA
  · exact s.inner.tested ht ⟨hx, h⟩ (f.lit x)
  exact s.outer.tested ht hx (f.base.mono (off h))

wvariable Plots

lemma work : Job shade high (cloudy site) primary :=
  ⟨wideRun, primary_base, rfl, hours_calendar, fun _ ht _ => peakLeaves.tested cloud (wide_high ht)⟩

end Shade
end

/-! ### Sunny motion as late reference for the pressure interface -/

theorem sunny_steps :
    WStep (YardLaws Playbill.Premiered Geo.Final.Premium Depth₁ Depth₂ Designation)
      (Roots Belts Credit Late : Velocity) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  let := office
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact {
      gate := ⟨_, GridOK.h.pos.ne', H_le, Subset.rfl, Sun.gate⟩
      retains _ hr _ ht := Sun.retains ht (hr.trans (by norm_num))
      trail := ⟨_, Plots.point_mem, fun _ => Sun.trail⟩
      pace _ := Sun.paid }
  · exact {
      yard_eq := rfl
      inner := Plots.inner_range.inside
      outer := Plots.inner_range.covers.trans (yard_mono (by norm_num))
      belt := Plots.block_range.inside
      vortex := fun t ht x hx => Sun.support (q := (t, x)) (Sun.high_pad ⟨ht, hx⟩) }
  · exact ⟨_, _, PortEnvironment.Launch.Duo.dial_ok,
      (Playbill.Premiered.finale.resident Sun.a).cheap, fun _ => Sun.velocity⟩
  · refine {
      reg := Sun.arc_reg.mono strip_high
      standard := fun t ht => (Sun.point_rate (strip_high ht)).mono_set ?_
      low := ?_
      slope := fun _ ht => (Sun.point_speed (strip_high ht)).norm
      shadow := ⟨_, Plots.point_mem, fun _ ht => (Sun.trail (strip_high ht)).1⟩ }
    · exact fun _ hx => le_trans hx
        ((normal_pulse (high_season (strip_high ht))).trans' (by trop [Ports.reach_pos t]))
    · intro t ht h
      rw [← pulse_deep (hand_deep h)]
      exact Sun.point_rate (strip_high ht)
  · exact {
      det := fun _ hx => Sun.run.euler.move.vol _ (Sun.high_pad hx)
      strain := fun _ _ => rfl
      dot := Sun.work.speed.mono (by tfast)
      pink := Sun.pinkJob.strain Sun.cheap
      fixed_label := ⟨_, point_ward, fun _ _ => rfl⟩ }

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
