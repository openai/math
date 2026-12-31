module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClimateDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsUncut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Fixture -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillMarkDamp -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

-- internal

/-!
# Temperate climates for macroscopic propagation

Package estimates in each region, including robust damping.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

-- begin internal

open Set Cyl ER Fourth
namespace BreezeProof
open scoped Epoch Price

open scoped Accelerate
open Breeze Gauge

epoch_bundle Table where
  desk := Desk.usually
  solve := nominal
  point := uncutFIR
  host := uncutBook
  marker := markersX
  sheet := XPair.sheet
  steps := ladder

attribute [local instance] Table.desk Table.steps Desk.bounds Desk.ready'

/-! ### The scale weight -/

def potential (R : Region) (x : X 4) :=
  ell R.rulingSide x + Shape.red.rate R * x 0

lemma potential_smooth (R : Region) : COn ⊤ (potential R) (tube 1) :=
  fun x _ => (ell_cAt _ _).add (contDiffAt_const.mul (by fun_prop))

lemma potential_per (R : Region) (L : ℝ) : Periodic (potential R) L := by
  intro x
  cases R <;> simp only [potential, Region.rulingSide, ell, Cyl.r, rad, Shape.rate,
    X.tail_add, X.tail_cons, add_zero, Pi.add_apply, X.cons_zero] <;> ring

lemma potential_pd (R : Region) (i : Fin 4) (x : X 4) :
    pd i (potential R) x =
      grad4 (ell R.rulingSide) x i + if i = 0 then Shape.red.rate R else 0 := by
  refine (pd_of i ((ell_cAt _ x).diff1.hasFDerivAt.add
    ((hasFDerivAt_apply 0 x).const_mul _))).trans ?_
  simp [grad4, pd, axis_apply, eq_comm]

variable [Epoch] [Table]

lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X 4 → E} (hf : COn ⊤ f (tube 1)) (hp : Periodic f Δ) :
    Stable (fixture f) :=
  stable_fixture (Ev.all hf) (Ev.all hp) fun _ => hp.sym_tube Breeze.pos hf

lemma weight_log (R : Region) : Stable (fixture (potential R)) :=
  fixed (potential_smooth _) (potential_per _ _)

lemma weight (R : Region) : Stable R.rho ∧ ∃ δ : ℝ, 0 < δ ∧ Ev (∀ x, δ ≤ R.rho x) := by
  let w := fixture (potential R)
  have hw : Stable w := weight_log _
  obtain ⟨d, _, hd⟩ := Dom.uniform_ordinary_one (p := fun _ => True)
    (fun x _ => (hw.low x).val)
  refine ⟨?_, _, Real.exp_pos (-d), hd.mono fun h x =>
    Real.exp_le_exp.mpr (abs_le.mp (h x trivial)).1⟩
  change Stable (Real.exp ∘ w)
  refine ⟨hw.smooth.mono (fun h x hx => (h x hx).exp), ?_, fun x => ?_⟩
  · exact hw.periodic.mono fun hp => hp.map Real.exp
  · have b : ordinary.Safe (Icc (-d) d) (w x) :=
      .of_compact isCompact_Icc (hd.mono fun h => abs_le.mp (h x trivial))
    exact (hw.low x).smooth (fun _ _ => Real.contDiff_exp.contDiffAt) b

lemma weight_pd (R : Region) :
    Ev (∀ x ∈ tube 1, ∀ i, pd i R.rho x =
      R.rho x * (grad4 (ell R.rulingSide) x i + if i = 0 then Shape.red.rate R else 0)) := by
  evt [(weight_log R).smooth] with hw
  intro x hx i
  change pd i (fun y => Real.exp (fixture (potential R) y)) x =
    Real.exp (fixture (potential R) x) * _
  rw [pd_scalar i (Real.hasDerivAt_exp _) ((hw x trivial).lower le_top).diff1,
    fixture_pd (potential_smooth _) i hx, potential_pd]

/-! ### Local settings -/

lemma aux_i :
    Ev (EqOn Region.interior.aux ((station.law .inner).freeze gStar).a (tube 1)) := by
  evt [Table.solve.patch_exact, Desk.fir.freeze_congr] with h eq
  rw [eq _ _ h]
  exact fixture_eq _

omit [Table] in
lemma aux_x [Cur] (s : Side) :
    EqOn s.region.aux (station.par s).base.a (tube 1) := by
  cases s <;> exact fixture_eq _

omit [Epoch] [Table] in
lemma split {p : Region → Prop} (i : p .interior) (x : ∀ s : Side, p s.region)
    (R : Region) : p R := by
  cases R
  · exact i
  · exact x .inner
  · exact x .outer

omit [Epoch] [Table] in
lemma rule (s : Side) : s.region.rulingSide = s := by cases s <;> rfl

lemma aux (R : Region) : Stable R.aux := by
  induction R using split with
  | i =>
    exact stable_fixture Table.point.a_reg (Table.point.periodic.mono fun h => h.1)
      Table.point.a
  | x s =>
    have h : Stable (fixture (station.par s).base.a) := by
      refine stable_fixture ?_ ?_ (StationBounds.aux s)
      · exact Desk.good.mono fun g _ hx => Ports.base_a (g.smooth s) hx
      · evt [Desk.good, Desk.cvg.period] with g eq
        rw [← Desk.period, ← eq]
        have per : (station.par s).Periodic station.L := by
          cases s
          · exact g.bg.setup.inner.periodic
          · exact g.bg.setup.cap.periodic
        exact congrFun per.base_a
    cases s <;> exact h

lemma aux_z (R : Region) :
    Ev (∀ x ∈ tube 1, Raw.z (R.aux x) = grad4 (ell R.rulingSide) x) := by
  induction R using split with
  | i =>
    evt [aux_i, z_inner] with eq z
    intro x hx
    rw [eq hx]
    exact z x gStar
  | x s =>
    evt [z_base s] with z
    intro x hx
    rw [aux_x s hx, rule, z]

omit [Table] in
lemma norms_eq [Cur] (R : Region) :
    EqOn R.norms (flatDamp R.rulingSide) (tube 1) :=
  fixture_eq _

lemma norms_grad [Cur] (R : Region) :
    EqOn (grad4 R.norms) (grad4 (flatDamp R.rulingSide)) (tube 1) := by
  intro x hx
  funext i
  exact fixture_pd (Desk.cool.smooth _) i hx

lemma fixtures (R : Region) : Fixtures R where
  aux := aux R
  norms := fixed (Desk.cool.smooth _) (Desk.cool.periodic _)
  rho := (weight R).1
  drho := by
    evt [weight_pd R, aux_z R] with h z
    intro x hx i
    rw [h x hx, z x hx]
  z := aux_z R
  weight := .all fun _ hx => congrArg Real.exp (fixture_eq (potential R) hx)
  rho_pos := (weight R).2
  inv := by
    obtain ⟨C, h⟩ := Desk.cool.inverse_bound pos R.rulingSide
    refine ⟨C, Ev.all fun x hx => ?_⟩
    rw [norms_eq _ hx]
    exact h x hx

/-! ### The interior host

Compose the nice host from Uncut with a spatial fold fixed on the
tube. (No need for a range estimate for this fold since the nice
host already has global bounds.) -/

lemma book : UncutBook tuned := Table.host _ (.all tuned_norm)

def capture (x : X 4) : X 4 := X.cons (x 0) (fixture X.tail x)

omit [Table] in
lemma host_i [Cur] : EqOn Region.interior.host (gHostNiceOn tuned) (tube 1) := by
  intro x hx
  apply congrArg (gHostNiceOn tuned)
  dsimp only
  rw [fixture_eq _ hx, X.cons_tail]

lemma tail : Stable (fixture (X.tail : X 4 → _)) :=
  fixed (fun _ _ => (X.tailL _).contDiff.contDiffAt)
    (fun x => by simp)

lemma capture_sm : Ev (COn ⊤ capture univ) := by
  evt [tail.smooth] with h
  intro x hx
  have t : CAt ⊤ (fun y => y 0) x := by unfold CAt; fun_prop
  exact (X.consEquiv 3).toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (t.prodMk (h x hx))

lemma capture_fit (x : ℋ (X 4)) :
    ordinary.Fits ⊤ capture x 1 1 := by
  have t : ordinary.Drift ⊤ (fun y => y 0) x 1 1 := Drift.coord_self 0 (by simp; exact Dom.refl)
  exact ((t.prodMk (tail.low x).drift).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap).fits_one

lemma host_i_smooth : Smooth Region.interior.host := by
  change Smooth (gHostNiceOn tuned ∘ capture)
  obtain ⟨C, hc⟩ := book.nice.host.regular
  refine ⟨?_, ?_, ?_, C, ?_⟩
  · evt [book.smooth_gHost, capture_sm] with g c
    exact fun x hx => (g _ trivial).comp x (c x hx)
  · evt [book.nice.host.periodic, tail.periodic] with g t
    refine ⟨fun x k => ?_, fun x => ?_⟩
    · apply congrArg (gHostNiceOn tuned)
      simp [capture, t.space]
    · dsimp only [Function.comp_apply]
      refine Eq.trans (congrArg _ ?_) (g (capture x))
      apply X.ext_tail
      · simp [capture]
      · simpa [capture] using t.time x
  · exact hc.mono fun h x => (h (capture x)).1.eventually_temporal.self_of_nhds
  · evt [hc] with h
    intro x
    refine le_trans ?_ (h (capture x)).2
    unfold Ray.size
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)

lemma order : (temperOrder : ℕ∞) ≤ kHost := by
  norm_cast
  unfold temperOrder kHost
  have := Table.steps
  price only

omit [Table] in
lemma host_x [Cur] (s : Side) : s.region.host = XPair.host s := by cases s <;> rfl

lemma host_smooth (R : Region) : Smooth R.host := by
  induction R using split with
  | i => exact host_i_smooth
  | x s => simp only [host_x]; exact Table.sheet.host_smooth s

lemma host_low (R : Region) (x : ℋ (X 4)) :
    ordinary.Sym temperOrder R.host x 1 1 := by
  induction R using split with
  | i =>
    exact ((book.nice.host.low (capture x)).lower order).comp ((capture_fit x).lower le_top)
  | x s => simp only [host_x]; exact Table.sheet.low s x

/-! ### Low matches on the interior tube -/

omit [Table] in
/-- Both the host and the settings are torus extensions of fields
which already match station on the tube. Transfer these estimates to
the extensions using density of tube interior. -/
lemma transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' base : ℋ (X 4 → E)}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) →
      K.g.Sym temperOrder (f - base) x 1 (H.val ^ (-0.55 : ℝ)))
    (hd : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → UCAt temperOrder (f' - f) x)
    (eq : Ev (EqOn f' f (tube 1))) :
    (View.of H (tube 1)).Low temperOrder (-0.03) (f' - base) := by
  apply View.Low.grow _ (show (-0.55 : ℝ) ≤ -0.03 by norm_num)
  refine View.low_of.mpr fun x hx => ?_
  have a := h x hx
  have b : UCAt temperOrder (f' - base) x := by simpa using! (hd x hx).add a.uc
  have c := a.via_thick b (hx.mono fun hx => tube_thick one_pos hx)
    (eq.mono fun e => .of_forall fun _ hy => congrArg₂ (· - ·) (e hy).symm rfl)
  exact ⟨b, fun w hw _ => H_dom.mpr (c.bound w hw)⟩

lemma match_host_i :
    (View.of H (tube 1)).Low temperOrder (-0.03) (Region.interior.host - station.g .inner) :=
  transfer (fun x hx => (book.nice.host.close_tube x hx).lower order)
    (fun x _ => ((host_low _ x).sub ((book.nice.host.low x).lower order)).uc)
    (Ev.all fun hx => host_i hx)

lemma match_aux_i :
    (View.of H (tube 1)).Low temperOrder (-0.03)
      (Region.interior.aux - (station.frozen .inner).a) :=
  transfer (fun x _ => (Table.point.close x).lower le_top)
    (fun x hx => (((aux _).low x).sub (Table.point.a x hx)).uc.lower le_top)
    (Ev.all fun hx => fixture_eq _ hx)

lemma match_host (R : Region) :
    (View.of H (tube 1)).Low temperOrder (-0.03) (R.host - station.g R.rulingSide) := by
  induction R using split with
  | i => exact match_host_i
  | x s => simp only [host_x, rule]; exact Table.sheet.match_host s

/-! ### Actual field and auxiliaries on chambers -/

omit [Table] in
lemma sub [Cur] (R : Region) : R.chamber ⊆ tube 1 := by
  intro x hx
  cases R
  · exact hx.1
  · exact hx.1
  · exact hx

omit [Table] in
lemma actual_x [Cur] (s : Side) : s.region.actual = XPair.actual s := by cases s <;> rfl

lemma actual (R : Region) : Smooth R.actual := by
  induction R using split with
  | i => exact Table.solve.actual
  | x s => simp only [actual_x]; exact Table.sheet.actual_smooth s

lemma match_actual (R : Region) :
    (View.of H R.chamber).Bd (-0.03) (R.actual - station.g R.rulingSide) := by
  induction R using split with
  | i =>
    refine View.bd_of.mpr fun x hx => H_bd.mpr ?_
    exact (View.bd_of.mp Table.solve.close x hx).mono (by linarith only [a_pos])
  | x s =>
    simp only [actual_x, rule]
    exact View.bd_of.mpr fun x hx =>
      View.bd_of.mp (Table.sheet.match_actual s) x (hx.mono fun h => sub _ h)

lemma aux_agree (s : Side) :
    Ev (EqOn s.region.aux (station.frozen s).a s.region.chamber) := by
  obtain ⟨r, hr, clear⟩ := Desk.clearance
  obtain ⟨_, _, marker⟩ := Table.marker.point
  evt [off s, clear, marker] with off clear marker
  intro x hx
  rw [aux_x _ (sub _ hx)]
  refine (off x ?_ _).symm
  rintro rfl h
  have start : 0.5 ≤ startX .inner x := hx.2
  rw [marker.start_annulus, le_div_iff₀ marker.delta_pos] at start
  linarith only [start, marker.delta_pos, (clear x h).1, hr]

lemma aux_near (R : Region) (x : ℋ (X 4)) (hx : Ev (x ∈ R.chamber)) :
    H.Bd (-0.03) (R.aux x - (station.frozen R.rulingSide).a x) := by
  induction R using split with
  | i => exact View.bd_of.mp match_aux_i.bd x (hx.mono fun h => sub _ h)
  | x s =>
    rw [rule]
    refine Scale.Bd.zero.congr ?_
    evt [aux_agree s, hx] with eq hx
    rw [eq hx, sub_self]

omit [Table] in
lemma vanishes {E : Type} [NormedAddCommGroup E] {u : ℋ E}
    (h : H.Bd (-0.03) u) : Cv u 0 :=
  h.cv_of_neg (by norm_num)

/-! ### Tension

Tiny in the interior by Nominal. In the other chambers we have
a direct comparison estimate from Sheet. The common estimate on
host tension is simply local stability. -/

lemma tension_host (R : Region) (x : ℋ (X 4)) (hx : Ev (x ∈ R.chamber)) :
    H.Bd (-0.03)
      (R.frozen.C R.host x - (station.law R.rulingSide).C (station.g R.rulingSide) x) := by
  have tube_x := hx.mono fun h => sub _ h
  have ord : (1 : ℕ∞) ≤ temperOrder := by
    norm_cast
    unfold temperOrder
    have := Table.steps
    price only
  have near := View.low_of.mp (match_host R) x tube_x
  have sm := (host_low R x).uc 1 ord
  have eg := Scale.bd_iff_dom.mpr near.val
  have ed : H.Bd (-0.03) (grad4 R.host x - grad4 (station.g R.rulingSide) x) := by
    refine Scale.bd_iff_dom.mpr (Dom.pi fun i => Dom.congr ?_ (jet1 _ _ tube_x sm i))
    simpa using near.bound [i] ord
  have ea := aux_near R x hx
  have ec := (C_change (f := R.frozen) _ tube_x ((aux R).low x).val
    (vanishes eg) (vanishes ed) (vanishes ea)).2
  exact Scale.bd_iff_dom.mpr (ec.of_ordinary.trans (near.val.prodMk
    ((Scale.bd_iff_dom.mp ed).prodMk (Scale.bd_iff_dom.mp ea))).norm)

omit [Epoch] [Table] in
lemma same {f h : Frozen} (u : TenF) {x : X 4} (eq : f.a x = h.a x) :
    f.C u x = h.C u x := by
  unfold Frozen.C
  rw [eq]

lemma tension_i (x : ℋ (X 4)) (hx : Ev (x ∈ Region.interior.chamber)) :
    H.Bd (-0.03)
      (Region.interior.frozen.C Region.interior.actual x -
        (station.law .inner).C (station.g .inner) x) := by
  have err := View.bd_of.mp Table.solve.c.bd x hx
  have := Table.steps
  refine Scale.Bd.congr (H_bd.mpr (err.mono (by price only))) ?_
  evt [aux_i, Desk.good, hx] with eq h hx
  rw [h.bg.inner_C x (sub _ hx), sub_zero]
  exact (same (h := (station.law .inner).freeze gStar)
    (f := Region.interior.frozen) gStar (eq (sub _ hx))).symm

lemma tension_x (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ s.region.chamber)) :
    H.Bd (-0.03)
      (s.region.frozen.C s.region.actual x - s.region.frozen.C s.region.host x) := by
  have err := View.bd_of.mp (Table.sheet.tension s) x (by cases s <;> exact hx)
  refine err.congr ?_
  evt [hx] with hx
  have e : s.region.frozen.a x = (stationX s).a x := aux_x s (sub _ hx)
  rw [same _ e, same _ e, actual_x, host_x]
  rfl

lemma tension (R : Region) :
    (View.of H R.chamber).Bd (-0.03)
      (R.frozen.C R.actual - (station.law R.rulingSide).C (station.g R.rulingSide)) := by
  refine View.bd_of.mpr fun x hx => ?_
  induction R using split with
  | i => exact tension_i x hx
  | x s =>
    refine ((tension_x s x hx).add (tension_host _ x hx)).congr ?_
    exact Ev.all (sub_add_sub_cancel _ _ _)

/-! ### Robustness

All three entries of the damping tests are close. This avoids any
need for close derivatives of the actual field, which may have
large high-frequency gradients. -/

lemma resilient (R : Region) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (∀ x ∈ R.chamber,
      Resilient R ε R.host x ∧ Resilient R ε R.actual x) := by
  let s := R.rulingSide
  obtain ⟨ε, pos, rob⟩ := robust_station s
  have he := half_pos pos
  refine ⟨_, he, Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_⟩
  have tube_x := hx.mono fun h => sub _ h
  have near := small (vanishes (aux_near R x hx)) he
  have test (u : ℋ TenF) (hu : H.Bd (-0.03) (u x - station.g s x))
      (hc : H.Bd (-0.03) (R.frozen.C u x - (station.law s).C (station.g s) x)) :
      Ev (Resilient R (ε / 2) u x) := by
    evt [tube_x, near, small (vanishes hu) he, small (vanishes hc) he, rob] with h ea eg ec ok
    constructor
    · unfold Frozen.Damped
      rw [norms_eq _ h, norms_grad _ h]
      have le := (half_lt_self pos).le
      exact ok x h _ _ _ (eg.trans le) (ea.trans le) (ec.trans le)
    · rw [norms_eq _ h, norms_grad _ h]
      exact fun _ _ _ dg da dc => ok x h _ _ _ (stitch dg eg) (stitch da ea) (stitch dc ec)
  exact Ev.and
    (test _ (View.bd_of.mp (match_host R).bd x tube_x) (tension_host R x hx))
    (test _ (View.bd_of.mp (match_actual R) x hx) (View.bd_of.mp (tension R) x hx))

theorem build : Climate where
  temper R := {
    toFixtures := fixtures R
    host := host_smooth R
    actual := actual R
    low := host_low R
    match_host := match_host R
    match_actual := match_actual R
    tension := tension R
    resilient := resilient R }
  aux_i := aux_i
  aux_x s := Ev.all fun hx => aux_x s hx
  norms := Ev.all rfl
  host_i := Ev.all fun hx => host_i hx
  host_x s := by simp only [host_x]; exact Table.sheet.host_band s
  actual_x := Table.sheet.band
  overlap := Table.sheet.overlap
  aperture := Table.sheet.aperture

end BreezeProof

-- end internal

/-- Climate estimates hold in a sufficiently advanced epoch. -/
public theorem climate : Usually Climate := /-impl-/
  Usually.mono BreezeProof.Table.usually fun _ => BreezeProof.build

open Cyl in
/-- Interior settings also match the true effective settings of the
station on the tube in low derivatives. -/
public theorem match_aux :
    Usually ((View.of H (tube 1)).Low temperOrder (-0.03)
      (Region.interior.aux - ((station.law .inner).freeze (station.g .inner)).a)) := /-impl-/
  Usually.mono BreezeProof.Table.usually fun _ => BreezeProof.match_aux_i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
