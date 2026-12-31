module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalSolver.HorizontalSolverDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrialLink
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover

/-!
# Admissibility of the horizontal problem

Here we verify the input conditions of the Wake solver for an entire disk
of dials on each compact lane:

1. verify the reference solution;
2. estimate the perturbations due to quiet bed geometry;
3. estimate the remaining inputs.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.HorizontalSolver
open Analysis.AsymptoticField
open scoped FastPack

/-!
## Constructing the canonical references

Thanks to vanishing feed of the origin Engine, the inner block can
quote the core block at y=0 up to and including all sharp pressure
estimates. Outer blocks can quote just the rest area profile at y=1
of the spinning block.

The direct, unmasked solution of any passive studio is therefore as good
a reference as on the populated strips.
-/

section
open Packet ElasticDrive Ride

variable [Scale]

open Template

/-! ## Rest area -/

section Rest

variable [ElasticDrive.Base]

private abbrev center := {z : 𝓡 | ‖z‖ ≤ ‖emissionTimescale‖}

private structure Still (f : Ypk) : Prop where
  base : Packet.Base f
  rate : f.YRate
  flat : Agree (Column center) (dz f) 0

private theorem crop (b) :
    ∃ u, Vert u ∧ u 1 = 1 ∧ (∀ f, Ypk.YRate f → Ypk.YRate (u f)) ∧
      sheet b = u (Base.Yref (side b)) := by
  have cut (r) : Vert (fun f : Ypk => liftY (dipY r f)) := vert_liftY.comp (vert_dipY r)
  cases b with
  | core | spin => exact ⟨_, .id, rfl, fun _ h => h, rfl⟩
  | inner => exact ⟨_, cut 0, by simp, fun _ _ => yrate_liftY _, rfl⟩
  | cap | reserve | outer =>
    exact ⟨_, cut 1, by simp, fun _ _ => yrate_liftY _, rfl⟩

omit [ElasticDrive.Base] in
private theorem Still.baseQ {f} (h : Still f) : BaseQ (liftQ f) := by
  refine ⟨vert_liftQ.base h.base, fun i => TrigonometricField.Rate.of_pd_eq_zero
    (fun _ _ => norm_nonneg _) ?_⟩
  rw [← dq_coeff, dq_liftQ]
  rfl

variable [Challenge] [KPop] [DPop] [BaseLaw]

private theorem still_sheet (b) : Still (sheet b) := by
  obtain ⟨u, h, _, hy, eq⟩ := crop b
  rw [eq]
  let j := side b
  refine ⟨h.base (BaseLaw.Yref_base j), hy _ (BaseLaw.Yref_YRate j), ?_⟩
  rw [← h.dz]
  have k : Agree (Column center) (Base.Yref j) (Base.axisRef j) := by
    intro i x hx hz
    by_cases e : i = 0
    · rw [e]
      exact BaseLaw.Yref_axisRef _ hx
        (lt_of_le_of_lt (show ‖Frame.z x‖ ≤ ‖emissionTimescale‖ from hz) (by tfast))
    rw [(BaseLaw.Yref_base j).sole _ e, (BaseLaw.axisRef_base j).sole _ e]
  have s : ZStable center := fun z hz u hu =>
    um_add hz (hu.trans (by tfast))
  exact h.null ((k.dz s.column).trans (.of_eq (BaseLaw.axisRef_dz j)))

private theorem sheet_value (b) {x} (hx : x ∈ ySlab.dom) :
    sheet b 0 x = ↑(1/2 + AxisymmetricTransport.level b x.2 * sail (Frame.z x)) := by
  have top : liftY (dipY 1 (Base.Yref .spin)) 0 x =
      ↑(1/2 + AxisymmetricTransport.topLevel * sail (Frame.z x)) := by
    rw [liftY_apply _ _ hx, dipY_apply _ _ hx.1 one_mem_yBand,
      BaseLaw.Yref_apply _ (x := (x.1, 1)) ⟨hx.1, one_mem_yBand⟩, nHeight, one_mul]
    rfl
  cases b with
  | core => exact BaseLaw.Yref_apply .core hx
  | spin => exact BaseLaw.Yref_apply .spin hx
  | cap | reserve | outer => exact top
  | inner =>
    rw [sheet, liftY_apply _ _ hx, dipY_apply _ _ hx.1 zero_mem_yBand,
      BaseLaw.Yref_apply _ (x := (x.1, 0)) ⟨hx.1, zero_mem_yBand⟩, nHeight, zero_mul]
    rfl

end Rest

/-! ## Studio kit -/

variable [Challenge] [KPop] [DPop] [ElasticDrive.Base] [BaseLaw]
  [GratingSpectrum] [Vacuum] [Reference] [Solver] [SolverLaw]
  {b : Block} {i : Strip}
  (still : Still (sheet b)) (face : Face (staticY b) (staticP b))
include still face

private theorem solve_passive (h : ¬ AxisymmetricTransport.banked b i) : (studio b i).Good := by
  obtain ⟨u, hu, h1, _, he⟩ := crop b
  have d : Direct false .narrow := fun _ => rfl
  have blank : (basis b i).m₀ = 0 := (congrArg₂ (· + ·)
    (free_passive h) (dose_passive h _)).trans (add_zero _)
  have cz (c : Cost) : (0 : ℝ) • c = 0 := Cost.ext (zero_mul _) (zero_mul _) (zero_mul _)
  have z : Budget (fun _ => 0) (basis b i) :=
    ⟨fun _ => le_rfl, fun _ => zero_le_one,
      fun _ _ => by rw [blank, cz]; exact WOver.zero⟩
  have pre : Ready false .narrow (fun _ => 0) (basis b i) ∧ (basis b i).All IsReal :=
    EquippedProof.preflight (m := (basis b i).m₀) ⟨_, _, hu, h1, he⟩
      face.areaSmall.good face.pressureSmall.good face.area face.pressure
      (blank.symm ▸ CompactSym.zero) (blank.symm ▸ star_zero _) z
  obtain ⟨hy, hr⟩ := pre
  have slow : (basis b i).All Qpkt.YRate :=
    have pr := face.pRate.liftQ
    ⟨Rate.zero, Rate.zero, blank.symm ▸ Rate.zero, still.rate.liftQ, Rate.zero,
      face.aRate.liftQ, (pr.gz qyRateOK).neg, pr.da.neg, Rate.zero⟩
  have ha := vert_liftQ.null face.aShort
  obtain ⟨fz, fa⟩ := EquippedProof.forces face.pShort
  obtain ⟨short, _⟩ := SolverLaw.short d hy ha fz fa
  obtain ⟨reg, _⟩ := SolverLaw.y_rate d hy slow
  exact {
    solution := ⟨_, SolverLaw.good d hy⟩
    real_kit := hr
    real_run := SolverLaw.real d hy hr
    short_u := short.du
    short_v := short.dv
    y_u := reg.du
    y_v := reg.dv }

private theorem canon (bank : ∀ j, (wakeRef j).Good) :
    (studio b i).Canonical where
  toGood := by
    by_cases h : AxisymmetricTransport.banked b i
    · obtain ⟨j, rfl, rfl⟩ := banked h
      rw [studio_eq]
      exact bank j
    exact solve_passive still face h
  Yrate := still.rate.liftQ
  dYrate := face.aRate.liftQ
  short := vert_liftQ.null face.aShort
  flat := by
    change ZeroOnZ _ (dz (liftQ (sheet b)))
    rw [← vert_liftQ.dz]
    exact vert_liftQ.null still.flat

end

/-!
## Bedding estimates

The quiet area is extremely near the studio sheet because both approximate
the cumulative population; thus even the speed derivative of the quiet
area is tiny.

The background density agrees closely with the studio analogue on active
lanes, because of taper and population estimates; on passive lanes it is
tiny, because of absence of assigned population.

Finally the axial velocity is very close to the studio one except far out
in the standalone version.
-/

section
open ElasticDrive Packet Wake

variable [Scale]

private theorem pair {x x' y y' : 𝓒} {r : ℝ}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) :
    ‖x * y - x' * y'‖ ≤ r := by
  apply um_trans (y := x'*y)
  · rw [← sub_mul]; exact um_mul_right hx hy'
  · rw [← mul_sub]; exact um_mul_left hx' hy

private theorem cast_sub {x y : 𝓡} {r} (h : ‖x - y‖ ≤ r) : ‖(x : 𝓒) - y‖ ≤ r := by
  rw [← map_sub, norm_algebraMap']
  exact h

variable [Challenge]

open HarmonicTransfer.Frame (z t)
open AxisymmetricTransport (dust)

private theorem sail_gap {x} (hx : x ∈ qSlab.dom) :
    ‖sail (z x) - sail (z x - x.2 * t x)‖ ≤ ‖P‖⁻¹ := by
  refine (sail_lip ..).trans ?_
  rw [sub_sub_cancel, norm_mul]
  have h := (mul_le_of_le_one_left (norm_nonneg (t x)) (qBand.norm_le hx.2)).trans
    (Time.norm_le hx.1.1.1)
  exact (mul_le_mul_of_nonneg_right h (by tfast)).trans (by tfast)

section Population
variable [KPop] [DPop] [BankPopBounds]

omit [Challenge] in
private theorem n0_one (j q) : ‖n0 j q‖ ≤ 1 :=
  ((BankPopBounds.is_n0 j).norm_le q).trans (by tfast)

private theorem pop_gap (j q) :
    ‖(nLive j q + dust) - n0 j q‖ ≤ ‖P‖⁻¹ := by
  apply um_trans (y := nLive j q)
  · rw [add_sub_cancel_left]
    exact AxisymmetricTransport.norm_dust.trans (by tfast)
  refine (BankPopBounds.nLive_n0 j q).trans ?_
  exact (mul_le_mul_of_nonneg_left ((BankPopBounds.is_nMax j).norm_le q)
    (norm_nonneg _)).trans (by tfast)

variable [AxisymmetricTransport] [Layout] [PadPop] [BedProfile] [BedEst]
  [ElasticDrive.Base] [BaseLaw]

private theorem full_m (j) :
    ‖AxisymmetricTransport.m (block j) .rc - Base.m j‖ ≤ ‖P‖⁻¹ := by
  have bank : AxisymmetricTransport.banked (block j) .rc := by cases j <;> rfl
  rw [((BedEst.base_m (block j) .rc).sub (BaseLaw.m_base j)).sole.norm]
  refine TrigonometricField.norm_le fun x hx => ?_
  have a : AxisymmetricTransport.amplitude (block j) .rc x.1.2 x.2 = nLive j x.2 + dust := by
    cases j <;> rfl
  rw [Pack.sub_apply, TrigonometricField.sub_apply, BedProfile.m_apply _ _ hx, a,
    BaseLaw.m_apply _ hx, map_mul]
  refine pair (cast_sub (pop_gap _ _)) ?_ ?_
    ((norm_at_le ..).trans (BedEst.norm_masked _ _))
  · exact um_trans ((BedProfile.masked_banked bank hx).trans (by tfast))
      (cast_sub (sail_gap hx))
  · rw [norm_algebraMap']
    exact n0_one ..

end Population

variable {w : Width} {b : Block} {i : Strip} {d : Dial}

section

omit [Challenge] in
private theorem sym {f} (h : BaseQ f) : CompactSym w f :=
  (h.macro w).compact h.q

omit [Challenge] in
private theorem small_play {f c} (hf : BaseQ f) (hc : ‖f‖ ≤ c)
    {a : 𝓡} {p k} (ha : ‖a‖ ≤ p) (hk : p * c ≤ k) :
    Bound w k (a • playQ f) :=
  (((sym hf).trainBound (hf.sole.wOver hc)).rsmul a).mono
    ((mul_le_mul_of_nonneg_right ha ((norm_nonneg _).trans hc)).trans hk)

end

section
variable [AxisymmetricTransport] [ElasticDrive.Base]
private structure Bedding (w : Width) (d : Dial) (b : Block) (i : Strip) : Prop where
  drift : Allow w (d.drift b i) radius
  density : Bound w radius (d.density b i)
  warp : Bound w radius (d.warp b i)
  height : Train w (d.height b i)
  dt : Bound w radius (TrigonometricField.dt (d.height b i))
  dz : Bound w radiusZ (TrigonometricField.dz (d.height b i))
  da : Bound w radius (PhysQ.da (d.height b i))
  dq : Bound w radius (PhysQ.dq (d.height b i))

end

variable [KPop] [DPop] [AxisymmetricTransport] [PadPop] [Layout] [BedProfile] [BedEst]

private theorem density [ElasticDrive.Base] [BaseLaw] [BankPopBounds] [BedDustLaw]
    (h : d ∈ Dial.box w) (c : track b i = .compact) :
    Bound w radius (d.density b i) := by
  unfold Dial.density
  have m := BedEst.base_m b i
  split
  next p =>
    obtain ⟨j, rfl, rfl⟩ := banked p
    have e : free (block j) .rc = Base.m j := by cases j <;> rfl
    rw [e]
    exact small_play (m.sub (BaseLaw.m_base j)) (full_m j) h.2.1.1 (by tfast)
  next p =>
    rw [free_passive p, sub_zero]
    exact small_play m (BedDustLaw.thin b i ((sleeping c).mpr p)) h.2.1.2 (by tfast)

/-! ## Compact axial speed -/

section
open Compact

variable [LayoutBounds]

private abbrev axial := Real.exp (-0.31 * Ex.P)

omit [KPop] [DPop] [AxisymmetricTransport] [PadPop] [BedProfile] [BedEst] in
private theorem taper_gap (c : track b i = .compact) (z) {q} (hq : q ∈ qBand.dom) :
    ‖AxisymmetricTransport.rest b i z q - q‖ ≤ axial * range z := by
  have pos := (one_le_range z).trans' zero_le_one
  rw [AxisymmetricTransport.rest, LayoutBounds.compact c q]
  split
  · rw [sub_self, norm_zero]
    exact mul_nonneg (Real.exp_nonneg _) pos
  next hw =>
    by_cases h : Real.exp (0.95 * Ex.P) < ‖z‖
    · have narrow : Challenge.goal = .narrow := by
        cases e : Challenge.goal
        · rfl
        · exact (hw e).elim
      have low := um_sub (qBand.norm_le hq) (by tfast : ‖U‖ ≤ 1)
      rw [Wake.range, ite_eq_left ⟨narrow, h⟩]
      refine le_trans (um_trans (y := U) (r := 1) ?_ ?_) (by tfast)
      · rw [add_sub_cancel_left, norm_mul]
        exact ProductBound.le_one (norm_taper _) (norm_nonneg _) low
      · rwa [norm_sub_rev]
    · rw [taper_eq_one ((not_lt.mp h).trans_lt (by tfast)), one_mul, add_sub_cancel,
        sub_self, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) pos

private theorem speed_gap (c : track b i = .compact) {x} (hx : x ∈ qSlab.dom) :
    ‖(AxisymmetricTransport.u b i - speed) 0 x‖ ≤ axial * range (z x) := by
  rw [Pack.sub_apply, TrigonometricField.sub_apply]
  apply um_trans (y := AxisymmetricTransport.v0 b i 0 x)
  · have k := (norm_at_le (AxisymmetricTransport.u b i - AxisymmetricTransport.v0 b i) 0 x).trans
      (BedEst.norm_u_sub b i)
    exact k.trans ((show _ ≤ axial by tfast).trans (le_mul_of_one_le_right
      (Real.exp_nonneg _) (one_le_range _)))
  rw [BedProfile.v0_apply _ _ hx, speed, Pack.single_apply, ite_eq_left rfl, speedFld_apply hx]
  exact cast_sub (taper_gap c _ hx.2)

private theorem drift
    (h : d ∈ Dial.box w) (c : track b i = .compact) :
    Allow w (d.drift b i) radius := by
  have m := BedEst.base_u b i
  have sole : Sole speed := .single_zero _
  have a : Allow w (playQ (AxisymmetricTransport.u b i - speed)) axial :=
    ((sym m).sub compact_speed).scale fun x hx =>
      (m.sole.sub sole).wAt (speed_gap c hx)
  let f := algebraMap 𝓡 𝓒 d.bed
  rw [Dial.drift, ← IsScalarTower.algebraMap_smul (R := 𝓡) (A := 𝓒)]
  apply (a.smul f).mono
  intro x _
  rw [← mul_assoc]
  have hf : ‖f‖ ≤ span := by simpa [f] using h.2.1.1
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hf (Real.exp_nonneg _)).trans (by tfast))
    (zero_le_one.trans (one_le_range _))

end

variable [ElasticDrive.Base] [BaseLaw]
  [BankPopBounds] [BedDustLaw] [LayoutBounds]

private theorem bounds (h : d ∈ Dial.box w) (c : track b i = .compact) :
    Bedding w d b i := by
  have y := BedEst.base_Y b i
  have diff := y.sub (still_sheet b).baseQ
  have k : ‖AxisymmetricTransport.Y b i - liftQ (sheet b)‖ ≤ Real.exp (-1.9 * Ex.P) := by
    rw [diff.sole.norm]
    refine TrigonometricField.norm_le fun x hx => ?_
    rw [Pack.sub_apply, TrigonometricField.sub_apply, liftQ_apply _ _ hx, sheet_value b hx.1]
    exact BedProfile.Y_approx _ _ hx
  have hd := h.2.1.1
  refine ⟨drift h c, density h c, small_play diff k hd (by tfast), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Dial.height, ← IsScalarTower.algebraMap_smul (R := 𝓡) (A := 𝓒)]
    exact (sym y).train.smul _
  · rw [Dial.height, ContinuousLinearMap.map_smul_of_tower, ← playQ_dt]
    exact small_play y.dt (BedEst.norm_dt_Y b i) hd (by tfast)
  · rw [Dial.height, ContinuousLinearMap.map_smul_of_tower, ← playQ_dz]
    exact small_play y.dz (BedEst.norm_dz_Y b i) hd (by tfast)
  · rw [Dial.height, ContinuousLinearMap.map_smul_of_tower, ← playQ_da, y.sole.da_eq,
      ContinuousLinearMap.map_zero, smul_zero]
    exact TrainBound.zero.mono (Real.exp_nonneg _)
  · have hdq := diff.dq_bound.trans
      (mul_le_mul_of_nonneg_left k (norm_nonneg _))
    rw [ContinuousLinearMap.map_sub, dq_liftQ, sub_zero] at hdq
    have com : playQ (dq (AxisymmetricTransport.Y b i)) =
      PhysQ.dq (playQ (AxisymmetricTransport.Y b i)) :=
      Ride.Kit.play_Grid_dq _
    rw [Dial.height, ContinuousLinearMap.map_smul_of_tower, ← com]
    exact small_play y.dq hdq hd (by tfast)

end

/-!
## Smallness of the load perturbation

After the Bedding estimates this remains to price:
* grating injection, using its known compilation and accuracy of bed
  correction;
* area and pressure changes on this curtain;
* direct amendments.
-/

section

open Packet Dial ElasticDrive

variable [Scale] {w : Width} {d : Dial}

/-! ## Grating corrections -/

private structure Spray (w : Width) (f : Qpkt) (k : ℝ) : Prop where
  compact : CompactSym w f
  size : WOver f pWeight Set.univ (.const k)
  short (x) (hx : x ∈ qSlab.dom) : ‖emissionTimescale‖ < ‖Frame.z x‖ → ∀ i, f i x = 0

private theorem Spray.fresh [Challenge]
    {f} (h : Spray w f freshCost) :
    TrainScale w (playQ f) pWeight (fun x => freshCost / Wake.range (Frame.z x)) := by
  refine h.compact.scale fun x hx => ?_
  by_cases hz : ‖emissionTimescale‖ < ‖Frame.z x‖
  · intro i
    rw [h.short x hx hz, norm_zero, Cost.eval_const]
    exact mul_nonneg ((pWeight x).nonneg_eval i)
      (div_nonneg (Real.exp_nonneg _) (zero_le_one.trans (Wake.one_le_range _)))
  have far : ‖Frame.z x‖ ≤ Real.exp (0.95 * Ex.P) := (not_lt.mp hz).trans (by tfast)
  rw [Wake.range, ite_eq_right (mt And.right far.not_gt), div_one]
  exact h.size x hx trivial

private theorem Spray.mono {f k l} (h : Spray w f k) (e : k ≤ l) : Spray w f l :=
  ⟨h.compact, h.size.mono ⟨e, e, e⟩, h.short⟩

section Sprays

private theorem Spray.zero {k} (hk : 0 ≤ k) : Spray w 0 k :=
  ⟨.zero, WOver.zero.mono (Cost.const_nonneg hk), fun _ _ _ _ => rfl⟩

private theorem Spray.add {f g k} (h : Spray w f k) (s : Spray w g k) : Spray w (f+g) k :=
  ⟨h.compact.add s.compact, h.size.add_same s.size, fun x hx hz i => by
    rw [Pack.add_apply, TrigonometricField.add_apply, h.short x hx hz, s.short x hx hz, add_zero]⟩

private theorem Spray.smul {f k} (h : Spray w f k) {c : 𝓡} {p} (hc : ‖c‖ ≤ p) :
    Spray w (c • f) (p*k) :=
  ⟨h.compact.rsmul c, h.size.smul_bound hc, fun x hx hz i => by
    rw [Pack.smul_apply, TrigonometricField.smul_apply, h.short x hx hz, smul_zero]⟩

variable [GratingSpectrum] [GrateGood]

private theorem spray (b i) {g k} (shape : Grating w g)
    (hk : 0 ≤ k) (size : WOver g tWeight Set.univ (.const k)) :
    Spray w (dose b i g) (‖B‖ * k) := by
  have h := (GrateGood.compile shape.toGrateShape).inject
  unfold dose
  split
  · exact ⟨h.compact, h.size size, fun x hx hz j =>
      not_ne_iff.mp (mt (h.width j x hx) hz.not_ge)⟩
  · exact .zero (mul_nonneg (norm_nonneg _) hk)

variable [AxisymmetricTransport] [Birth] [BirthLaw] [Reference]

private theorem spritz (b i) (hg : Grating w origin.gr)
    (h : d ∈ Dial.box w) : Spray w (d.doseCorrection b i) Wake.radius := by
  have g : Grating w d.data := hg.add h.1.shape
  have k : Spray w (d.birthCorrection b i) (Real.exp (-0.99 * Ex.P) * 1) := by
    unfold birthCorrection
    split
    · have a := BirthLaw.inject g.toGrateShape
      have c := (GrateGood.compile g.toGrateShape).inject
      refine ⟨a.compact.sub c.compact, BirthLaw.close g.toGrateShape g.over_one, ?_⟩
      intro x hx hz j
      rw [Pack.sub_apply, TrigonometricField.sub_apply, not_ne_iff.mp (mt (a.width j x hx) hz.not_ge),
        not_ne_iff.mp (mt (c.width j x hx) hz.not_ge), sub_self]
    · exact .zero (by tfast)
  have s := spray b i h.1.shape (Real.exp_nonneg _) h.1.gr.2
  exact (s.mono (by show _ ≤ Wake.radius; tfast)).add
    ((k.smul h.2.1.1).mono (by tfast))

private theorem spray_fresh [Challenge] (b i) (hg : Grating w origin.gr)
    (h : d ∈ Dial.box w) :
    TrainScale w (d.fresh b i) pWeight (fun x => freshCost / Wake.range (Frame.z x)) := by
  have s := spray b i hg zero_le_one hg.over_one
  exact ((s.mono (by show _ ≤ freshCost; tfast)).add
    ((spritz b i hg h).mono (by tfast))).fresh

end Sprays

private abbrev Line (w : Width) (f : PhysQ) (k : ℝ) :=
  Wake.Bound w k f ∧ TrigonometricField.Silent f

private theorem airy {f : Ypk} {k} (p : Pale w f k) (sil : Silent f) :
    Line w (playQ (liftQ f)) k := by
  refine ⟨?_, (vert_liftQ.silent sil).playQ⟩
  rw [playQ_liftQ]
  exact p.macro.trainLift p.bound

private structure Air (w : Width) (d : Dial) : Prop where
  y : Line w d.dy Wake.radius
  z : Line w d.z Wake.radius
  a : Line w d.a Wake.radius
  m : Line w (d.gas • d.marks.fm) Wake.radius

private theorem pale {f : Ypk} (h : Close w f) : Pale w f tolerance :=
  ⟨h.2, h.1.macro, h.1.real⟩

private theorem air (h : d ∈ Dial.box w) : Air w d := by
  obtain ⟨s, hs, e⟩ := h.2.2
  change padSize • s = d.marks at e
  have boost {f k} (hf : TrackFit w .compact f k) := hf.trainBound.rsmul padSize
  have y := airy (pale h.1.dY) h.1.dY.1.silent
  have p := pale h.1.p
  have z := airy p.gz h.1.p.1.silent.gz
  have a := airy p.da h.1.p.1.silent.da
  have ps := hs.sil_p.smul padSize
  exact {
    y := by
      rw [Dial.dy, ← e]
      exact ⟨(y.1.add (boost hs.Y)).mono (by tfast), y.2.add (hs.sil_Y.smul _)⟩
    z := by
      rw [Dial.z, ← vert_liftQ.gz, ← e]
      exact ⟨(z.1.neg.add ((boost hs.fz).sub (boost hs.p).dz)).mono (by tfast),
        z.2.neg.add ((hs.sil_z.smul _).sub (ps.pd _))⟩
    a := by
      rw [Dial.a, ← vert_liftQ.da, ← e]
      exact ⟨(a.1.neg.add ((boost hs.fa).sub (boost hs.p).da)).mono (by tfast),
        a.2.neg.add ((hs.sil_a.smul _).sub (ps.pd _))⟩
    m := by
      rw [← e]
      exact ⟨((boost hs.fm).rsmul d.gas).mono
        ((mul_le_mul_of_nonneg_right h.2.1.2 (boost hs.fm).nonneg).trans (by tfast)),
        (hs.sil_m.smul _).smul _⟩ }

variable [AxisymmetricTransport] [ElasticDrive.Base]
  [Vacuum] [GratingSpectrum] [Reference] [Birth] [Challenge]
    [Ride.Solver] [GrateGood] [BirthLaw]

private theorem near {b i} (hg : Grating w origin.gr) (r : (studio b i).Good)
    (h : d ∈ Dial.box w) (k : Bedding w d b i) :
    Wake.Near w (studio b i) (d.load b i) := by
  have p := air h
  have f := r.near w
  have g := spritz b i hg h
  exact {
    dY := f.dY.add p.y.2
    fz := f.fz.add p.z.2
    fa := f.fa.add p.a.2
    fm := f.fm.add p.m.2
    change := by
      change Wake.Small w ((studio b i).x + _ - _)
      rw [add_sub_cancel_left]
      exact {
        b := k.drift
        v := TrainBound.zero.mono (Real.exp_nonneg _)
        m := k.density.add_same (g.compact.trainBound g.size)
        Y := k.warp
        Z := k.height
        Zt := k.dt
        Zz := k.dz
        Za := k.da
        Zq := ((Wake.Facts.damp w).mul k.dq).mono (by tfast)
        dY := p.y.1
        fz := p.z.1
        fa := p.a.1
        fm := p.m.1 } }

end

section
open ElasticDrive Ride

public theorem loading :
    WStep (ReferenceLaw ActiveCore BoreLaw ElasticLaw SolverLaw BaseLaw
      BedEst BedProfile BankPopBounds BedDustLaw LayoutBounds
      GrateGood BirthLaw Admission)
      (: Loading) := by
  filter_upwards
  intros
  have hg (w) : Grating w origin.gr := (Admission.ok w .core).gr
  have canonical (b i) : (studio b i).Canonical :=
    canon (still_sheet b) (Template.curtain b) Admission.ref
  exact ⟨canonical, fun h c => near (hg _) (canonical _ _).toGood h (bounds h c),
    fun h => spray_fresh _ _ (hg _) h⟩

end

end HarmonicTransfer.HorizontalSolver

end

end OAI.MathematicalPhysics.NavierStokes
