module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Growth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketMemory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Low memory propagation

The aligned dynamics induces continuous periodic linear frame coefficients. The
system closes on the low projection by triangularity, with a growth bound for the
propagator (from the same triangular frame-matrix theory). Proof in two stages:

1. `Gear.ofFull`: coefficient and belt bounds suffice to build `Gear` (including
   longer-time consequences for free).
2. `Supply.propagation` (in `Axle`) gets that input from geometry. Coefficients
   are smooth functions of frame data and metric tapes with compactness control;
   growth is `FrameMatrix.growth_low`.

Public results at the end: `gears`, `frameError_eq` and `frameError_reg`.

We also develop internal lemmas about the short integrals (`sendTorque`), used
along with the above in other results on memory. Taper and Tension thus use
`import all` on this file, sharing internal declarations and imports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic

-- begin internal

section
open scoped Price
open scoped Accelerate FastAdditive

section
open Source ER

/-! ## Propagation consequences -/

lemma contCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} (h : Continuous A) (s t : ℝ) : Ode.Coeff A s t :=
  fun _ _ => (contDiff_zero.mpr h).contDiffAt

variable [Epoch]

/-- First properties of the frame coefficients, before the longer-time consequences. -/
structure FullGear [Cur] (C : ℝ) : Prop where
  one : 1 ≤ C
  wind_reg : Continuous winder
  wind_periodic : Function.Periodic winder Δ
  wind_bound (t : ℝ) : ‖winder t‖ ≤ C
  reg : Continuous gear
  periodic : Function.Periodic gear Δ
  matrix (t : ℝ) : ∃ P, FrameMatrix rates P (gear t)
  bound (t : ℝ) : ‖gear t‖ ≤ C
  belt_bound (s t : ℝ) : ‖belt s t‖ ≤ C * Real.exp (2 * κ * |t - s|)

namespace FullGear

variable [Cur] {C : ℝ} (h : FullGear C)
include h

omit h [Cur] in
lemma proj_inj (x : Low cfg) : projectL (injectLowL x) = x := project_inject _

lemma intertwine (t : ℝ) (x : Frame cfg) : projectL (gear t x) = lowGear t (projectL x) := by
  change _ = projectL (gear t (injectLowL (projectL x)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply (h.matrix t).choose_spec.low
  change projectL _ = 0
  rw [map_sub, proj_inj, sub_self]

lemma lowReg : Continuous lowGear :=
  continuous_const.clm_comp (h.reg.clm_comp continuous_const)

lemma belt_shift (i : ℤ) (s t : ℝ) : belt (s + mark i) (t + mark i) = belt s t := by
  refine ContinuousLinearMap.ext fun x => ?_
  have e := (contCoeff h.lowReg s t).eq_prop_apply
    (f := fun t => Ode.prop lowGear (s + mark i) (t + mark i) x) fun r _ => by
      have P : lowGear (r + mark i) = lowGear r := by
        unfold lowGear mark; rw [h.periodic.int_mul i r]
      apply HasDerivAt.hasDerivWithinAt
      rw [← P]
      exact ((contCoeff h.lowReg _ _).hasDerivAt_apply x).comp_add_const r (mark i)
  rw [Ode.prop_self, ContinuousLinearMap.id_apply] at e
  exact e

lemma coord (i j : ℤ) (x : FVec) :
    (carry (j - i) x).low = belt (earlyTime i) (earlyTime j) x.low := by
  have e := h.belt_shift i (earlyTime 0) (earlyTime (j - i))
  simp only [earlyTime, mark_zero, add_zero, mark_sub, add_assoc, sub_add_cancel] at e
  rw [earlyTime, earlyTime, e]
  change belt (earlyTime 0) (earlyTime (j - i)) x.low = _
  simp only [earlyTime, mark_zero, add_zero, mark_sub]

lemma carry_add (i j : ℤ) (x : FVec) : carry (i + j) x = carry i (carry j x) := by
  refine FVec.coords.injective (Prod.ext ?_ rfl)
  have he := h.coord j (i+j) (carry j x)
  rw [add_sub_cancel_right] at he
  change (carry (i+j) x).low = (carry i _).low
  rw [he]
  exact (DFunLike.congr_fun ((contCoeff h.lowReg (earlyTime 0) _).prop_trans
    (contCoeff h.lowReg (earlyTime j) (earlyTime (i+j)))) x.low).symm

omit h [Cur] in
lemma extend_bound (A : Low cfg →L[ℝ] Low cfg) {b : ℝ}
    (hb : ‖A‖ ≤ b) (hb1 : 1 ≤ b) : ‖FVec.extend A‖ ≤ b := by
  have h0 := le_trans zero_le_one hb1
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_
  have hx : ‖x.low‖ ≤ ‖x‖ := max_le
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (.phase i))
    (norm_le_pi_norm x .spin)
  have hy : ‖A x.low‖ ≤ b * ‖x‖ :=
    (A.le_opNorm _).trans (mul_le_mul hb hx (norm_nonneg _) h0)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))).mpr ?_
  rintro (i | _ | _)
  · exact (norm_le_pi_norm (A x.low).1 i).trans ((le_max_left _ _).trans hy)
  · exact (le_max_right _ _).trans hy
  · exact (norm_le_pi_norm x .scalar).trans (le_mul_of_one_le_left (norm_nonneg x) hb1)

lemma carry_bound (i : ℤ) : ‖carry i‖ ≤ C * Real.exp (2 * κ * |mark i|) := by
  apply extend_bound
  · have d : earlyTime i - earlyTime 0 = mark i := by simp [earlyTime]
    exact d ▸ h.belt_bound _ _
  · exact one_le_mul_of_one_le_of_one_le h.one
      (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) κ_pos.le) (abs_nonneg _)))

lemma carry_batch [Ladder]
    (hc : C * Real.exp (2*κ*(100*Δ)) ≤ K.val ^ (0.0005 : ℝ))
    (i : ℤ) (hi : |i| ≤ 100 * B) : ‖carry i‖ ≤ K.val ^ (0.001 : ℝ) := by
  have hm : |mark i| ≤ 100*(DB*Real.log K.val + Δ) := by
    rw [mark, abs_mul, abs_of_pos Δ_pos]
    have h1 : |(i : ℝ)| ≤ 100 * B := by exact_mod_cast hi
    refine (mul_le_mul_of_nonneg_right h1 Δ_pos.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left T_bounds.2.le (by norm_num)
  have hk := (h.carry_bound i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) κ_pos.le))) (zero_le_one.trans h.one))
  rw [show 2*κ*(100*(DB*Real.log K.val + Δ)) = 2*κ*(100*Δ) + Real.log K.val*(200*κ*DB)
        by ring,
      Real.exp_add, ← Real.rpow_def_of_pos K.pos, ← mul_assoc] at hk
  refine hk.trans ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg K.pos.le _)).trans ?_)
  rw [← Real.rpow_add K.pos]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only)

end FullGear

lemma Gear.ofFull [Ladder] {C : ℝ} (h : Ev (FullGear C)) : Ev (Gear C) := by
  evt [h, K.large_rpow (by norm_num : (0 : ℝ) < 0.0005) (C * Real.exp (2*κ*(100*Δ)))] with h hc
  refine { h with
    intertwine := h.intertwine
    lowReg := h.lowReg
    belt_shift := h.belt_shift
    carry_coord := h.coord
    carry_zero := ?_
    carry_add := h.carry_add
    carry_bound := h.carry_bound
    carry_batch := h.carry_batch hc }
  intro x
  unfold carry belt
  rw [Ode.prop_self]
  exact FVec.mk_low x

namespace Axle

/-! ## Getting the coefficients from geometry -/

abbrev Reel := Tape (Fin 4) (Ten ℝ) (cfg.N+2)

/-- Geometry inputs for computing the coefficients: metric tape, frame and frame velocity.
We call them a "case"; `Good` for regular inputs; `packet` for actual host data. -/
abbrev Case := Reel × Frame cfg × Frame cfg

def decode {k : ℕ} (h : k ≤ cfg.N+2) : Reel →L[ℝ] Tape (Fin 4) (Mat 4) k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b i => unpack (b ⟨i.1, i.2.trans h⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def Good (p : Case) : Prop :=
  p.2.1.Valid ∧ Temporal (unpack p.1.value)

def gearFn (p : Case) :=
  coeffTape (decode le_rfl p.1) rates p.2.1

def windFn (p : Case) :=
  projectL.comp (fderiv ℝ (fun b => frameError b p.2.1 p.2.2) p.1)

lemma decode_eq {g : TenF} {x : X 4} (hg : CAt (↑(cfg.N+2)) g x) {k : ℕ} (hk : k ≤ cfg.N+2) :
    decode hk (tape (cfg.N+2) g x) = tape k (tensor g) x :=
  (tape_clm unpackCLM (hg.lower (Nat.cast_le.mpr hk))).symm

lemma gearFn_reg {p : Case} (h : Good p) : CAt ⊤ gearFn p := by
  let hi : CAt ⊤ id p := contDiffAt_id
  exact ContDiffAt.comp p (smooth_coeffTape h.1 (b := decode le_rfl p.1) h.2 rates)
    ((CAt.clm hi.fst (decode le_rfl)).prodMk ((CAt.const rates).prodMk hi.snd.fst))

lemma err_reg {p : Case} (h : Good p) :
    CAt ⊤ (fun p : Case => frameError p.1 p.2.1 p.2.2) p := by
  let d := decode (Nat.le_succ (cfg.N+1))
  let hi : CAt ⊤ id p := contDiffAt_id
  have h0 := ContDiffAt.comp p (smooth_frameVelTape h.1 (b := d p.1) h.2 rates)
    ((CAt.clm hi.fst d).prodMk ((CAt.const rates).prodMk hi.snd.fst))
  exact ContDiffAt.comp p (h.1.smooth_frameAction _) (hi.snd.fst.prodMk (h0.sub hi.snd.snd))

lemma windFn_reg {p : Case} (h : Good p) : CAt ⊤ windFn p := by
  let hi : CAt ⊤ id (p, p.1) := contDiffAt_id
  have hf : CAt ⊤ (Function.uncurry fun p : Case => fun b =>
      frameError b p.2.1 p.2.2) (p, p.1) :=
    ContDiffAt.comp (p, p.1) (f := fun q => (q.2, q.1.2))
      (err_reg (p := p) h) (hi.snd.prodMk hi.fst.snd)
  have d := hf.fderiv (g := Prod.fst) (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) contDiffAt_id.fst (by simp)
  have r := ContDiffAt.clm_comp (CAt.const projectL) d
  exact r

omit [Epoch] in
lemma temporal {k : ℕ∞} {g : TenF} {x : X 4} (hg : CAt k g x)
    (ht : Temporal (tensor g x)) : TemporalAt k (tensor g) x :=
  TemporalAt.of_symm (hg.clm unpackCLM) ht (.of_forall fun _ i j => unpack_swap _ i j)

def packet [Cur] (t : ℝ) : Case :=
  (tape (cfg.N+2) gHost (axle t), uframe t, deriv uframe t)

/-- Internal facts from geometry (regularity, periodicity, frame alignment). -/
structure Basic [Cur] : Prop where
  pose (t : ℝ) : (uframe t).Valid
  ph : Cyl.Periodic gHost Δ
  pp : Function.Periodic uframe Δ
  temp (t : ℝ) : Temporal (tensor gHost (axle t))
  rh (x : X 4) : CAt (↑(cfg.N+2)) gHost x
  rp (t : ℝ) : CAt 1 uframe t
  run (t : ℝ) : HasDerivAt uframe (frameVel (tensor gHost) rates t (uframe t)) t
  large : 2 ≤ cfg.N

namespace Basic
open StableAttractors.Extensions

variable [Cur] (h : Basic)
include h

lemma tempAt (t : ℝ) : TemporalAt (cfg.N+2) (tensor gHost) (axle t) := by
  simpa only [Nat.cast_add, Nat.cast_ofNat] using temporal (h.rh _) (h.temp t)

lemma gear_eq (t : ℝ) : gear t = gearFn (packet t) := by
  rw [gear, Frame.coeff_eq (h.pose t) _ (h.tempAt t), ← decode_eq (h.rh ((uframe t).1.event t)) le_rfl]
  rfl

lemma good (t : ℝ) : Good (packet t) :=
  ⟨h.pose t, h.temp t⟩

lemma axle_cont : Continuous axle := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact continuousAt_id.xcons (((h.pose t).smooth_fwd Cyl.focus).continuousAt.comp
    (f := fun u => ((uframe u).1, Cyl.focus))
    ((h.rp t).continuousAt.fst.prodMk_nhds continuousAt_const))

omit h in
lemma axle_shift {d : ℝ} (h : Function.Periodic uframe d) (t : ℝ) :
    axle (t+d) = axle t + X.cons d 0 := by
  simp only [axle, h t, Pose.event, ← X.cons_add, add_zero]

lemma packet_shift (t : ℝ) : packet (t+Δ) = packet t := by
  rw [packet, axle_shift h.pp]
  exact Prod.ext (funext fun i => Function.Periodic.pds h.ph i.1 _) (Prod.ext (h.pp t) (h.pp.pd () t))

lemma cont : Continuous packet := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hg := (h.rh (axle t)).tape (l := 0) _ (zero_add _).le
  have hd := ((h.rp t).pd (l := 0) () (by simp)).continuousAt
  exact (hg.continuousAt.comp h.axle_cont.continuousAt).prodMk ((h.rp t).continuousAt.prodMk hd)

end Basic

/-- Inputs from the uncut book and rate choice. Feeds `Basic` as well as
the compactness and growth arguments determining standard constants. -/
structure Supply : Prop where
  host : UncutBook tuned
  tapes : TapeBook tuned
  enough : cfg.N + 2 ≤ kHost
  growth : Source.Good cfg rates
  large : 2 ≤ cfg.N
  k_eq : rates.κ = κ

namespace Supply

variable (s : Supply)
include s

lemma basic : Ev Basic := by
  have m := s.host.raw.maps
  have g := s.host.raw.host
  have hn := s.enough
  obtain ⟨_, ht⟩ := g.regular
  have h1 : Ev (∀ x, CAt (↑(cfg.N+2)) gHost x) :=
    Ev.forall_iff.mpr fun x => (g.low x).uc _ (by exact_mod_cast hn)
  have h2 : Ev (∀ t, CAt 1 uframe t) :=
    Ev.forall_iff.mpr fun t => (m.low t).uc 1 (by exact_mod_cast show 1 ≤ kHost by omega)
  evt [m.valid, g.periodic, m.periodic, ht, h1, h2, s.tapes.part.host_tracks.frame] with
    hp gp fp ht h1 h2 run
  exact ⟨hp, gp, fp, fun _ => (ht _).1.temporal, h1, h2, run, s.large⟩

/-- At every time the inputs accumulate on a regular case. -/
lemma cv (t : ℋ ℝ) : ∃ p, Good p ∧ Cv (packet t) p := by
  have hn := s.enough
  have h0 (i : TapeIdx (Fin 4) (cfg.N+2)) : ∃ b, Cv ((packet t).1 i) b :=
    ((s.host.raw.host.low (axle t)).bound_one i.1 (Nat.cast_le.mpr (i.2.trans hn))).exists_cv
  choose b hb using h0
  have cb : Cv (packet t).1 b := tendsto_pi_nhds.mpr hb
  obtain ⟨S, hS, v, hv⟩ := s.tapes.part.frame_compact
  obtain ⟨z, hz, cz⟩ := exists_cv_mem hS (x := uframe t) (hv.mono fun h => h t)
  have h1 : ordinary.Dom (deriv uframe t) 1 :=
    (s.host.raw.maps.low t).bound_one [()] (Nat.cast_le.mpr (show 1 ≤ kHost by omega))
  obtain ⟨w, cw⟩ := h1.exists_cv
  refine ⟨(b, z, w), ⟨v z hz, ?_⟩, cb.prodMk_nhds (cz.prodMk_nhds cw)⟩
  have ct := (hb ⟨[], Nat.zero_le _⟩).post unpackCLM.continuous.continuousAt
  obtain ⟨C, hC⟩ := s.host.raw.host.regular
  apply (ct.mem_closed (isCompact_temporal 3 C).isClosed ?_).1
  evt [hC] with h
  refine ⟨(h (axle t)).1.temporal, le_trans ?_ (h (axle t)).2⟩
  change temporalSize (tensor (gHostOn tuned) (axle t)) ≤ _
  unfold Ray.size
  price only

/-- So a continuous function (at regular cases) is bounded by a standard constant. -/
lemma uniform {E : Type} [SeminormedAddCommGroup E] (f : Case → E)
    (hf : ∀ p, Good p → ContinuousAt f p) :
    ∃ C, Ev (∀ t, ‖f (packet t)‖ ≤ C) := by
  obtain ⟨C, _, bound⟩ := Gauge.Dom.uniform_ordinary_one (p := fun _ => True)
    (x := fun t => f (packet t)) (fun t _ => by
      obtain ⟨p, v, c⟩ := s.cv t
      exact (c.post (hf p v)).dom)
  exact ⟨C, bound.mono fun b t => b t trivial⟩

omit s in
lemma wind_eq [Cur] (t : ℝ) : winder t = windFn (packet t) := rfl

lemma propagation [Ladder] : ∃ C, Ev (Gear C) := by
  obtain ⟨C, g⟩ := s.uniform gearFn fun _ h => (gearFn_reg h).continuousAt
  obtain ⟨D, w⟩ := s.uniform windFn fun _ h => (windFn_reg h).continuousAt
  refine ⟨max (max 1 D) (max C (growthCost cfg C κ)), Gear.ofFull ?_⟩
  evt [s.basic, g, w] with h g w
  replace g : ∀ t, ‖gear t‖ ≤ C := by simpa only [h.gear_eq] using g
  have cg : Continuous gear := by
    rw [funext h.gear_eq]
    exact continuous_iff_continuousAt.mpr fun t =>
      (gearFn_reg (h.good t)).continuousAt.comp h.cont.continuousAt
  have cw : Continuous (fun t => windFn (packet t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (windFn_reg (h.good t)).continuousAt.comp h.cont.continuousAt
  -- Frame alignment gives triangular structure.
  have m (t : ℝ) : ∃ P, FrameMatrix rates P (gear t) :=
    ⟨_, (Frame.aligned (h.pose t) rates (h.tempAt t)).matrix s.large⟩
  refine {
    one := le_max_of_le_left (le_max_left ..)
    wind_reg := by rw [funext wind_eq]; exact cw
    wind_periodic := fun t => by rw [wind_eq, wind_eq, h.packet_shift]
    wind_bound := fun t => by
      rw [wind_eq]; exact (w t).trans (le_max_of_le_left (le_max_right ..))
    reg := cg
    periodic := fun t => by rw [h.gear_eq, h.gear_eq, h.packet_shift]
    matrix := m
    bound := fun t => (g t).trans (le_max_of_le_right (le_max_left ..))
    belt_bound := fun u t => ?_ }
  -- Apply the triangular system growth estimate.
  have r := FrameMatrix.growth_low (A := gear) (s := u) (t := t)
    (contCoeff cg _ _) (fun r _ => m r) s.growth
    (fun r _ => g r) κ_pos s.k_eq.symm.le
  rw [s.k_eq] at r
  exact r.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right ..)) (Real.exp_pos _).le)

end Supply
end Axle

end

open Axle

theorem supply : Usually Supply := by
  generic e =>
    have : Ladder := demand% ladder
    have t : Ev (‖tuned‖ ≤ 1) := Ev.all tuned_norm
    have u : UncutBook tuned := (demand% uncutBook) tuned t
    have n : cfg.N + 2 ≤ kHost := by
      change Epoch.num alpha_stage + 2 ≤ 30 * root / 100
      rw [Nat.le_div_iff_mul_le (by decide)]
      price only
    refine ⟨u, (demand% tapeBook) tuned t, n, ?_, ?_, demand% rates_κ⟩
    · exact demand% rates_good
    · change 2 ≤ Epoch.num alpha_stage
      price only

namespace Axle

/-! ## Short integrals -/

open Source ER Set MeasureTheory

variable [Epoch]

def stretch [Cur] (i : ℤ) :=
  Set.Icc (earlyTime (i-1)) (earlyTime i)

def rent (C : ℝ) :=
  C * Real.exp (2 * κ * Δ)

section
variable [Cur]

lemma span (i : ℤ) : earlyTime i - earlyTime (i-1) = Δ := by
  simp only [earlyTime, mark_sub]
  simp only [mark, Int.cast_one, one_mul]
  abel

lemma oriented (i : ℤ) : earlyTime (i-1) ≤ earlyTime i :=
  sub_nonneg.mp (by rw [span]; exact Δ_pos.le)

lemma unoriented (i : ℤ) : Set.uIcc (earlyTime (i-1)) (earlyTime i) = stretch i :=
  Set.uIcc_of_le (oriented i)

lemma send_congr {i : ℤ} {f g : ℝ → Low cfg}
    (h : Set.EqOn f g (stretch i)) :
    sendTorque f i = sendTorque g i :=
  intervalIntegral.integral_congr (by
    rw [unoriented]
    exact fun t ht => congrArg _ (h ht))

variable {C : ℝ} (G : Gear C)
include G

lemma rent_pos : 0 < rent C :=
  mul_pos (zero_lt_one.trans_le G.one) (Real.exp_pos _)

lemma rent_carry : ‖carry 1‖ ≤ rent C := by
  simpa only [rent, mark, Int.cast_one, one_mul, abs_of_pos Δ_pos] using G.carry_bound 1

lemma rent_belt {i : ℤ} {t : ℝ} (ht : t ∈ stretch i) :
    ‖belt t (earlyTime i)‖ ≤ rent C := by
  have ht' : |earlyTime i - t| ≤ Δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← span i]
    exact sub_le_sub_left ht.1 _
  exact (G.belt_bound ..).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht'
      (mul_nonneg (by norm_num) κ_pos.le))) (zero_le_one.trans G.one))

variable {i : ℤ} {f g : ℝ → Low cfg}

lemma torque_ii (h : ContinuousOn f (stretch i)) :
    IntervalIntegrable (fun t => belt t (earlyTime i) (f t))
      volume (earlyTime (i-1)) (earlyTime i) := by
  rw [← unoriented] at h
  exact ((contCoeff G.lowReg _ _).continuousOn_prop_left.clm_apply h).intervalIntegrable

lemma send_add (hf : ContinuousOn f (stretch i)) (hg : ContinuousOn g (stretch i)) :
    sendTorque (fun t => f t + g t) i = sendTorque f i + sendTorque g i := by
  simp only [sendTorque, map_add]
  exact intervalIntegral.integral_add (torque_ii G hf) (torque_ii G hg)

lemma send_sub (hf : ContinuousOn f (stretch i)) (hg : ContinuousOn g (stretch i)) :
    sendTorque (fun t => f t - g t) i = sendTorque f i - sendTorque g i := by
  simp only [sendTorque, map_sub]
  exact intervalIntegral.integral_sub (torque_ii G hf) (torque_ii G hg)

omit G in
lemma send_smul (a : ℝ) :
    sendTorque (fun t => a • f t) i = a • sendTorque f i := by
  simp only [sendTorque, map_smul]
  exact intervalIntegral.integral_smul ..

lemma torque_cont (axb : Continuous axle) {h : TenF} {i : ℤ}
    (reg : ∀ t ∈ stretch i, CAt (↑(cfg.N+2)) h (axle t)) :
    ContinuousOn (torque h) (stretch i) := by
  intro t ht
  have hr := (reg t ht).tape (l := 0) (cfg.N+2) (zero_add _).le
  exact (G.wind_reg.continuousAt.clm_apply
    (hr.continuousAt.comp axb.continuousAt)).continuousWithinAt

end

lemma send_dom {C : ℝ} (G : Ev (Gear C)) {i : ℋ ℤ} {w : ℋ ℝ}
    {f : ℋ (ℝ → Low cfg)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ stretch i) → K.g.Dom (f t) w) :
    K.g.Dom (sendTorque f i) w := by
  unfold sendTorque
  refine (Gauge.Dom.intervalIntegral (r := w) ?_).trans ?_
  · intro t ht
    simp only [unoriented] at ht
    refine ((h t ht).norm.const_mul (rent C)).mono_left ?_
    evt [G, ht]
    exact ((belt ..).le_of_opNorm_le (rent_belt G ht) _).trans (le_abs_self _)
  · simp only [span]
    exact Gauge.Dom.refl.const_mul _

lemma wind_dom {C : ℝ} (G : Ev (Gear C)) {w t : ℋ ℝ}
    {a : ℋ (Tape (Fin 4) (Ten ℝ) (cfg.N+2))}
    (ha : K.g.Dom a w) : K.g.Dom (winder t a) w := by
  refine (ha.norm.const_mul C).mono_left ?_
  evt [G] with G
  exact ((winder t).le_of_opNorm_le (G.wind_bound _) _).trans (le_abs_self _)

end Axle

end

-- end internal

open Axle -- internal

/-- Effective propagation laws for this low frame memory. -/
public theorem gears : Usually (∃ C, Ev (Gear C)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    exact (demand% supply).propagation

open Source ER

variable [Epoch]

public lemma frameError_eq {g : TenF} {z : Frame cfg} {t : ℝ} (w : Frame cfg)
    (hz : z.Valid) (hg : CAt (↑(cfg.N+2)) g (z.1.event t))
    (ht : Temporal (tensor g (z.1.event t))) :
    frameError (tape (cfg.N+2) g (z.1.event t)) z w = z.error w (tensor g) rates t := /-impl-/ by
  have hp := (temporal hg ht).of_le (j := cfg.N + 1) (by exact_mod_cast Nat.le_succ _)
  rw [Frame.error_eq hz _ _ hp, frameVel_eq hz hp, ← decode_eq hg (Nat.le_succ _)]
  rfl

public lemma frameError_reg {b : Tape (Fin 4) (Ten ℝ) (cfg.N+2)} {z : Frame cfg}
    (w : Frame cfg) (hz : z.Valid) (ht : Temporal (unpack (b ⟨[], Nat.zero_le _⟩))) :
    CAt ⊤ (fun p => frameError p.1 p.2.1 p.2.2) (b, z, w) := /-impl-/
  err_reg ⟨hz, ht⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
