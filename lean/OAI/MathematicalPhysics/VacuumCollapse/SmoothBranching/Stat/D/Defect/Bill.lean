module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect.Dust
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub.Norms

/-!
# The polynomial bill (V.D10)

The Einstein first and second variations, the cubic term etc. line
up with the model and the paid split as in `DefectAlgebra`. Note that
the gas terms in that split use not the whole variation, but an even
lower frequency portion than the wave dressing. We use a small amount
of smoothing on the part not counted in the split, so get a gain
(Groomed estimate). The splitter itself also changes the gas estimate.

All these terms can be treated as polynomial functions; for the
estimate of secants we don't have to vary the paid split obtainments
(e.g. packet structure). We use polynomiality after the fact.

This file assembles the estimates and support property, from calendar
data, for the full defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Micro
open scoped Matrix.Norms.Elementwise Render.ModuleShortcut
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Filter
open scoped Topology ContDiff

local notation "N" => Freq.N

open Render.Gravity

section Residual

variable {k : ℕ} [Freq] {d : Hy Core} {cal : Hy Calendar} {t : Tune}
    {x v : Hy Tensor} {y : Hy Y}

def cropLo (p : ℝ) (t : Tune) (y : Y) :=
  Parts.lo p t.ag (crop (cropFreq p t.beta) y)

structure Ledger (cal : Hy Calendar) (d : Hy Core) (t : Tune) (k : ℕ) (y : Hy Y)
    (x v : Hy Tensor) : Prop where
  time : Calendar.Good cal
  data : Ev (d ∈ cal.K)
  tune : t.Good
  level : RunLevel t k
  work : BudgetY cal t d k y
  wave : MainWave d x
  paid : PaidSplit t d y x v
  groom : Groomed t k y (crop (cropFreq N t.beta) y)

def total (p : ℝ) (t : Tune) (d : Core) (y : Y) (x v : Tensor) :=
  bulk d (gradMist d) y x (low p t y) v

namespace Ledger

variable (h : Ledger cal d t k y x v)
include h

theorem bg : Background d := h.time.bg h.data

theorem big : 100 ≤ (k : ℝ) := by exact_mod_cast ((show 100 ≤ 1000000000 by decide).trans h.level.big)

theorem smoothV : Cost (sExp + 1) (k + 1) (defectRate t) v := by
  have hv := ((gbound_vG Freq.huge.pos).mp h.paid.cost).2.2
  refine (Cost.shrink hv le_rfl (add_le_add_left (sExp_le h.level.pos) _) ?_).trans ?_
  · gcongr; exact h.level.2.trans (Nat.le_add_left ..)
  dgrow [h.tune.powers] unfolding [defectRate, splitRate]

theorem plusV : Plus k (defectRate t) v :=
  h.smoothV.shrink (by linarith) (sExp_le h.level.pos) (by linarith)

theorem error_cost :
    Cost (sExp + 1 - 1 / 1000) (k + 1 - 1 / 1000) (defectRate t) (y.u + v - cropLo N t y) := by
  simp only [add_sub_right_comm (α := Tensor)]
  exact Cost.add (h.groom.gas.trans (by dgrow [h.tune.powers] unfolding [defectRate]))
    (h.smoothV.shrink (by linarith) (by gcongr; exact sExp_le h.level.pos) (by linarith))

theorem error_reg : Ev ((cdGauge 12).mem (y.u + v - cropLo N t y)) :=
  ((Cost.both.mp h.error_cost).2.loc_cd (by push_cast; linarith only [h.big])).mem

theorem seed : Ev ((Gas.srcG 1 8).mem (y.u + v, y.H)) := by
  have hu := C.cd (peak_of_y h.work.soft) 8 (by unfold midLevel; omega)
  have hv := (Cost.both.mp h.plusV).2.loc_cd (k := 8) (by push_cast; linarith only [h.big])
  have hH := (gbound_yG.mp h.work.soft).2.2.2.2.2
  filter_upwards [hu.mem, hv.mem, hH.mem, h.time.budget 8] with _ hu hv hH hm
  exact Gas.srcG_mem.mpr ⟨(cdGauge_valid _).add_mem hu hv, Gas.phase_mem_lower hH hm⟩

theorem charge : Plus k (defectRate t)
    (residue N t.ag d (crop (cropFreq N t.beta) y) x - lhs d v) :=
  (Cost.shrink h.paid.err le_rfl (sExp_le h.level.pos)
    (Nat.cast_le.mpr h.level.2)).trans (by dgrow [h.tune.powers] unfolding [defectRate, splitRate])

section
variable [Later] [Damping.TransferAPI] [Gas.BoundsAPI] [Gas.SmoothingAPI] [DilationAPI] [TorBoxAPI]

theorem top : Plus k (defectRate t) (total N t d y x v).1 := by
  have g := h.time.smooth_metric h.data sharp_le k h.level.pos _ le_rfl h.error_reg h.error_cost
  refine ((h.charge.add g).sub (h.plusV.impost h.bg)).congr ?_
  filter_upwards [h.time.law h.data, h.seed, h.error_reg] with _ hl hs he
  let p := crop (cropFreq N t.beta) y
  have ge : (Gas.srcG 1 8).mem (y.u + v - cropLo N t y, 0) :=
    Gas.srcG_mem.mpr ⟨(cdGauge_drop (by decide)).mem he, Gas.phaseGauge_valid.zero_mem⟩
  have gp : (Gas.srcG 1 8).mem (Parts.lo N t.ag p, p.2) := by
    have e : (Parts.lo N t.ag p, p.2) = (y.u + v, y.H) - (y.u + v - cropLo N t y, 0) :=
      Prod.ext (sub_sub_cancel ..).symm (sub_zero _).symm
    rw [e]; exact Gas.srcG_valid.sub_mem hs ge
  have e : (y.u + v - cropLo N t y, 0) = (y.u + v, y.H) - (Parts.lo N t.ag p, p.2) :=
    Prod.ext rfl (sub_self _).symm
  rw [← formalRes_eq hl gp, ← gradMist_apply hl _ ge, e, map_sub]
  simp only [formalRes, total, bulk, low, LinearMap.comp_apply]
  abel

end

theorem chargeX (i : ℕ) : C i N⁻¹ x := h.wave.nice.scC wide i

theorem perturbed : Pert t k (pert x y) :=
  pert_split h.tune h.level (h.chargeX _) (h.groom.cushioned h.tune h.level h.work)

end Ledger

theorem good_add [Later] (hd : Background d) (hx : C k N⁻¹ x) :
    Ev (Cyl.Good (d.g + x)) :=
  (((Ground.mk d.g (fun a => hd.metric a)).at_ref.plus hx (by dgrow [freq_hints])).ev
    (fun _ hy => Wave.open_metric.mem_nhds hy))

section
omit [Freq]
variable [StressAPI] {d : Core} {x : Tensor} {α : ℝ} {y : Y}

theorem cap_new (hs : Cap α d.stress) (hc : Cap α y.c) : Cap α (newCap d x y) := by
  refine (hs.add hc).add ?_
  intro z hz
  rw [impost, puncture_eq _ hz.1, hs _ hz, (StressAPI.stressJ_linear _).map_zero, Matrix.zero_mulVec]

theorem cap_residual (hs : Cap α d.stress) (hc : Cap α y.c) (v : Tensor) :
    Cap α (vacuum d x y - model d x y.u (y + Y.low v)).2 := by
  refine Cap.sub ?_ ?_
  · rw [vacuum]
    intro z hz
    simp only [shiftDiv, (cap_new hs hc).divergence _ _ hz, Matrix.mulVec_zero]
  · rw [model, modelWith, linOp, Y.ctrl_apply, show (y + Y.low v).c = y.c from add_zero _]
    simp only [Prod.snd_add, add_zero]
    exact (hc.divergence _).add (hs.divergenceLin _ _)

end

variable [Later]

namespace Ledger
variable (h : Ledger cal d t k y x v)
include h

section
variable [Gas.BoundsAPI] [Gas.Conservation] [Gravity.API]

theorem valid : Ev (Inputs d y x v) := by
  obtain ⟨_, hw, _, hc, ha, _⟩ := gbound_yG.mp h.work.soft
  have hm : 2 ≤ midLevel k := by unfold midLevel; omega
  have high : (2 : ℕ) + 2 < (k : ℝ) := by push_cast; linarith only [h.big]
  have a := (ha.mem.and (h.time.budget 1)).mono (fun ⟨he, hj⟩ => (cdGauge_drop hj).mem he)
  have hd := h.bg
  filter_upwards [h.time.exactData h.data, h.time.div h.data, hd.good, good_add hd (h.chargeX 2),
    good_add hd h.perturbed.peak, (CleanCoef.smooth hd.g 2).isCd, (CleanCoef.smooth hd.stress 2).isCd,
    (CleanCoef.smooth hd.block 2).isCd, (C.lower (peak_of_y h.work.soft) hm).isCd,
    (C.lower (((gbound_wG Freq.huge.pos).mp hw).1) hm).isCd, (h.chargeX 2).isCd,
    ((h.chargeX 2).impost hd).isCd, Cost.isCd hc 2 high, h.plusV.isCd 2 high, a]
    with _ exactData div good wave metric g stress block u w cdX j c cdV a
  exact ⟨exactData, div, good, wave, metric, g, stress, block, u, w, cdX, (stress.add c).add j, c, cdV,
    cd_of_mem a (by decide)⟩

variable [StressAPI]

theorem eq : Ev (vacuum d x y - model d x y.u (y + Y.low v) =
    total N t d y x v + (tail N d.g x (low N t y) y, 0)) := by
  filter_upwards [h.valid, h.time.law h.data, h.seed, Freq.huge.pos] with _ hv hl hs hp
  exact split hv (gradMist_apply hl _ hs).symm hp.ne' _

theorem cap : Ev (Cap cal.α (total N t d y x v).2) := by
  filter_upwards [h.eq, h.time.cap h.data, (gbound_yG.mp h.work.soft).2.2.1] with _ he hs hc
  simpa only [he, Prod.snd_add, add_zero] using cap_residual (x := x) hs hc v

end

/-! ## Bottom row and secant -/

end Ledger

variable [DilationAPI] [TorBoxAPI] [TraceAPI] [StressAPI]

omit [Later] [DilationAPI] [TorBoxAPI] [TraceAPI] [StressAPI] in
private theorem wave_minus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (ht : t.Good) (hf : ∀ s : ℝ, f ≲g[subpow, hLoc s] N ^ (s - 1)) :
    Minus k (defectRate t) f :=
  Cost.both.mpr ⟨(hf _).trans (by dgrow [ht.powers] unfolding [defectRate]),
    (hf _).trans (by dgrow [ht.powers] unfolding [defectRate])⟩

theorem Ledger.response (h : Ledger cal d t k y x v) [PacketAPI] :
    Minus k (defectRate t) (dust d.g (impost d x) + dust x d.stress) := by
  obtain ⟨a, ha, hc, hL, hx⟩ := h.wave
  have hk : 8 ≤ k := (show 8 ≤ 1000000000 by decide).trans h.level.big
  have ca (s : ℝ) : a ≲g[subpow, hLoc s] N ^ (s - 1) :=
    (Dub.loc_spectral Freq.scale Freq.tame.inv (Dub.slice_cd (C.cd0 (hc.scC wide 0))) ha.low
      (.inr ha)).trans (by fgrow [freq_hints])
  have main := cross h.bg (wave_minus h.tune ca) (wave_minus h.tune
    (TraceAPI.harmonic_est h.time h.data ha hc hL)) hk
  have rest : Plus k (defectRate t) (x - a) :=
    ((C.toH (hx.scC wide k)).to_plus h.level.pos).trans
      (by dgrow [h.tune.powers] unfolding [defectRate])
  have reg := rest.isCd 1 (by push_cast; linarith only [h.big])
  have tail := cross h.bg (rest.minus h.level.pos) (rest.harmonic reg h.bg) hk
  refine (tail.add main).congr (.of_forall ?_)
  intro
  rw [add_add_add_comm, ← (dust_left _).map_add, ← (dust_right _).map_add,
    ← (impost_linear _).map_add, sub_add_cancel]

variable [Gas.BoundsAPI] [Gas.Conservation] [Gravity.API] [Damping.TransferAPI] [Gas.SmoothingAPI]

theorem Ledger.price (h : Ledger cal d t k y x v) [PacketAPI] :
    total N t d y x v ≲g[subpow, forceG N cal.α k] defectRate t := by
  have hk : 8 ≤ k := (show 8 ≤ 1000000000 by decide).trans h.level.big
  have hh := (h.response.add (h.perturbed.dust_all h.bg h.work)).sub
    (h.plusV.dust_stress hk h.bg)
  refine gbound_forceG.mpr ⟨h.top, h.cap, ?_⟩
  unfold total bulk; exact hh.lift h.bg

omit [Later] [DilationAPI] [TorBoxAPI] [TraceAPI] [StressAPI] [Gas.BoundsAPI] [Gas.Conservation]
  [Gravity.API] [Damping.TransferAPI] [Gas.SmoothingAPI] in
private theorem bill_tail {A : Hy ℝ} {f : Hy Tensor} (hf : Plus k A f) :
    (f, 0) ≲g[subpow, forceG N cal.α k] A :=
  gbound_forceG.mpr ⟨hf, .of_forall (fun _ _ => rfl), twoG_evValid.zero⟩

theorem residual [YSpaceAPI] [PacketAPI]
    (hc : Calendar.Good cal) (ht : t.Good) (hd : Ev (d ∈ cal.K))
    {X V : Hy (Y → Tensor)} (hr : Ready cal t d X V) (hk : RunLevel t k) {z : Hy Y}
    (hy : BudgetY cal t d k y) (hz : BudgetY cal t d k z) {τ : Hy ℝ} (hτ : τ ≲ 1) :
    (defect d X V y ≲g[subpow, forceG N cal.α k] defectRate t) ∧
    defect d X V (y + τ • z) - defect d X V y ≲g[subpow, forceG N cal.α k] τ * defectRate t := by
  have ledger {a : Hy Y} (ha : BudgetY cal t d k a) : Ledger cal d t k a (X a) (V a) :=
    ⟨hc, hd, ht, hk, ha, hr.wave (ha.bot hk), hr.paid (ha.bot hk), YSpaceAPI.groomed hc ht hd hk ha⟩
  obtain ⟨cs, ct⟩ := tail_secant ht hk (hc.bg hd) hr hy hz hτ (fun _ ha => (ledger ha).groom)
  constructor
  · exact (forceG_evValid.add ((ledger hy).price) (bill_tail cs)).congr
      ((ledger hy).eq.mono fun he => he.symm)
  obtain ⟨n, hp⟩ := hr.polynomial
  have p : Ev (LinePoly (3 * (n + 1)) (fun a => total N t d a (X a) (V a))) :=
    hp.mono fun he => poly_bulk _ _ he.1 he.2 _
  obtain ⟨u, hu, he⟩ := (stable_gbound forceG_evValid _).step (p.mono fun hp => hp.line y z)
    (fun r => (ledger (hy.line hz r)).price) (subpow.of_bound hτ)
  refine (forceG_evValid.add (forceG_evValid.smul (.refl τ) hu) (bill_tail ct)).congr ?_
  filter_upwards [he, (ledger hy).eq, (ledger (hy.step hz hτ)).eq] with _ he hy hz
  simp only [zero_smul, add_zero] at he
  rw [defect, defect, hz, hy, he, add_sub_add_comm, add_sub_cancel_left, Prod.mk_sub_mk, sub_self]
  rfl

end Residual

/-! ## Stress sup gain

Once the conservation equation holds we recover a sup gain on the cap
stress. We know the cap correction is the "pipe" primitive of some `f`
plus a very regular term. We already know `f` small in mean square, but
what about sup? The principal part of the conservation equation on that
primitive returns `f` plus a smooth error controlled in terms of mean
square. And its lower-order term is a bounded coefficient times the
stress, hence controlled by sup of the primitive itself. This feedback
lets us exploit a sup-vs-mean smoothing estimate on the primitive.
-/

section
open SmoothBranching.Extensions

open EAlg _root_.Matrix

def conn (g : Tensor) := puncture fun x => chr (rj1 g x)

private theorem zeroChr (x) : chr (rj1 (0 : Tensor) x) = 0 := by
  have h := chr_add 0 0 0
  rw [add_zero] at h
  have e : rj1 (0 : Tensor) x = (0, 0) := Prod.ext rfl (funext fun i => congrFun (rpd_zero i) x)
  rw [e]
  exact (add_eq_left.mp h.symm)

private theorem free_eq {g s : Tensor} (he : divert g s = 0) :
    divert 0 s = -(fun x => mulVecB (conn g x) (s x)) := by
  funext z
  by_cases hz : z = 0
  · simp [conn, hz]
  · have hz' := congrFun he z
    simp only [divert, Pi.neg_apply, conn, puncture_eq _ hz, dJet, dvg, mulVecB_apply, zeroChr,
      zero_mulVec, zero_add, rj1_fst, Pi.zero_apply] at hz' ⊢
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm, ← add_sub_assoc])

variable [Freq] {s : Hy Tensor}

private theorem diff_bounded (hs : s ≲g[subpow, cdGauge 1] 1) (i) : C 0 1 (rpd i s) := by
  obtain ⟨c, _, hc⟩ := exists_cd_rpd_bound (n := 4) (E := Ten ℝ) 0
  exact C.of_cd (hs.map_const_factor c (.of_forall (hc i s)))

private theorem div_bounded [Later] (hs : s ≲g[subpow, cdGauge 1] 1) : C 0 1 (divert 0 s) := by
  have h0 := (C.of_cd hs).lower (Nat.zero_le _)
  have d := scC_evValid.sum (t := Finset.univ) (fun i _ =>
    (diff_bounded hs i).clm (mulVecB (q i)))
  have v := C.smul (scC_evValid.sum (t := Finset.univ) (fun i _ =>
    C.bi (.lsmul ℝ ℝ) ((direction i).smooth _)
      (h0.clm (mulVecB (q i))))) 2
  refine (C.sub d (v.trans (by fgrow []))).congr (.of_forall ?_)
  intro; funext z
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, ContinuousLinearMap.lsmul_apply, mulVecB_apply]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [divert, puncture_eq _ hz, dJet, dvg, zeroChr, zero_mulVec, zero_add]
    rfl

variable [Later] {g : Hy Tensor}

private theorem conn_bounded
    {p : Ground {a | Sliced (EAlg.mat a)}} (hp : At p g) (hg : g ≲g[subpow, cdGauge 1] 1) :
    C 0 1 (conn g) := by
  have hi := ((C.of_cd hg).lower (Nat.zero_le _)).post hp
    (Φ := fun a => (EAlg.mat a)⁻¹) (fun _ h =>
      EAlg.mat.contDiff.contDiffAt.matrix_inv h.det_ne)
  have dh : C 0 1 (fun z => (rj1 g z).2) := C.pi (diff_bounded hg)
  refine ((hi.bi matrixMulB (dh.clm chrLow)).trans (by fgrow [])).congr ?_
  filter_upwards [hp.ev (fun _ h => Wave.open_metric.mem_nhds h)] with _ hp
  funext z
  by_cases hz : z = 0
  · simp [hz, conn, post]
  have h : Sliced (EAlg.mat (rj1 g z).1) := hp z hz
  rw [post, conn, puncture_eq _ hz, puncture_eq _ hz, matrixMulB_apply, ← lower_chr h.det_ne]
  exact nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.det_ne)

private def Rates (P : VField →ₗ[ℝ] Tensor) (c : ℝ × ℝ) : Prop :=
  (∀ f, (hLoc 4).mem f → ∀ r, hLoc 0 f r → hLoc 3 (divert 0 (P f) - f) (c.1 * r)) ∧
  ∀ δ, 0 < δ → δ ≤ 1 → ∀ f a b, cdGauge 0 f a → hLoc 0 f b →
    cdGauge 0 (P f) (c.2 * (δ * a + (δ ^ 2)⁻¹ * b))

omit [Freq] [Later] in
private theorem rates {α P} (hp : Cap.Pipe α P) : ∃ c, Rates P c := by
  obtain ⟨a, _, ha⟩ := hp.smoothing 0 3
  obtain ⟨b, _, hb⟩ := hp.sup
  exact ⟨(a, b), fun _ hf _ h => ha hf h, fun _ hd he _ _ _ h k => hb hd he h k⟩

local notation "gain" => N ^ (-0.1 : ℝ)
local notation "mean" => N ^ (-0.5 : ℝ)

private theorem squeeze
    (hc : C 0 1 (conn g)) (he : Ev (divert g s = 0)) (hs : Ev (IsCd 1 s))
    {P : Hy (VField →ₗ[ℝ] Tensor)} {α : Hy ℝ} (hP : Std 2 P) (hp : Ev (Cap.Pipe α P))
    {f : Hy VField} (hf : Ev ((hLoc 4).mem f)) (hl : f ≲g[subpow, hLoc 0] mean)
    (hr : s - P f ≲g[subpow, cdGauge 1] 1) :
    C 0 gain (P f) := by
  obtain ⟨c, hc', ha⟩ := (hP.map Rates).ev_exists.mp (hp.mono fun hp => rates hp)
  let u : Hy ℝ := (cdGauge 0).norm f
  let B : Hy ℝ := |u| + 1
  have hu : u ≲ₛ B := .of_abs_le (.of_forall
    ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _)))
  have hB : 1 ≲ₛ B := .of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_left (abs_nonneg _)))
  have a₁ := (hc'.map Prod.fst).level_bound.mono sharp_le
  have a₂ := (hc'.map Prod.snd).level_bound.mono sharp_le
  have id : C 0 1 (divert 0 (P f) - f) := by
    have h : divert 0 (P f) - f ≲g[subpow, hLoc 3] (1 * mean) :=
      hl.map_mul_factor a₁ ((ha.and hf).mono fun h => h.1.1 f h.2)
    exact (C.of_cd (h.loc_cd (by norm_num))).trans (by dgrow [freq_hints])
  have f0 : f ≲g[subpow, cdGauge 0] B := by
    have z : f ≲g[subpow, hLoc 4] ((hLoc 4).norm f) := hLoc_evValid.iff.mpr ⟨hf, .rfl⟩
    exact cd_evValid.iff.mpr ⟨(z.loc_cd (by norm_num)).mem, hu⟩
  have out : C 0 (gain * B) (P f) := by
    obtain ⟨a, ha', ha''⟩ := f0
    obtain ⟨b, hb', hb''⟩ := hl
    refine C.of_cd ⟨c.2 * (gain * a + (gain ^ 2)⁻¹ * b), ?_, ?_⟩
    · filter_upwards [ha, ha', hb', wide] with _ h hf hl hw
      exact h.2 gain (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)) _ _ _ hf hl
    · dgrow [a₂, ha'', hb'', hB, freq_hints]
  let D : Hy ℝ := |gain * B| + 1
  have d₁ : 1 ≲ₛ D := .of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_left (abs_nonneg _)))
  have d₂ : gain * B ≲ₛ D := .of_abs_le (.of_forall
    ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _)))
  have cost := C.of_cd hr
  have field : C 0 D s := by
    simpa only [sub_add_cancel] using ((cost.lower (Nat.zero_le _)).trans d₁).add (out.trans d₂)
  have free : C 0 D (divert 0 s) := by
    refine C.congr (scC_evValid.neg ?_) (he.mono fun he => (free_eq he).symm)
    simpa only [one_mul] using hc.bi mulVecB field
  have final : C 0 D f := by
    refine ((free.sub ((div_bounded hr).trans d₁)).sub (id.trans d₁)).congr ?_
    filter_upwards [hs, cost.first le_rfl] with _ hs hr
    rw [← (divert_linear _).sub hs hr, sub_sub_cancel, sub_sub_cancel]
  have h : u ≲ₛ D := cd_evValid.norm final.cd0
  have hb : B ≲ₛ 1 := by unfold D B at h; unfold B; dgrow [freq_hints, h]
  exact out.trans (by fgrow [hb])

end

theorem cap_sup : CapSupAPI where
  bound {_ _ cal d t x y f pipe} hc ht hd hy hx he hP hp hr hf := by
    have bg := hc.bg hd
    have cx : C 1 N⁻¹ x := hx.scC wide 1
    have cu := C.lower (peak_of_y hy.soft) (show 1 ≤ midLevel bottomLevel by unfold midLevel; omega)
    have ck : C 1 N⁻¹ (pert x y) := (cu.trans (by dgrow [ht.powers])).add cx
    have gm := (Ground.mk d.g (fun h => bg.metric h)).at_ref.plus ck (by dgrow [ht.powers])
    have g1 := conn_bounded gm (cd_evValid.add ((bg.g.cdGauge 1).mono sharp_le)
      ((ck.cd 1 le_rfl).trans (by push_cast; dgrow [ht.powers])))
    let rem : Hy Tensor := newCap d x y - pipe f.2 - d.stress
    have remLow := (C.of_cd hr).lower (show 1 ≤ 10 by decide)
    have remCost : C 1 N⁻¹ rem :=
      ((remLow.trans (by dgrow [ht.powers])).add (cx.impost bg)).congr
        (.of_forall (by intro; unfold rem newCap; abel))
    have err := cd_evValid.add ((remCost.cd 1 le_rfl).trans (by push_cast; dgrow [ht.powers]))
      ((bg.stress.cdGauge 1).mono sharp_le)
    simp only [rem, sub_add_cancel] at err
    have hb : 20 ≤ (bottomLevel : ℝ) := by
      exact_mod_cast ((show 20 ≤ 1000000000 by decide).trans bottomLevel_lb)
    have hs : Ev (IsCd 1 (newCap d x y)) := by
      have cc : Plus bottomLevel (radius N t.δ) y.c := (gbound_yG.mp hy.soft).2.2.2.1
      filter_upwards [(CleanCoef.smooth bg.stress 1).first le_rfl,
        cc.isCd 1 (by push_cast; linarith only [hb]), (cx.impost bg).first le_rfl]
        with _ hs hc hj using (hs.add hc).add hj
    have low : Minus bottomLevel (radius N t.δ) f.2 := (gbound_forceG.mp hf).2.2
    have m := ((Cost.both.mp low).2.loc_of_le (show 4 ≤ _ by linarith only [hb])).mem
    have a := (Cost.both.mp (low.raise (s' := 0) (by norm_num [sExp])
      (by linarith only [hb]))).1
    have good := squeeze g1 he hs hP hp m (a.trans (by dgrow [ht.powers])) err
    refine (cd_evValid.add (remCost.cd0.trans (by dgrow [ht.powers])) good.cd0).congr ?_
    exact .of_forall (by intro; unfold rem; abel)

theorem provider [DilationAPI] [TorBoxAPI] [TraceAPI] [StressAPI] [PacketAPI]
    [Gas.BoundsAPI] [Gas.Conservation] [Gravity.API] [Damping.TransferAPI]
    [Gas.SmoothingAPI] [YSpaceAPI] : DefectAPI where
  small hc ht hd hr hk hy := (residual hc ht hd hr hk hy hy .rfl).1
  lip hc ht hd hr hk hy hz _ hτ := (residual hc ht hd hr hk hy hz hτ).2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Defect.cap_sup SmoothBranching.Stat.D.Defect.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect
