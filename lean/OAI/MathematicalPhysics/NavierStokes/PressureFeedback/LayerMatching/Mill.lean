module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Badge
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Estate.Couple
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Estate.GeometryAtDepth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Pivot
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField GaugeSpace
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField Set
open PressureFeedback NonlinearStack
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open MovingDomain DifferentialLayer SymbolAlgebra
open Real (exp exp_pos exp_le_exp)
open Estate
open PressureFeedback.Geo (scale rod)

variable [Scale]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable {E : Estate} {b : Banner I J} {t : Terms J}

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "𝕎" => E.pocket b
local notation "sc" => E.score b

/-! ## Frames and berths -/

theorem mat_bound {w : World I} (h : w.OK) {r : ℝ} (hr : 0 ≤ r) {M : DifferentialLayer.Mat3 w.Sym}
    (hm : ∀ p ∈ w.S, ‖A.mat (w.here p) M‖ ≤ r) : ‖M‖ ≤ r :=
  (Matrix.norm_le_iff hr).mpr fun i j => h.norm_le.mpr fun p hp =>
    (Matrix.norm_le_iff hr).mp (hm p hp) i j

theorem jac_scale (F : AsymptoticMatrix3) : (sc).jacScale F = Geo.bar E.d F := by
  have eq : (sc).d0 = Geo.rod E.d := rfl
  have nz : rod E.d ≠ 0 := (cpowN_pos _).ne'
  rw [Score.jacScale_eq, Geo.bar]
  congr 1
  rw [Geo.scale, Score.gain]
  congr 1
  funext j
  fin_cases j <;> simp [Score.diag, eq]
  field_simp

/-- Packing a motion as the root deformation entry of a solver batch. -/
def Estate.rack (E : Estate) (b : Banner I J) (Y : ST → AsymptoticVector3) :
    DifferentialLayer.Defo (E.pocket b).Sym :=
  ((E.pocket b).writeM (aside (E.bar Y)), (E.pocket b).writeM (aside (E.bar (MovingDomain.dot Y))))

theorem rack_eq (Y) : E.rack b Y = ((sc).tagFrame Y, (sc).tagFrame (MovingDomain.dot Y)) := by
  simp only [Score.tagFrame, Function.comp_def, jac_scale]
  rfl

/-- Allowed motion at root for a solver call. -/
structure Berth (E : Estate) (Y : ST → AsymptoticVector3) : Prop where
  move : MovingDomain.Move E.dom Y
  y : MovingDomain.LineExtensionBound E.L (Y - E.S) (exp (100 * E.p) / E.d ^ 2)

theorem Estate.OK.pure (e : E.OK) : Berth E E.S :=
  ⟨e.move, by rw [sub_self]; exact (LineExtensionBound.zero _).mono (by positivity)⟩

theorem Estate.Docked.berth {π h} (d : E.Docked π h) : Berth E (E.root h) :=
  ⟨d.move, d.y⟩

namespace Berth

variable {Y : ST → AsymptoticVector3} (e : E.OK) (d : Berth E Y)
include e d

theorem loan : MovingDomain.LineExtensionBound E.L Y 1 := by
  rw [← sub_add_cancel Y E.S]
  exact (d.y.add e.lineExtensionBound_S).mono (max_le (by trop [e.depth, lin% e.p]) le_rfl)

theorem change : MovingDomain.LineExtensionBound E.L (E.bar Y - E.bar E.S) (exp (101 * E.p) / E.d) :=
  (e.charge_bar_diff d.y).mono (by trop [e.d])

theorem bar : MovingDomain.LineExtensionBound E.L (E.bar Y) (exp E.g) := by
  rw [← sub_add_cancel (E.bar Y) (E.bar E.S)]
  exact ((d.change e).add e.lineExtensionBound_bar).mono
    (max_le (by trop [e.depth, lin% e.p, lin% e.g]) le_rfl)

theorem dot_frame : MovingDomain.LineExtensionBound E.L
    (E.bar (MovingDomain.dot Y)) (exp (2 * E.g)) :=
  ((e.charge_dotFrame (d.bar e)).congr (fun _ hp =>
    (OK.dot_bar (d.move.reg.regAt (e.region.isOpen.mem_nhds hp))).symm))
    |>.mono (by trop [lin% e.time_cost])

theorem dot_change : MovingDomain.LineExtensionBound E.L
    (E.bar (MovingDomain.dot Y) - E.bar (MovingDomain.dot E.S))
    (exp (102 * E.p) / E.d) := by
  refine ((e.charge_dotFrame (d.change e)).mono ?_).congr ?_
  · trop [lin% e.time_cost, lin% e.room, lin% e.g, e.d]
  intro p hp
  have n := e.region.isOpen.mem_nhds hp
  have r := ((d.bar e).reg e.ledger.sheet).regAt n
  have r₀ := (e.lineExtensionBound_bar.reg e.ledger.sheet).regAt n
  rw [Pi.sub_apply, ← OK.dot_bar (d.move.reg.regAt n),
    ← OK.dot_bar (e.move.reg.regAt n)]
  exact (r.cdr.dirDerivWithin_sub r₀.cdr _).symm

end Berth

namespace Schedule

variable (h : Schedule E b t)
include h

theorem world : (𝕎).OK := h.score.world

omit [DecidableEq I] in
theorem base {p} (hp : p ∈ (𝕎).S) : (p.1, p.2.1) ∈ E.dom := ⟨hp.1, h.pass.sub hp.2.1⟩

omit [DecidableEq I] in
theorem stage : (𝕎).S ⊆ (E.stage b).S := fun _ hp => ⟨hp.1, h.pass.sub hp.2.1, trivial⟩

theorem nice {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {A : ℝ} {f : ST → X} (l : MovingDomain.LineExtensionBound E.L f A) : (𝕎).Nice (aside f) := by
  obtain ⟨r, k, C, j⟩ := (h.estate.jet_of l).nice_aside (b := b) (l.reg h.estate.ledger.sheet)
  exact ⟨r.mono h.stage, fun _ _ hp => k _ _ (h.stage hp), C, fun _ hp => j _ (h.stage hp)⟩

variable {Y : ST → AsymptoticVector3} (d : Berth E Y)
include d

theorem read₁ {p} (hp : p ∈ (𝕎).S) :
    A.mat ((𝕎).here p) (E.rack b Y).1 = E.bar Y (p.1, p.2.1) :=
  h.world.writeM_apply (h.nice (d.bar h.estate)) hp

theorem read₂ {p} (hp : p ∈ (𝕎).S) :
    A.mat ((𝕎).here p) (E.rack b Y).2 = E.bar (MovingDomain.dot Y) (p.1, p.2.1) :=
  h.world.writeM_apply (h.nice (d.dot_frame h.estate)) hp

theorem norm_rack : ‖E.rack b Y‖ ≤ exp (2 * E.g) := by
  rw [Prod.norm_def, max_le_iff]
  constructor <;> refine mat_bound h.world (exp_pos _).le (fun p hp => ?_)
  · rw [h.read₁ d hp]
    exact ((d.bar h.estate).bound (h.base hp)).trans (by trop [lin% h.estate.g])
  · rw [h.read₂ d hp]
    exact (d.dot_frame h.estate).bound (h.base hp)

theorem rack_diff :
    ‖E.rack b Y - E.rack b E.S‖ ≤ exp (102 * E.p) / E.d := by
  have := h.estate.d
  rw [Prod.norm_def, max_le_iff]
  constructor <;> refine mat_bound h.world (by positivity) (fun p hp => ?_)
  · rw [Prod.fst_sub, A.mat_sub, h.read₁ d hp, h.read₁ h.estate.pure hp]
    exact ((d.change h.estate).bound (h.base hp)).trans (by trop [h.estate.d, lin% h.estate.p])
  · rw [Prod.snd_sub, A.mat_sub, h.read₂ d hp, h.read₂ h.estate.pure hp]
    exact (d.dot_change h.estate).bound (h.base hp)

omit d in
theorem rack_pref (Y) : DifferentialLayer.DPred ((sc).stack.pref 0) (E.rack b Y) :=
  ⟨h.world.pref_aside_mat (sc) 0 _, h.world.pref_aside_mat (sc) 0 _⟩

theorem rack_root {z} (hz : z.F 0 = E.rack b Y) : (sc).Root z Y 0 :=
  .abs (h.nice (d.loan h.estate))
    (fun p hp => d.move.vol p ⟨hp.1, h.pass.sub hp.2⟩)
    (hz.trans (rack_eq _))

end Schedule

namespace Schedule
open Spindle Matrix

/-! ## The pure Gram and its inverse -/

private def metric (E : Estate) (p : ST) :=
  (E.bar E.S p)⁻¹ * ((E.bar E.S p)⁻¹)ᵀ

private def bearing (E : Estate) (b : Banner I J) :=
  (E.pocket b).writeM (aside (metric E))

variable (h : Schedule E b t)
include h

omit [DecidableEq I] in
private theorem skew_symm {p} (hp : p ∈ E.dom) :
    (E.bar E.S p)ᵀ * E.bar (MovingDomain.dot E.S) p =
      (E.bar (MovingDomain.dot E.S) p)ᵀ * E.bar E.S p := by
  let A := MovingDomain.jacY E.S (MovingDomain.dot E.S) p
  have e : Aᵀ = A := MovingDomain.curlY_eq_zero.mp (h.estate.nocurl p hp)
  have r : E.bar (MovingDomain.dot E.S) p = A * E.bar E.S p := by
    exact (Geo.strain_fb (h.estate.move.det _ hp) E.d).symm
  rw [r, transpose_mul, e, mul_assoc]

private theorem skew : DifferentialLayer.beta (E.rack b E.S) = 0 := by
  unfold DifferentialLayer.beta
  refine sub_eq_zero.mpr (h.world.mat_ext (fun p hp => ?_))
  rw [A.mat_mul, A.mat_mul, A.mat_transpose, A.mat_transpose,
    h.read₁ h.estate.pure hp, h.read₂ h.estate.pure hp, h.skew_symm (h.base hp)]

omit [DecidableEq I] in
private theorem lineExtensionBound_metric :
    MovingDomain.LineExtensionBound E.L (metric E) (exp (4 * E.g)) :=
  (h.estate.lineExtensionBound_inv.matMul h.estate.lineExtensionBound_inv.transpose).mono (by trop)

private theorem read_metric {p} (hp : p ∈ (𝕎).S) :
    A.mat ((𝕎).here p) (bearing E b) = metric E (p.1, p.2.1) :=
  h.world.writeM_apply (h.nice h.lineExtensionBound_metric) hp

private theorem inverse : DifferentialLayer.gram (E.rack b E.S) * bearing E b = 1 := by
  refine h.world.mat_ext fun p hp => ?_
  have d : IsUnit (E.bar E.S (p.1, p.2.1)).det := (h.estate.det_bar (h.base hp)).symm ▸ isUnit_one
  rw [DifferentialLayer.gram, A.mat_mul, A.mat_mul, A.mat_transpose, h.read₁ h.estate.pure hp,
    h.read_metric hp, A.mat_one, metric, mul_assoc, mul_nonsing_inv_cancel_left _ _ d,
    ← transpose_mul, nonsing_inv_mul _ d, transpose_one]

private theorem norm_bearing : ‖bearing E b‖ ≤ exp (4 * E.g) :=
  mat_bound h.world (exp_pos _).le (fun _ hp =>
    (h.read_metric hp).symm ▸ h.lineExtensionBound_metric.bound (h.base hp))

/-! ## The multiplier estimates -/

/-- Physical covector in current units. -/
private def cov (E : Estate) (p : ST) (K : AsymptoticVector3) :=
  ((E.bar E.S p)⁻¹)ᵀ *ᵥ K

omit [DecidableEq I] in
private theorem recovers {p} (hp : p ∈ E.dom) (K) :
    (E.bar E.S p)ᵀ *ᵥ cov E p K = K := by
  exact mulVec_invT _ (by rw [h.estate.det_bar hp]; exact isUnit_one) _

variable {p : Pt I} {i : Slot J} {c : ℝ} {m : I → 𝓡}

private theorem symbol_eq (hp : p ∈ (𝕎).S) :
    symbol sc i (bearing E b) p m =
      cov E (p.1, p.2.1) (freq sc i p m) ⬝ᵥ cov E (p.1, p.2.1) (freq sc i p m) := by
  simp only [symbol, cov]
  rw [h.read_metric hp, metric, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

omit [DecidableEq I] in
private theorem compare {p q} (hp : p ∈ E.dom) (hq : q ∈ E.dom)
    (v : E.speed (q - p) < 1) (K) : ‖cov E q K‖ ≤ ‖cov E p K‖ := by
  have v' : E.speed (p - q) < 1 := by
    rw [← neg_sub, ← neg_one_smul 𝓡, E.speed_smul, norm_neg, norm_one, one_mul]; exact v
  have r : ‖E.bar E.S p * (E.bar E.S q)⁻¹‖ ≤ 1 := by
    rw [Estate.bar, Estate.bar, Geo.bar_ratio]
    have a := (h.estate.relative hq v').trans v'.le
    rw [add_sub_cancel, sub_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.estate.move.det _ hq))] at a
    exact um_pass a (by rw [norm_one])
  conv_lhs => rw [cov, ← h.recovers hp K, mulVec_mulVec, ← transpose_mul]
  refine (norm_mulVec_le ..).trans ?_
  rw [norm_transpose]
  exact mul_le_of_le_one_left (norm_nonneg _) r

private theorem wave {k} (j) (hk : (sc).slot k = i) (hp : p ∈ (𝕎).S) :
    (sc).wave k j ((𝕎).here p) =
      b.ell i.castSucc * Banner.diag (Geo.rod E.d) j * b.grad k p.2.1 j := by
  have a : (sc).phase.grad k j ((𝕎).here p) = b.grad k p.2.1 j :=
    (h.pass.fits h.estate).grad_apply _ k j hp
  rw [Score.wave, hk, A.smul_apply, a]
  rfl

private theorem horizontal (hp : p ∈ (𝕎).S) (hm : Cap sc i m) {j} (hj : j ≠ 2) :
    freq sc i p m j = pitch b i m p.2.1 j := by
  rw [freq, pitch, Finset.smul_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  · intro k hk
    rw [h.wave j (Score.mem_angles.mp hk) hp, Banner.diag, ite_eq_right hj, mul_one,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, mul_comm _ (m k)]
  · intro k _ hk
    rw [hm.off k (mt Score.mem_angles.mpr hk), zero_smul, smul_zero, Pi.zero_apply]

variable (hc : E.g ≤ c) (g : Crew b E.d i c)
include g

private theorem variation (hm : Cap sc i m) (hp : p ∈ (𝕎).S) {q} (hq : q ∈ (𝕎).S)
    (v : E.speed ((q.1, q.2.1) - (p.1, p.2.1)) < 1) :
    ‖freq sc i q m - freq sc i p m‖ ≤ exp (-99 * c) := by
  refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr (fun j => ?_)
  rw [Pi.sub_apply, freq, freq, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le
  intro k hk
  have slot := Score.mem_angles.mp hk
  have a := g.variation k slot _ hp.2.1 q.2.1 ((h.pass.small_box _).trans_lt
    ((E.speed_lt_one _).mp v).2) j
  have z : ‖m k‖ ≤ exp c := (hm.bound k).trans (g.angle k slot)
  rw [h.wave j slot hq, h.wave j slot hp, ← sub_mul, ← mul_sub, mul_right_comm _ (Banner.diag ..),
    norm_mul, norm_mul _ (Banner.diag ..), h.estate.norm_diag]
  trop [load_pos h.estate.d j, a, z]

include hc

private theorem stable (hm : Cap sc i m) (hp : p ∈ (𝕎).S) {q} (hq : q ∈ (𝕎).S)
    (v : E.speed ((q.1, q.2.1) - (p.1, p.2.1)) < 1) :
    ‖symbol sc i (bearing E b) q m‖ ≤
      max ‖symbol sc i (bearing E b) p m‖ (exp (-40 * c)) := by
  rw [h.symbol_eq hq, h.symbol_eq hp, norm_dotProduct_self, norm_dotProduct_self]
  have a := h.compare (h.base hp) (h.base hq) v (freq sc i p m)
  let u := cov E (q.1, q.2.1) (freq sc i p m)
  have k : ‖cov E (q.1, q.2.1) (freq sc i q m) - u‖ ≤ exp (-20 * c) := by
    unfold u cov
    rw [← mulVec_sub]
    refine (norm_mulVec_le ..).trans ?_
    rw [norm_transpose]
    trop [h.variation g hm hp hq v, h.estate.inv_bound (h.base hq), lin% hc, lin% h.estate.g]
  rcases le_max_iff.mp (um_pass (le_max_of_le_right k) (le_max_of_le_left a)) with d | d
  · exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) d _)
  · exact le_max_of_le_right (by trop [d])

private theorem lower (hp : p ∈ (𝕎).S) (hm : Cap sc i m) (pm : Permit sc i p m)
    (nz : m ≠ 0) :
    exp (-40 * c) < ‖symbol sc i (bearing E b) p m‖ := by
  rw [h.symbol_eq hp, norm_dotProduct_self]
  obtain ⟨j, hj, a⟩ := g.min_pitch m nz hm.integral hm.off hm.bound _ pm.1 p.2.2 pm.2
  rw [← h.horizontal hp hm hj, ← h.recovers (h.base hp) (freq sc i p m)] at a
  have z := (a.trans (norm_le_pi_norm _ j)).trans (norm_mulVec_le ..)
  rw [norm_transpose] at z
  trop [z, h.estate.bar _ (h.base hp), lin% hc, lin% h.estate.g]

private theorem safe : Safe sc i (bearing E b) c where
  score := h.score
  pos := h.estate.g.trans_le hc
  angles := by obtain ⟨_, _, r⟩ := h.pass.warrant; exact r.angles
  band := g.angle
  early j k := (h.world.pref_aside_mat sc 0 _ j k).1
  lower _ hp _ hm := h.lower hc g hp hm
  stable _ hm p hp v hv z hz := by
    refine h.stable hc g hm hp (h.world.region.add_smul hp hv hz) ?_
    change E.speed (((p.1, p.2.1) + z • (v.1, v.2.1)) - _) < 1
    have a : (v.1, v.2.1) ∈ E.dirs := ⟨hv.1, (le_max_left ..).trans hv.2⟩
    rw [add_sub_cancel_left, E.speed_smul]
    trop [hz, (E.mem_dirs _).mp a]

private theorem fitted : Lathe.Fitted sc i (E.rack b E.S) (bearing E b) c where
  toSafe := h.safe hc g
  cost := ⟨_, (h.pass.fits h.estate).cost
    (g.fast h.estate (h.estate.g.trans_le hc) le_rfl) (h.slow i)⟩
  normW := h.norm_bearing.trans (by trop [lin% hc, lin% h.estate.g])
  normF := (h.norm_rack h.estate.pure).trans (by trop [lin% hc, lin% h.estate.g])
  earlyF := ⟨fun j k => ((h.rack_pref E.S).1 j k).1, fun j k => ((h.rack_pref E.S).2 j k).1⟩
  skew := h.skew
  inverse := h.inverse

omit hc g in
/-- Pivot certificate on every slot. -/
theorem mount (i) :
    ∃ L, Lathe.Ready sc i (E.rack b E.S) E.gain (t.p i) t.q L := by
  obtain ⟨c, hc, hp, g⟩ := h.crew i
  refine (h.fitted hc g).mount ((mul_le_mul_of_nonneg_right (by norm_num)
    (h.estate.g.le.trans hc)).trans hp) h.ok.q_pos.le

end Schedule

/-!
## Calling the solver

Run through a cut. The only cabin input needed for the computation
is a berthed hull motion. We freeze at the same pure stack for all
calls (and all cuts), and with a pure pivot every slot. Thus actual
launches are simple: slot seeds made from voices, not adjusted by
the solver.

Also price changes on going to a longer prefix, at fixed hull.
-/

namespace Mill

local notation "metal" => tender E.gain
local notation "ap" => Score.stack sc

variable {j : Node J} {c : Cast I J} {Y : ST → AsymptoticVector3}

section

variable (E b)

abbrev Alloy := Slot J → Lathe.Back (E.pocket b).Sym

def intone (g : Banner.Z I → 𝓡) : DifferentialLayer.Vec (E.pocket b).Sym :=
  Pi.single 2 ((Geo.rod E.d)⁻¹ • (E.pocket b).printZ g)

/-- Loose allowance after paying solver costs in depth units. -/
abbrev budget := exp (10 ^ 25 * E.p)

/-- Relative prices on lengthening prefix, in solver units. -/
structure Relative (j k : Node J) (z z' : DifferentialLayer.Run (E.pocket b).Sym J) : Prop where
  stress : ‖(E.score b).stack.stress z' 0 - (E.score b).stack.stress z 0‖ ≤
    ‖b.ell j‖ ^ 2 * (budget E / E.d ^ 2)
  shift : ‖(Glue.offset (E.score b).stack z' k).1 - (Glue.offset (E.score b).stack z j).1‖ ≤
    ‖b.ell j‖ * (budget E / E.d)

end

variable {L : Alloy E b}

/-- Solver inputs, with frozen stack. -/
def batch (L : Alloy E b) (c : Cast I J) (Y : ST → AsymptoticVector3) : Batch (𝕎).Sym J where
  F _ := E.rack b E.S
  X := 0
  m := 0
  back i := L i
  root := E.rack b Y
  seed i := (intone E b (c.m i), 0)

def melt (L : Alloy E b) (j : Node J) (c : Cast I J) (Y : ST → AsymptoticVector3) :=
  solve ap (batch L c Y) j

def Mounted (t : Terms J) (L : Alloy E b) : Prop :=
  ∀ i, Lathe.Ready sc i (E.rack b E.S) E.gain (t.p i) t.q (L i)

/-- All we'll use of a run with the prescribed launches. -/
structure Casting (t : Terms J) (j : Node J) (c : Cast I J) (Y : ST → AsymptoticVector3)
    (z : DifferentialLayer.Run (𝕎).Sym J) : Prop where
  berth : Berth E Y
  root : z.F 0 = E.rack b Y
  weave : Glue.Weave ap metal t z j
  announced : b.Announced (Geo.rod E.d) c.m j z 0
  frame : ‖(z.F j).1 - (z.F 0).1‖ ≤ budget E / E.d
  stress : ‖(ap).stress z 0‖ ≤ budget E / E.d ^ 2
  shift : ‖(Glue.offset ap z j).1‖ ≤ budget E / E.d

theorem same {c'} (h : Same j c c') : melt L j c Y = melt L j c' Y :=
  -- Explicit common seat/root terms to keep private kernel comparison cheap.
  solve_congr ⟨rfl, rfl, rfl, Eq.refl (E.rack b Y),
    fun i _ => Eq.refl (Lathe.seat (E.rack b E.S) (L i)),
    fun i hi => congrArg (fun m => (intone E b m, (0 : DifferentialLayer.State (𝕎).Sym))) (h.2 i hi)⟩

variable (h : Schedule E b t)
include h

theorem mount : ∃ L : Alloy E b, Mounted t L :=
  Classical.axiomOfChoice h.mount

variable (u : Mounted t L)

include u in
theorem ready (v : Valid E b j c) (d : Berth E Y) :
    Ready ap metal t (batch L c Y) j where
  F_loc j _ := DPred.mono (h.rack_pref E.S)
    (fun _ => Stack.Structure.pref_mono h.setup.toStructure (Fin.zero_le j))
  seat i _ := (u i).ready
  seam i _ := by
    change (metal).F.B (((sc).cell i).fChild (E.rack b E.S) 0 - E.rack b E.S) _
    rw [(u i).seam, sub_self]
    exact Gauge.zero _
  root_loc := h.rack_pref Y
  root_close := Tender.frame.mpr ((h.rack_diff d).trans
    (by trop [h.estate.depth, lin% h.estate.p, lin% h.precision 0]))
  seed_loc i hi :=
    ⟨((h.pass.fits h.estate).launch _ (v.loud.voices i hi)).1,
      (Stack.Structure.compact_inv h.setup.toStructure _).zeroS⟩
  seed_close i hi := by
    change (metal).knob.B ((intone E b (c.m i), 0) - 0) _
    rw [sub_zero, Tender.knob, Prod.norm_def]
    refine max_le ?_ (by dsimp only; rw [norm_zero]; exact (exp_pos _).le)
    have a := ((h.pass.fits h.estate).norm_printZ
      (v.loud.voices i hi).toNice).mpr (v.loud.bound i hi)
    dsimp only
    rw [intone, Pi.norm_single, norm_smul, norm_inv, Geo.norm_rod h.estate.d]
    trop [a, h.estate.d, h.estate.gain, lin% h.estate.p, lin% (h.ok.amp_hi i).trans (h.precision _)]

omit h [Scale] in
private theorem along_chain {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X]
    {k : Node J} (f : Node J → X) {A : ℝ} (ha : 0 ≤ A) (jk : j ≤ k)
    (inc : ∀ i : Slot J, j ≤ i.castSucc → i.succ ≤ k → ‖f i.succ - f i.castSucc‖ ≤ A) :
    ‖f k - f j‖ ≤ A := by
  induction k using Fin.induction with
  | zero =>
      rw [le_antisymm jk (Fin.zero_le j), sub_self, norm_zero]
      exact ha
  | succ i ih =>
      rcases jk.eq_or_lt with eq | lt
      · rw [eq, sub_self, norm_zero]
        exact ha
      · have le : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr lt
        exact um_trans (inc i le le_rfl)
          (ih le (fun _ a b => inc _ a (b.trans Fin.castSucc_lt_succ.le)))

omit [DecidableEq I] in
private theorem tax_price (i) : exp (tax (t.p i) - E.gain) ≤ budget E / E.d := by
  unfold budget
  trop [h.estate.gain, h.estate.d, lin% h.estate.p,
    lin% (h.ok.tax_lt_a i).le.trans (h.precision _)]

omit [DecidableEq I] in
private theorem wave_antitone {k} (jk : j ≤ k) : ‖b.ell k‖ ≤ ‖b.ell j‖ := by
  rw [← h.ell, h.ok.norm_ell, h.ok.norm_ell, exp_le_exp, neg_le_neg_iff]
  exact h.ok.w_increasing.monotone jk

variable [SolverTheory] [CellTheory] {a : Batch (E.pocket b).Sym J}

private theorem relative {k} (jk : j ≤ k) (r : Ready ap metal t a k) :
    Relative E b j k (solve ap a j) (solve ap a k) := by
  have pulse := h.setup.facts
  have := h.estate.d
  constructor
  · refine along_chain (stress ap a) (by unfold budget; positivity) jk (fun i ji ik => ?_)
    have d := Tender.stress.mp (pulse.telescope (r.mono ik)).coin_bound.bound
    rw [h.setup.stress_step, norm_smul, norm_pow, h.ell]
    unfold budget
    trop [d, wave_antitone h ji, h.estate.gain, h.estate.d, lin% h.estate.p,
      lin% (h.ok.floor 0).trans (h.precision _)]
  · refine along_chain (fun i => (Glue.offset ap (solve ap a i) i).1)
      (by unfold budget; positivity) jk (fun i ji ik => ?_)
    have s := r.mono ik
    have r₀ := s.mono Fin.castSucc_lt_succ.le
    have ins := ((pulse.yield s).weave h.setup).insert ((pulse.yield r₀).weave h.setup)
      (pulse.telescope s).change
    refine le_trans (Tender.shift.mp ins.1) ?_
    have w := wave_antitone h ji
    rw [← h.ell, h.ok.norm_ell i.castSucc, h.ell] at w
    trop [tax_price h i, w]

include u in
theorem extend {k} (jk : j ≤ k) (v : Valid E b k c) (d : Berth E Y) :
    Relative E b j k (melt L j c Y) (melt L k c Y) :=
  relative h jk (ready h u v d)

omit [SolverTheory] in
private theorem charge {z : DifferentialLayer.Run (𝕎).Sym J} (g : Glue.Weave ap metal t z j) :
    ‖(z.F j).1 - (z.F 0).1‖ ≤ budget E / E.d := by
  have := h.estate.d
  refine along_chain (fun j => (z.F j).1) (by unfold budget; positivity)
    (Fin.zero_le j) (fun i _ ij => ?_)
  have m := Tender.dF.mp (g.child i ij)
  rw [Prod.norm_def, max_le_iff] at m
  exact m.1.trans (tax_price h i)

private theorem cost (r : Ready ap metal t a j) :
    ‖stress ap a j‖ ≤ budget E / E.d ^ 2 ∧
    ‖(Glue.offset ap (solve ap a j) j).1‖ ≤ budget E / E.d := by
  have ⟨x, y⟩ := relative h (Fin.zero_le j) r
  change ‖stress ap a j - stress ap a 0‖ ≤ _ at x
  rw [h.setup.stress_zero (r.mono (Fin.zero_le j)), sub_zero] at x
  rw [Glue.offset_zero, Prod.fst_zero, sub_zero] at y
  obtain ⟨_, _, w⟩ := h.pass.warrant
  have := h.estate.d
  constructor
  · exact x.trans (mul_le_of_le_one_left (by unfold budget; positivity)
      (by trop [w.ell 0]))
  · exact y.trans (mul_le_of_le_one_left (by unfold budget; positivity) (w.ell 0))

include u in
theorem casting (v : Valid E b j c) (d : Berth E Y) :
    Casting t j c Y (melt L j c Y) := by
  have r := ready h u v d
  have s := h.setup.facts.yield r
  have w := s.weave h.setup
  exact {
    berth := d
    root := s.root
    weave := w
    announced := (h.pass.fits h.estate).deep (cpowN_pos _) v.loud.voices
      (fun i hi => s.of_latch hi (u i).launch)
    frame := charge h w
    stress := (cost h r).1
    shift := (cost h r).2
  }

end Mill
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
