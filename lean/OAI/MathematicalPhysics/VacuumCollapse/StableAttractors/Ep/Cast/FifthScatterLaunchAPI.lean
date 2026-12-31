module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.FifthScatterLaunchLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCastingGeometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# The principal launch calculation

Proofs of the specification: `carry`, `launch`.

After power estimates and comparison in `Casting` (ending with
`Score.predicted` in Geometry), finish the row proof:

* `Play`: rates converting between phase-corrected derivative and
  linear term. Candidate leading expression from predicted forcing.
  Exact identities for pushing to integration.
* `SetUp`: bootstrap and conversion for the final wave. Thus get
  approximation on overlap and smallness away. Prove rapid and
  integral claims.
* Assemble.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast

set_option autoImplicit false

-- begin internal

section
namespace Derivation
open ER

open Cell Fifth Scale
open Complex (I)
open scoped Matrix Matrix.Norms.Elementwise
open Finset (univ)

variable [Epoch] {N : ℕ}

namespace Play
variable [Cur] (r : Play N)

abbrev port := r.cell.port r.out
abbrev duct := r.cell.tube r.port
abbrev atTime (y : X 3) (t : ℝ) := r.cell.spot r.port t y

def top : CTenF := r.page univ r.topCharge

/-- Exact phase-corrected derivative divided by K. -/
def rush (x : X 4) := ν • along r.duct r.f r.n r.top x

def angle (x : X 4) := phase r.cell r.topCharge x

def leafSum (x : X 4) := ∑ i, r.leafAngle i x

def idealRate (x : X 4) : ℂ :=
  cis (r.angle x) * (2 * I * r.n * ((r.A.invOmega x : ℂ)^2 * r.A.rate r.out))

def rays (x : X 4) (i : Fin N) :=
  pullSymℂ (r.map x).inv (nominalIn r.cell (r.leaf i) (r.u (r.leaf i)) x)

/-- Predicted rush on resonance. -/
def burst (x : X 4) :=
  (κ^N * (I/2 * r.n / r.A.rate r.out * cis (r.leafSum x - r.angle x))) •
    pullSymℂ (r.map x) (Plane.fire r.collision (r.rays x))

theorem kindle (hok : r.collision.Ok) (x : X 4) :
    Plane.fire r.collision (r.incident x) =
      (cis (r.leafSum x) * κ^N) • Plane.fire r.collision (r.rays x) := by
  have e : r.incident x = fun i => (cis (r.leafAngle i x) * κ) • r.rays x i :=
    funext fun i => pullSymℂ_smul _ _ _
  obtain ⟨m, h⟩ := Plane.multilinear hok
  rw [e, h, m.map_smul_univ]
  simp [Finset.prod_mul_distrib, cis, leafSum, Finset.mul_sum, Complex.exp_sum]

omit [Epoch] [Cur] in
theorem prefactor (a b n w k R : ℂ) (ne : R ≠ 0) :
    a * (2 * I * n * (w^2 * R)) * (k * (I/2 * n/R * b)) =
      -((n*w)^2 * (a*b*k)) := by
  linear_combination
    a * (2 * I * n * w^2) * k * b * mul_div_cancel₀ (I/2 * n) ne +
    (n*w)^2 * (a*b*k) * Complex.I_sq

theorem balance (hok : r.collision.Ok) (h : r.A.rate r.out ≠ 0) (x : X 4) :
    r.idealRate x • r.burst x = -(r.flash x) := by
  rw [burst, smul_smul, flash, r.kindle hok, pullSymℂ_smul, smul_smul, ←neg_smul]
  refine congrArg (· • _) ?_
  have e := cis_add (r.angle x) (r.leafSum x - r.angle x)
  rw [add_sub_cancel] at e
  rw [e, idealRate, scale]
  exact prefactor _ _ _ _ _ _ (by exact_mod_cast h)

def rest (t : ℝ) (y : X 3) := r.n * shift r.duct r.f t r.cell.hi y

theorem rest_add (x : X 4) :
    r.rest (r.duct.time x) (r.duct.labels x) + (r.leafSum x - r.angle x) =
      r.n * (mismatch r.cell r.row x + shiftSum r.cell r.row r.f x) := by
  let a (i : Fin N) := (Far.sign i : ℝ) * (tube r.cell (r.leaf i)).phase x
  let b (i : Fin N) :=
    let d := tube r.cell (r.leaf i)
    (Far.sign i : ℝ) * shift d r.f r.cell.lo (d.time x) (d.labels x)
  have e : r.leafSum x = r.n * K.val * (∑ i, a i) + r.n * (∑ i, b i) := by
    rw [leafSum, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [leafAngle, leafCharge, phase, freq, Int.cast_mul, a, b, tube, leafPort]
    ring
  rw [e, rest, angle]
  change _ + (_ - r.n * K.val * r.duct.phase x) =
    r.n * (K.val * ((∑ i, a i) - r.duct.phase x) +
      ((∑ i, b i) + shift r.duct r.f (r.duct.time x) r.cell.hi (r.duct.labels x)))
  ring

/-- Push to virtual exit trace and remove input normalization. -/
def push (y : X 3) (t : ℝ) (w : Ten ℂ) :=
  ((κ^N)⁻¹ * cis (r.rest t y)) • (sailMap r.duct t r.cell.center y *ᵥ w)

def transfer (y : X 3) (t : ℝ) :=
  kernel r.cell r.port r.f r.n r.top y r.cell.hi r.cell.center t

/-- Exact integral kernel with all normalizations. -/
def normalized (y : X 3) (t : ℝ) :=
  ((κ^N)⁻¹ * ν) • r.transfer y t

def target (x : X 4) :=
  source r.cell r.row r.L r.A r.n r.f r.u x

theorem push_rush (y : X 3) (t : ℝ) :
    r.push y t (r.rush (r.atTime y t)) = r.normalized y t := by
  rw [push, rush, normalized, transfer, kernel, Matrix.mulVec_smul, smul_smul, smul_smul,
    mul_right_comm _ _ ν]
  rfl

theorem push_burst (h : κ^N ≠ 0) (x : X 4) :
    r.push (r.duct.labels x) (r.duct.time x) (r.burst x) = r.target x := by
  rw [push, burst, Matrix.mulVec_smul, smul_smul]
  simp only [target, source, ←rest_add, cis_add]
  congr 1
  rw [mul_comm (κ^N)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  ac_rfl

def effort (x : X 4) :=
  (low r.f x).lin (input r.cell r.topCharge r.top x)

def actualRate := rate r.cell r.port r.n

end Play

variable [BeamOK] {e : ℝ} {r : ℋ (Play N)} {x : ℋ (X 4)}

namespace SetUp
open scoped Dominance Price
variable (h : SetUp e r)
include h

/-! ## From forcing to rush estimates -/

theorem forced (hx : (view r.cell).has x) :
    (CloseBy r x → Close (prec e) 0 (r.effort x) (-r.flash x)) ∧
    (¬ CloseBy r x → K.Negl (r.effort x)) := by
  obtain ⟨q, s⟩ := h.selects
  have m : Score e r q := ⟨h, s⟩
  have a : K.Negl (r.effort x + r.sourceTerm q x) :=
    h.admits.equation s hx h.full h.top_stamp
  constructor <;> intro hn
  · have p := m.predicted hn
    refine .of_bd p.right.neg h.prec_nonpos (((a _).sub p.bd).congr ?_)
    evt []; abel
  · exact (a.sub (m.away hx hn)).congr (.all (add_sub_cancel_right ..))

theorem top_signal : Signal e r.cell r.port r.n r.f r.top 0 :=
  h.admits.at_new h.out_mem h.tone h.top_stamp

theorem spend : Forces r.cell r.port r.n r.f r.top (1-1) := by
  intro x hx
  rw [elapsed_zero hx, sub_self, add_zero]
  by_cases hn : CloseBy r x
  · exact ((h.forced hx).1 hn).left
  · exact (h.forced hx).2 hn _

/-- Now have bootstrap bounds, invoke harmonic expansion. -/
theorem convert_rate (hx : (view r.cell).has x) :
    K.Bd (prec e) (r.actualRate x • r.rush x - r.effort x) := by
  have s := h.top_signal
  have b := s.price (s.budget (fun _ => Bd.zero) h.spend) hx
  rw [elapsed_zero hx, add_zero] at b
  have : Ladder := inferInstance
  refine ((harmonic hx s.port h.tone h.lf b).neg.mono (by unfold prec; price)).congr ?_
  evt []
  rw [neg_sub, mul_comm ν, mul_smul]; rfl

theorem mag (hx : (view r.cell).has x) : K.Mag 0 (r.actualRate x) :=
  rate_mag hx h.out_port h.tone

theorem miss (hx : (view r.cell).has x) (hn : ¬ CloseBy r x) :
    K.Bd (prec e) (r.rush x) := by
  have d := (h.convert_rate hx).add ((h.forced hx).2 hn _)
  simp only [sub_add_cancel] at d
  dominance only [d, h.mag hx]

theorem rate_gap (hn : CloseBy r x) :
    Close (prec e) 0 (r.actualRate x) (r.idealRate x) := by
  let y : ℋ ℝ := speed r.duct x - r.A.invOmega x ^ 2 * r.A.rate r.out
  have d : K.Bd (-0.99) y := (h.site hn).time h.out_slot
  have g : K.Bd (-0.99) (cis (r.angle x) * (2 * I * r.n * y)) := by
    dominance only [cis_mag (r.angle x), tone_complex h.tone, d]
  refine h.approx (h.mag (h.here hn)).bd (g.congr ?_)
  evt []
  dsimp only [y]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, mul_sub, mul_sub]
  rfl

/-- Convert predicted forcing into predicted rush by division. -/
theorem accuracy (hn : CloseBy r x) :
    K.Bd (prec e) (r.rush x - r.burst x) := by
  have hx := h.here hn
  have site := h.site hn
  have hr := site.rate h.out_slot
  have mag : K.Mag 0 (r.idealRate x) := by
    unfold Play.idealRate
    constructor <;>
      dominance only [cis_mag (r.angle x), tone_complex h.tone, site.invOmega, hr]
  refine (Close.divide (h.mag hx) mag (h.rate_gap hn) ?_).bd
  have p := (h.forced hx).1 hn
  refine (Close.of_bd p.left h.prec_nonpos (h.convert_rate hx)).trans (p.congr (.all rfl) ?_)
  evt [h.reg.ok, hr.lo.ne_zero] with ok hr
  rw [r.balance ok hr]

/-! ## Readout -/

theorem loss : K.Bd 0.0000004 ((κ^N)⁻¹) := by
  refine (κmag.pow N).inv.bd.mono ?_
  rcases h.arity with a|a <;> rw [a] <;> norm_num

theorem gate_cut :
    Ev ((r.cell.outCut r.port).ref = r.cell.center ∧
        (r.cell.outCut r.port).vertex = r.port.birth) := by
  evt [cellNet, h.gate, h.wf] with _e hg hw
  rw [Play.port, Play.cell, (edge_gate_out hg hw.out_mem r.ep).cut, port_gate_out hg hw.out_mem]
  exact ⟨rfl, rfl⟩

variable {y : ℋ (X 3)} {t : ℋ ℝ}

theorem stop (hy : K.Bd (-a) y) :
    Stop r.cell r.port y r.cell.hi r.cell.center := by
  have s := last_stop h.out_port hy
  refine ⟨s.toPassage, hy, s.center_here, ?_⟩
  evt [s.close, h.gate_cut] with b c
  rw [←c.1]; exact b

theorem push_bd (hy : K.Bd (-a) y) (ht : Shorter r.cell r.cell.hi t)
    {w : ℋ (Ten ℂ)} (hw : K.Bd (prec e) w) :
    K.Bd (2*e - 0.98) (r.push y t w) := by
  have s := h.stop hy
  have d := s.leg ht
  rw [elapsed_zero s.at_view, elapsed_zero (s.shorter ht).at_view] at d
  have : Ladder := inferInstance
  exact ((h.loss.mul (cis_mag (r.rest t y)).bd).smul (bd_mv d hw)).mono
    (by unfold prec; price only)

theorem matches_source (hy : K.Bd (-a) y) :
    SourceMatch r.cell r.row r.L r.A r.n e r.f r.u y (r.normalized y) := by
  have s := h.stop hy
  constructor
  · evt [(h.top_signal.formula s).1] with c
    exact c.const_smul ((κ^N)⁻¹ * ν)
  · intro t ht hx
    change CloseBy r (r.atTime y t) at hx
    refine (h.push_bd hy ht (h.accuracy hx)).congr ?_
    evt [(s.shorter ht).back, (κmag.pow N).lo.ne_zero] with b k
    have d := r.push_burst k (r.atTime y t)
    change ((r.cell.tube r.port).back (r.atTime y t)) = _ at b
    rw [Duct.time, Duct.labels, b, show X.cons t y 0 = t from rfl,
      show X.tail (X.cons t y) = y from by funext i; simp [X.tail, X.cons]] at d
    change _ = r.normalized y t - r.target (r.atTime y t)
    rw [←d, ←r.push_rush]
    simp only [Play.push, Matrix.mulVec_sub, smul_sub]
  · intro t ht hx
    exact (h.push_bd hy ht (h.miss (s.shorter ht).at_view hx)).congr (.all (r.push_rush y t))

theorem value (hy : K.Bd (-a) y) :
    K.Negl (κ^N • r.op (H.val • y) - ∫ t in r.cell.lo..r.cell.hi, r.transfer y t) := by
  refine ((h.records _ hy).add (h.top_signal.formula (h.stop hy)).2).congr ?_
  evt [h.gate_cut] with b
  rw [Pi.smul_apply, exitY, toLocal.eq_def, free, b.1, b.2]
  simp only [ite_eq_left, Pi.zero_apply, Matrix.mulVec_zero, smul_zero, sub_zero]
  change (_ - _) + (_ - _) = _
  exact sub_add_sub_cancel ..

theorem integral (hy : K.Bd (-a) y) :
    K.Bd (2*e - 0.98) ((H.val / K.val) • r.op (H.val • y) -
      H.val • ∫ t in r.cell.lo..r.cell.hi, r.normalized y t) := by
  have hg : K.Bd a H.val := (K.pow_mag a).bd
  have d := hg.smul ((h.loss.mul ν_mag.bd).smul (h.value hy (2*e-a)))
  refine (d.mono (by price)).congr ?_
  evt [(κmag.pow N).lo.ne_zero] with k
  simp only [Play.normalized, intervalIntegral.integral_smul, smul_sub]
  rw [mul_comm _ ν, mul_smul ν, inv_smul_smul₀ k, ν_eq,
    ←Complex.ofReal_inv, Complex.coe_smul, smul_smul, ←div_eq_mul_inv]

theorem rapid : K.Rapid (e-a) (a-1-0.00001) r.op := by
  have d := h.records.rapid h.top_signal (fun _ => Bd.zero) h.spend
    ((h.law.rapid h.lf h.ripe).smul (κmag.pow N).bd)
  have : Ladder := inferInstance
  refine ((d.smul h.loss).mono le_rfl ?_).congr ?_
  · rw [duration_zero r]; price only
  · evt [(κmag.pow N).lo.ne_zero] with k; exact inv_smul_smul₀ k _

theorem launch : Launch r.g r.ep r.row r.A r.n e r.f r.u :=
  ⟨h.rapid, fun hy => ⟨_, h.matches_source hy, h.integral hy⟩⟩

end SetUp

/-! ## Discharging the specification -/

omit [Epoch] [BeamOK] in
theorem shaped {u : ℋ Far.Row} (hu : Ev (u.n = 3 ∨ u.n = 4)) :
    ∃ N : ℕ, ∃ l : ℋ (Fin N → Addr), Ev (u = ⟨N, l, u.out⟩) := by
  obtain ⟨N, e⟩ : ∃ N : ℕ, Ev (u.n = N) := by
    rcases Ev.or_iff.mp hu with a|b
    · exact ⟨_, a⟩
    · exact ⟨_, b⟩
  have f : Ev (∃ l, u = ⟨N, l, u.out⟩) := ?_
  exact ⟨N, Ev.exists_iff.mp f⟩
  evt [e]
  subst N; exact ⟨u.leaf, rfl⟩

end Derivation
end

-- end internal

open scoped EvRW
open ER Fifth Cell
open Cast.Derivation -- internal

variable [Epoch] [BeamOK]

/-- Single-leaf principal rule. -/
public theorem carry {c : ℋ Cell} (hc : Ev c.Ok) {b : ℋ Addr} (hb : Ev (b ∈ c.inputs))
    {n : ℋ ℤ} (hn : Tone n)
    {e p : ℝ} {f : ℋ LF} (hf : BeamLF e f)
    {u : ℋ Profile} (hu : K.Rapid (e-a) p u) :
    Carry c b n e p f u := /-impl-/ by
  let d := p - (20+duration c)
  let m : ℋ (Batch Unit) := ⟨fun _ => b, fun _ => n, fun _ => u, K.val ^ d⟩
  have g : Admits e c f m :=
    ⟨hc, hf, fun _ => hb, .all (fun _ => rfl), fun _ => hn, ⟨_, K.pow_mag d⟩,
      fun _ => (hu.smul (K.pow_mag d).bd).mono le_rfl (by unfold d; linarith only)⟩
  exact unit_carry g hu

/-- Principal rule for row launch. -/
public theorem launch {g : ℋ Gate} (hg : OnBoard g) (j : ℋ ℤ)
    {r : ℋ Far.Row} (hr : Ev (g.HasRow r))
    {A : ℋ Frame}
    (ha : ∀ x : ℋ (X 4), (view (gate g j)).has x → Match g j x A)
    {n : ℋ ℤ} (hn : Tone n)
    {e : ℝ} {f : ℋ LF} (hf : BeamLF e f)
    {u : ℋ (Addr → Profile)} (hu : Ripe r e 0 u) :
    Launch g j r A n e f u := /-impl-/ by
  obtain ⟨N, l, k⟩ := shaped ((row_wf hg hr).mono fun w => w.arity)
  evrw [k]
  evrw [k] at hu
  evrw [k] at hr
  have m : SetUp e (Play.mk g j l r.out n f u A) := ⟨hg, hr, ha, hf, hn, hu⟩
  exact m.launch

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast
