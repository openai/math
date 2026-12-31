module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Glass

/-!
# Normalization of the plane Einstein calculation

Work at a **fixed** positive compact depth z; perform a complex
block-diagonal change of basis and rescale both metric and nilpotents.
This yields precisely the canonical panel (`Plane.Change`) and its
readiness conditions from actual horizontal constraints (`Session.Solves`
of `Plane.Bridge`). No differentiation of the change of basis here;
we're acting algebraically on the two-jet at z.

The resulting screen-blocks vary regularly up to the wall: the
normalization extracts one or two vanishing factors and **demodulates**
each leaf. We relate their dot derivatives to the velocities in the
panel, thus taking into account the depth dependence of the changes.

We then derive the ODEs. See `Plane.Source` (overview), and here:
* `Session.leaf_step`: the constraints imply the algebraic normal form
  and the ODE for a single leaf; similarly `Polyphony.pair_step`.
* `Polyphony.force`: cubic answer in terms of the solutions.
* `Session.u_eq`: solution for a single leaf.
* As a corollary we can do the uniqueness part and trace constraint of the
  plane calculation here: `makeZeroTheory`.

From the polarization ODEs extract a two-dimensional
memory driven by the trilinear source. See `Plane.Source` for
definitions. The memory variables here are M, N. They use the
pair-solution **corrections** q (what remains after taking out
a local bilinear term) and the leaf polarizations u. They have the same
scalar homogeneous part in their dot ODE; we solve by integrating
from the wall (the integrating factor vanishes there).

We conclude `Plane.KernelTheory`: cubic Einstein = kernel on a Fourier mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix

open Set ZoomCalc
namespace Score

variable [Zoom]

lemma dye_ne {x : K} (h : x ≠ 0) : (x : KC) ≠ 0 := mt (KC.ofK_eq_zero x).mp h

lemma square_KC (x : KC) : ∃ y : KC, y ^ 2 = x := by
  have realPart (x : KC) (hx : x.re ≠ 0) : ∃ y : KC, y ^ 2 = x := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨KC.I * (-x).sqrt, by rw [mul_pow, KC.I_sq, KC.sq_sqrt (by simpa)]; ring⟩
    · exact ⟨_, KC.sq_sqrt h⟩
  by_cases hr : x.re ≠ 0
  · exact realPart x hr
  push Not at hr
  by_cases hi : x.im = 0
  · exact ⟨0, by ext <;> simp [hr, hi]⟩

  obtain ⟨a, ha⟩ := realPart (1 + KC.I) (by simp)
  obtain ⟨b, hb⟩ := realPart (x * ((2 : K)⁻¹ : K) * (1 - KC.I)) (by simp [hr, hi, -KC.ofK_inv])
  refine ⟨a * b, ?_⟩
  rw [mul_pow, ha, hb]
  push_cast
  linear_combination -x / 2 * KC.I_sq

lemma tau_ne : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (dye_ne K.pi_pos.ne')) KC.I_ne_zero

/-- Shares of total phase apportioned to each leaf. -/
def share : Fin 3 → K := ![2 - K.sqrt 2, K.sqrt 2 - 1, 0]

lemma share_sum : share 0 + share 1 + share 2 = 1 := by simp [share]; ring

lemma share_neg (i) : -share (i + 1) + -share (i + 2) = share i - 1 := by
  fin_cases i <;> simp [share] <;> ring

lemma absSlope_sq : slope 0 ^ 2 = 2 - K.sqrt 2 := by
  have h := K.sqrt_pos.mpr (show (0 : K) < 2 by norm_num)
  rw [slope, ite_eq_left rfl, K.sq_sqrt (by positivity)]
  field_simp
  linear_combination K.sq_sqrt (show (0 : K) ≤ 2 by norm_num)

lemma wave_share {t d : KC} (h : t ^ 2 = 2 * (2 - inkC.s) * d) :
    inkC.drift t = d ∧ ∀ i, inkC.phase t i = share i * d := by
  have sq := inkC_ok.sq
  constructor
  · rw [Ink.drift, inkC_ok.half, mul_assoc, ← pow_two, h]
    linear_combination - d / 2 * sq
  intro i
  fin_cases i <;> simp [Ink.phase, Ink.ri, side, share, ← inkC_s, inkC_ok.half]
  · linear_combination h / 2
  · linear_combination inkC.s / 4 * h - d / 2 * sq

namespace Session
variable (s : Session)

/-- τ times the common multiplier of all the frequencies. -/
def roll := tau * s.σ
def uAxis := s.roll⁻¹
def yScale (z) := (square_KC (s.uAxis / Lt z)).choose
/-- Overall metric scaling. -/
def level (z) := s.roll / Lt z

def turntable (z) :=
  diag s.uAxis (rate s.t z) (s.yScale z • castSq (frame s.t s.e z))

def turnback (z) :=
  diag s.roll (rate s.t z : KC)⁻¹ ((s.yScale z)⁻¹ • castSq (co s.t s.e z))

/-- normalized transverse frequency -/
def tilt (z) :=
  s.roll * (G.slope 0) * s.k.sqrt * s.yScale z * (len s.t s.e z)

/-- dot-log-derivative of `song 1` -/
def drift (z) :=
  s.level z * s.k * (s.t.eta z s.e)

def song (a z : K) := KC.wave (a * s.σ * s.k * s.W z)

/-- scaling each nilpotent; the pair and cubic terms scale accordingly -/
def mark (z : K) (i : Fin 3) : KC := Lt z * s.song (-share i) z

def peel (r : Row) (z : K) := r.pick
  (fun i => s.song (-share i) z / Lt z) (fun i => s.song (share i - 1) z)

def tempo (z) := castScale (scale s.t s.e z)

def panel (z : K) : Panel KC :=
  ⟨inkC, s.tempo z, s.tilt z, (s.patch z).act (s.turntable z) (s.level z) (s.mark z)⟩

variable {z : K}

lemma roll_ne : s.roll ≠ 0 := mul_ne_zero tau_ne (dye_ne s.hσ)

lemma y_sq (z) : s.yScale z ^ 2 = s.uAxis / Lt z := (square_KC _).choose_spec

lemma y_mul (z) : s.level z * s.yScale z ^ 2 = ((Lt z : KC) ^ 2)⁻¹ := by
  rw [level, s.y_sq, uAxis, div_mul_div_comm, mul_inv_cancel₀ s.roll_ne]
  simp [sq]

lemma song_wall (a) : s.song a 0 = 1 := by simp [song, s.lens.zero]

lemma song_zero (z) : s.song 0 z = 1 := by simp [song]

lemma song_add (a b z) : s.song (a + b) z = s.song a z * s.song b z := by
  simp [song, add_mul, KC.wave_add]

lemma song_ne (a z) : s.song a z ≠ 0 := KC.wave_ne_zero _

lemma song_gloss [ArcTheory] [ElemTheory] (a) : Gloss s.Z (s.song a) :=
  ((Gloss.const _).mul s.lens.gloss).wave

section
variable (hz : z ∈ Ioc 0 s.Z)
include hz

lemma site : Site s.t z := s.span.site (Ioc_subset_Icc_self hz)

lemma L_ne : (Lt z : KC) ≠ 0 := dye_ne ((s.site hz).Lt_pos hz.1).ne'

lemma rate_ne : rate s.t z ≠ 0 := (s.site hz).rate_ne hz.1

lemma level_ne : s.level z ≠ 0 := div_ne_zero s.roll_ne (s.L_ne hz)

lemma mark_ne (i) : s.mark z i ≠ 0 :=
  mul_ne_zero (s.L_ne hz) (s.song_ne _ _)

lemma factor_ne (r : Row) : r.factor (s.mark z) ≠ 0 := by
  cases r
  · exact s.mark_ne hz _
  · exact mul_ne_zero (s.mark_ne hz _) (s.mark_ne hz _)

lemma y_ne : s.yScale z ≠ 0 := by
  have h : s.yScale z ^ 2 ≠ 0 := by
    rw [s.y_sq]
    exact div_ne_zero (inv_ne_zero s.roll_ne) (s.L_ne hz)
  exact fun e => h (by rw [e]; norm_num)

lemma inverse : s.turntable z * s.turnback z = 1 := by
  rw [turntable, turnback, uAxis, diag_mul, inv_mul_cancel₀ s.roll_ne,
    mul_inv_cancel₀ (dye_ne (s.rate_ne hz)), smul_mul_assoc, mul_smul_comm,
    smul_inv_smul₀ (s.y_ne hz), ← map_mul, (s.site hz).mul_co, map_one, diag_one]

lemma tilt_sq :
    s.tilt z ^ 2 = 2 * (2 - inkC.s) * s.drift z := by
  rw [tilt, drift, (s.site hz).eta, mul_pow, mul_pow, mul_pow, mul_pow,
    ← KC.ofK_pow, absSlope_sq, ← KC.ofK_pow, K.sq_sqrt s.hk, s.y_sq, level, uAxis,
    inkC_s]
  push_cast
  field_simp [s.roll_ne]

lemma drift_eq : inkC.drift (s.tilt z) = s.drift z :=
  (wave_share (s.tilt_sq hz)).1

lemma phase_eq (i) : inkC.phase (s.tilt z) i = share i * s.drift z :=
  (wave_share (s.tilt_sq hz)).2 i

lemma peel_eq (r : Row) :
    s.peel r z = (s.level z * r.factor (s.mark z)) * s.yScale z ^ 2 := by
  rw [mul_right_comm, s.y_mul]
  cases r <;> simp only [peel, Row.pick, Row.factor, mark]
  · field_simp [s.L_ne hz]
  · rw [← share_neg, s.song_add]; field_simp [s.L_ne hz]

lemma mark_tip :
    (s.mark z 0 * s.mark z 1 * s.mark z 2) * s.yScale z ^ 2 =
      s.uAxis * (Lt z : KC) ^ 2 * s.song (-1) z := by
  rw [s.y_sq, show (-1 : K) = -share 0 + -share 1 + -share 2 by
    linear_combination share_sum, s.song_add, s.song_add]
  unfold mark
  field_simp [s.L_ne hz]

variable [ArcTheory]

lemma has_W :
    HasDifZ s.W z (rate s.t z) (s.t.eta z s.e / Lt z) := by
  refine (has_scale ((s.lens.gloss.hol z (Ioc_subset_Icc_self hz)).hasDifZ 1)
    (rate s.t z)).congr_value ?_
  rw [s.lens.der _ (Ioc_subset_Icc_self hz), smul_eq_mul, rate, Lt]
  field_simp [(s.site hz).shift, (s.site hz).chi_pos.ne']

variable [ElemTheory]

lemma has_song (a) :
    HasDifZ (s.song a) z (rate s.t z) (a * s.drift z * s.song a z) := by
  refine ((HasDifZ.const (a * s.σ * s.k)).mul (s.has_W hz)).wave.congr_value ?_
  unfold song drift level roll tau
  push_cast
  ring

lemma has_peel (r) :
    HasDifZ (s.peel r) z (rate s.t z) (-(s.panel z).phase r * s.peel r z) := by
  cases r with
  | leaf i =>
    change HasDifZ (fun y => s.song (-share i) y / Lt y) z _
      (-((ell s.t z : KC) + inkC.phase (s.tilt z) i) * (s.song (-share i) z / Lt z))
    refine ((s.has_song hz _).div (dif_wash ((s.site hz).Lt_has hz.1)) (s.L_ne hz)).congr_value ?_
    rw [s.phase_eq hz, KC.ofK_neg, KC.ofK_mul]
    field_simp [s.L_ne hz]
    ring
  | pair i =>
    change HasDifZ (s.song (share i - 1)) z _
      (-(inkC.drift (s.tilt z) - inkC.phase (s.tilt z) i) * s.song (share i - 1) z)
    refine (s.has_song hz _).congr_value ?_
    rw [s.drift_eq hz, s.phase_eq hz, KC.ofK_sub, KC.ofK_one]; ring

end
end Session

/-! ## Background to canonical form -/

lemma osc_dye {q : RJet K} (h : q.Osc 0) :
    (q.map (algebraMap K KC)).Osc 0 where
  d {i} hi := by
    change castSq (q.d i) = _
    simp [h.d hi]
  left {i} j hi := by
    change castSq (q.dd i j) = _
    simp [h.left _ hi]
  right {j} i hj := by
    change castSq (q.dd i j) = _
    simp [h.right _ hj]
  uu := by
    change (q.dd 1 1 0 0 : KC) = 0
    rw [h.uu]; simp

lemma dye_rosen (a X) :
    castSq (rosen a X) = rosen (a : KC) (castSq X) := by
  apply Matrix.ext; simp [castSq_apply, rosen_eq, forall_four]

namespace Session
variable (s : Session) {z : K}

local notation "p" => s.level z
local notation "r" => rate s.t z
local notation "A" => s.turntable z
local notation "P" => s.panel z

lemma yy_turn (X) :
    yy (pull A X) = s.yScale z ^ 2 • toFrame s.t s.e z (yy X) := by
  rw [turntable, yy_diag, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, pow_two, toFrame_apply]

lemma rosen_turn (a X) :
    p • pull A (castSq (rosen a X)) =
      rosen (p * (s.uAxis * a * r)) (((Lt z : KC) ^ 2)⁻¹ • castSq (inFrame s.t s.e z X)) := by
  rw [dye_rosen, turntable, diag_rosen, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← pow_two, rosen_smul, smul_smul, s.y_mul,
    cast_inFrame, toFrame_apply]

variable (hz : z ∈ Ioc 0 s.Z)
include hz

lemma cross_turn : p * (s.uAxis * cross s.t z * r) = -1 := by
  unfold level uAxis cross rate Lt
  push_cast
  field_simp [s.roll_ne, dye_ne (s.sin_ne hz), dye_ne (s.site hz).chi_pos.ne', dye_ne (s.site hz).shift]

lemma root_g : (P).p.root.g = Unroll.mink := by
  change p • pull A (castSq (s.t.metric (mid z))) = _
  rw [metric_eq, mid_axle, s.rosen_turn, s.cross_turn hz, s.span.bulk_inFrame hz, castSq_smul,
    map_one, KC.ofK_pow, inv_smul_smul₀ (pow_ne_zero _ (s.L_ne hz)), mink_eq]

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

lemma root_osc : (P).p.root.Osc 0 := by
  have h := osc_dye (osc_metric s.span hz)
  change ((s.patch z).root.act A p).Osc 0
  rw [← Matrix.zero_vecMul A]
  exact osc_act _ _ _ _ h

lemma root_v : ∃ d, (P).p.root.d 1 = rosen d (s.tempo z).step := by
  change ∃ d, ((s.patch z).root.act A p).d 1 = _
  rw [turntable, RJet.act_v]
  let a := r * difZ (cross s.t) z 1
  refine ⟨p * (s.uAxis * a * r), ?_⟩
  change (p * (r : KC)) • pull A (castSq (EE.Spot.dm s.t.metric (mid z) 1)) = _
  rw [dm_metric_1 s.span hz, mul_smul, ← pull_smul, ← castSq_smul, rosen_smul, s.rosen_turn,
    s.span.bulk_vel hz, castSq_smul, KC.ofK_pow, inv_smul_smul₀ (pow_ne_zero _ (s.L_ne hz)),
    cast_step]
  rfl

lemma setup : (P).SetUp where
  ok := inkC_ok
  root := by
    obtain ⟨d, hd⟩ := s.root_v hz
    rw [Panel.bg, hd, uv_rosen]
    exact RJet.ground (s.root_osc hz) (s.root_g hz) hd

end Session

/-! ## Symbols -/

lemma symbol_neg (v) : symbol (-v) = -symbol v := by
  funext i; simp [symbol]

lemma dye_lambda (i) : (lambda i : KC) = inkC.r i := by
  fin_cases i <;> simp [lambda, Ink.r, inkC_s]

lemma aim_cast {e : Col 2 K} {X : Sq 2 K} {a : K} (h : e ᵥ* X = ![a, 0]) :
    (fun i => (e i : KC)) ᵥ* castSq X = ![(a : KC), 0] := by
  funext j
  rw [show ((fun i => (e i : KC)) ᵥ* castSq X) j = ((e ᵥ* X) j : KC) by
    simp [Matrix.vecMul, dotProduct, castSq_apply, Fin.sum_univ_two]]
  rw [h]; fin_cases j <;> simp

namespace Session
variable (s : Session) {z : K}

lemma leaf_symbol (i) :
    symbol (s.carrier (.leaf i)) =
      point (s.roll * inkC.r i) 0
        ((s.roll * G.slope i * s.k.sqrt) • fun j => (s.e j : KC)) := by
  funext j
  simp only [carrier, Row.pick, freq, symbol, roll]
  fin_cases j <;> simp [point_vec, dye_lambda] <;> ring

lemma side_tilt (i) :
    s.yScale z * (s.roll * G.slope i * s.k.sqrt * len s.t s.e z) =
      side (s.tilt z) i := by
  fin_cases i <;> simp [G.slope, side, tilt] <;> ring

variable (hz : z ∈ Ioc 0 s.Z)
include hz

lemma leaf_turn (i) :
    symbol (s.carrier (.leaf i)) ᵥ* s.turntable z =
      ![inkC.r i, 0, side (s.tilt z) i, 0] := by
  rw [s.leaf_symbol, turntable, diag_vecMul, Matrix.vecMul_smul, Matrix.smul_vecMul,
    aim_cast ((s.site hz).aim _), mul_right_comm, uAxis, mul_inv_cancel₀ s.roll_ne]
  simp [point_vec, side_tilt]

lemma symbol_turn (r) :
    symbol (s.carrier r) ᵥ* s.turntable z =
      ![(s.panel z).carrier r, 0, (s.panel z).beam r, 0] := by
  cases r with
  | leaf i => exact s.leaf_turn hz i
  | pair i =>
    rw [show s.carrier (.pair i) = -s.carrier (.leaf i) by exact smul_neg _ _,
      symbol_neg, Matrix.neg_vecMul, s.leaf_turn hz]
    change _ = ![-inkC.r i, 0, -side (s.tilt z) i, 0]
    funext j; fin_cases j <;> simp

/-! ## Constraints -/

local notation "P" => s.panel z

omit hz in
lemma row_turn (r) :
    (P).row r =
      ((s.patch z).row r).act (s.turntable z) (s.level z * r.factor (s.mark z)) := by
  cases r <;> rfl

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

lemma unit : IsUnit (s.patch z).bundle.g.det := (s.good hz).unit

lemma row_g (r) :
    ((P).row r).g =
      (s.level z * r.factor (s.mark z)) • pull (s.turntable z) (loud (s.amp r) z) := by
  rw [s.row_turn, ← (s.lit_row hz r).g]; rfl

omit hz [ArcTheory] [ElemTheory] [Cal.ZoomTheory] in
lemma row_v (r) :
    ((P).row r).d 1 =
      (s.level z * r.factor (s.mark z)) •
        pull (s.turntable z) ((rate s.t z : KC) • ((s.patch z).row r).d 1) := by
  rw [s.row_turn, turntable, RJet.act_v, pull_smul, mul_smul]

lemma amp_zero {r} (h : ((P).row r).g = 0) : s.amp r z = 0 := by
  rw [s.row_g hz] at h
  have a := zero_of_pull (s.inverse hz) ((smul_eq_zero_iff_right
    (mul_ne_zero (s.level_ne hz) (s.factor_ne hz r))).mp h)
  exact (smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero 2 (dye_ne (s.sin_ne hz))))).mp a

lemma rows_ein (r) :
    rows r (P).p.ein =
      r.factor (s.mark z) • pull (s.turntable z) (rows r (s.patch z).ein) :=
  Patch.ein_act_rows (s.inverse hz) (mul_inv_cancel₀ (s.level_ne hz)) (s.mark z)
    (s.patch z) (s.unit hz) r

lemma ready {r} (h : s.Solves r) : (P).Ready r where
  toSetUp := s.setup hz
  osc := by
    rw [← s.symbol_turn hz, s.row_turn]
    exact osc_act _ _ _ _ (s.lit_row hz r).osc
  g := by
    rw [s.row_g hz, ← (s.lit_row hz r).g]
    exact ((s.lit_row hz r).clean.diag_pull ..).smul _
  v := by
    rw [s.row_v]
    exact (((s.lit_row hz r).clean_d.smul _).diag_pull ..).smul _
  null := by
    rw [s.rows_ein hz]
    exact (((s.hh h hz).pull _ _ _).smul _).null

lemma cubic_frame :
    yy (cubic (P).p.ein) =
      (s.uAxis * (Lt z : KC) ^ 2 * s.song (-1) z) •
        toFrame s.t s.e z (yy (cubic (s.patch z).ein)) := by
  change yy (cubic ((s.patch z).act (s.turntable z) (s.level z) (s.mark z)).ein) = _
  rw [Patch.ein_act_cubic (s.inverse hz) (mul_inv_cancel₀ (s.level_ne hz)) _ _ (s.unit hz),
    yy_smul, s.yy_turn, smul_smul, s.mark_tip hz]

end Session

/-! ## Regular screen blocks -/

def yyL : Sq 4 KC →ₗ[K] Sq 2 KC where
  toFun := yy
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma stripSin_c {Z z : K} (hz : z ∈ Ioc 0 Z) {f : K → Sq 2 KC}
    (h : f 0 = 0) :
    stripSin f z = (z.sin : KC)⁻¹ • f z := by
  rw [stripSin_eq hz.1.ne' h, ← KC.ofK_inv]
  exact (algebraMap_smul KC _ _).symm

namespace Session
variable (s : Session)

def compact (r : Row) (z) := yy (s.amp r z)
def stripOne (r : Row) := stripSin (s.compact r)

def screen (r : Row) (z : K) := r.pick
  (fun i => (s.song (-share i) z * (chi z : KC)⁻¹) •
    toFrame s.t s.e z (s.stripOne (.leaf i) z))
  (fun i => s.song (share i - 1) z •
    toFrame s.t s.e z (stripSin (s.stripOne (.pair i)) z))

variable [ArcTheory] [ElemTheory]

lemma strip_gloss (r) : Gloss s.Z (s.stripOne r) :=
  stripSin_gloss s.span ((s.fair r).gloss.lin yyL)

lemma strip_zero (r) : s.stripOne r 0 = slopeAt (s.amp r) := by
  rw [stripOne, stripSin_zero]
  exact ((((s.fair r).gloss.hol _ s.span.lower).hasDifZ 1).linear yyL).difZ

lemma strip_pair (i) : s.stripOne (.pair i) 0 = 0 := by
  rw [s.strip_zero, s.slope]

lemma screen_gloss (r) : Gloss s.Z (s.screen r) := by
  cases r with
  | leaf i =>
    have h : Gloss s.Z (fun z => (chi z : KC)⁻¹) := by
      simp only [← KC.ofK_inv]
      exact (chi_gloss.inv (fun _ hz => (s.span.site hz).chi_pos.ne')).wash
    exact ((s.song_gloss _).mul h).csmul (gloss_toFrame s.span s.e (s.strip_gloss _))
  | pair i =>
    exact (s.song_gloss _).csmul (gloss_toFrame s.span s.e
      (stripSin_gloss s.span (s.strip_gloss _)))

lemma screen_wall (i) :
    s.screen (.leaf i) 0 =
      (chi 0 : KC)⁻¹ • toFrame s.t s.e 0 (slopeAt (s.amp (.leaf i))) := by
  rw [screen, Row.pick, s.song_wall, one_mul, s.strip_zero]

variable {z : K} (hz : z ∈ Ioc 0 s.Z)
include hz

omit [ArcTheory] [ElemTheory] in
lemma strip_eq (r) :
    s.stripOne r z = (z.sin : KC)⁻¹ • yy (s.amp r z) :=
  stripSin_c hz (s.fair r).val

lemma screen_eq (r) :
    s.screen r z = s.peel r z • toFrame s.t s.e z (yy (loud (s.amp r) z)) := by
  rw [loud, yy_smul, map_smul, smul_smul, screen, peel]
  cases r with
  | leaf i =>
    simp only [Row.pick, s.strip_eq hz, map_smul, smul_smul, Lt, KC.ofK_div]
    congr 1; field_simp [dye_ne (s.sin_ne hz)]
  | pair i =>
    simp only [Row.pick, stripSin_c hz (s.strip_pair i), s.strip_eq hz, map_smul, smul_smul]
    rw [← inv_pow, pow_two]

variable [Cal.ZoomTheory]
local notation "P" => s.panel z

lemma face_yy (r) : ((P).face r).yy = s.screen r z := by
  change yy ((P).row r).g = _
  rw [s.row_g hz, yy_smul, s.yy_turn, smul_smul, s.screen_eq hz, s.peel_eq hz]

lemma face_vel (r : Row) {B : K → Sq 2 KC} {B'}
    (hB : HasDifZ B z (rate s.t z) B') (he : EqOn (s.screen r) B (Ioc 0 s.Z)) :
    ((P).face r).vel =
      (P).e.vel ((P).face r).yy B' ((P).phase r) := by
  change yy (((P).row r).d 1) = _
  rw [s.row_v, yy_smul, s.yy_turn, smul_smul, ← s.peel_eq hz, s.face_yy hz, he hz]
  have h := s.lit_row hz r
  have hd : HasDifZ (loud (s.amp r)) z (rate s.t z)
      ((rate s.t z : KC) • ((s.patch z).row r).d 1) := by
    rw [h.d, show (rate s.t z : KC) • _ = rate s.t z • _ from algebraMap_smul KC _ _]
    exact has_scale (h.hol.hasDifZ 1) _
  exact vel_rule s.span s.e hz (hd.linear yyL) hB (s.has_peel hz r)
    (he.symm.trans (fun _ hy => s.screen_eq hy r))

end Session

/-! ## Linearity helpers -/

section
variable {R : Type} [Field R]

def polL : Sq 2 R →ₗ[R] Vec R where
  toFun := pol
  map_add' _ _ := by apply Prod.ext <;> simp [pol]; ring
  map_smul' _ _ := by apply Prod.ext <;> simp [pol]; ring

def hatL : Vec R →ₗ[R] Sq 2 R where
  toFun := hat
  map_add' _ _ := by
    apply Matrix.ext; simp [hat, form, Fin.forall_fin_two]; ring
  map_smul' _ _ := by
    apply Matrix.ext; simp [hat, form, Fin.forall_fin_two]

def JL : Vec R →ₗ[R] Vec R where
  toFun := J
  map_add' _ _ := by apply Prod.ext <;> simp [J]; ring
  map_smul' _ _ := by apply Prod.ext <;> simp [J]

def unitL : R →ₗ[R] Sq 2 R where
  toFun := unit
  map_add' _ _ := by apply Matrix.ext; simp [unit, form, Fin.forall_fin_two]
  map_smul' _ _ := by apply Matrix.ext; simp [unit, form, Fin.forall_fin_two]

def dotL : Vec R →ₗ[R] Vec R →ₗ[R] R :=
  LinearMap.mk₂ R dot (by intros; simp [dot]; ring) (by intros; simp [dot]; ring)
    (by intros; simp [dot]; ring) (by intros; simp [dot]; ring)

namespace Ink
variable (k : Ink R)

def gradL (i : Fin 3) (z : Vec R) : Vec R →ₗ[R] Vec R →ₗ[R] Vec R :=
  let f j := (LinearMap.lsmul R (Vec R)).comp (k.alpha j • dotL z)
  (k.alpha i • dotL).compr₂ (LinearMap.id.smulRight z) + f (i + 1) + (f (i + 2)).flip

def pedestalL (i : Fin 3) : Vec R →ₗ[R] Vec R →ₗ[R] Sq 2 R :=
  (k.trace i • dotL).compr₂ unitL + ((-k.ri i) • k.gradL i (1, 0)).compr₂ hatL

omit [Zoom] in
lemma pedestalL_apply (i x y) :
    k.pedestalL i x y = k.pedestal i x y := rfl

end Ink
end

/-! ## From constraints to ODEs -/

namespace Session

variable (s : Session)

/-- Regular polarization amplitudes for leaves. -/
def u (z : K) (i : Fin 3) := pol (s.screen (.leaf i) z)

def pedestal (z : K) (i : Fin 3) :=
  inkC.pedestal i (s.u z (i + 1)) (s.u z (i + 2))

/-- Regular polarization amplitudes for pairs,
with a bilinear correction already subtracted off. -/
def q (z : K) (i : Fin 3) :=
  pol (s.screen (.pair i) z - s.pedestal z i)

def du (z : K) (i : Fin 3) :=
  inkC.spin (s.tempo z) (s.u z i)
def dq (z : K) (i : Fin 3) :=
  inkC.rhs (s.tempo z) (s.tilt z) i
    (s.u z (i + 1)) (s.u z (i + 2)) (s.q z i)

variable [ArcTheory] [ElemTheory] {z : K}

lemma u_gloss (i) : Gloss s.Z (fun z => s.u z i) :=
  (s.screen_gloss _).lin (polL.restrictScalars K)

lemma pedestal_gloss (i) : Gloss s.Z (fun z => s.pedestal z i) :=
  (s.u_gloss _).bilin (s.u_gloss _) ((inkC.pedestalL i).restrictScalars₁₂ K K)

lemma q_gloss (i) : Gloss s.Z (fun z => s.q z i) :=
  ((s.screen_gloss _).sub (s.pedestal_gloss i)).lin (polL.restrictScalars K)

variable [Cal.ZoomTheory]

local notation "P" => s.panel z

section
variable (hz : z ∈ Ioc 0 s.Z)
include hz

lemma panel_u : (P).u = s.u z := by
  ext1; rw [Panel.u, s.face_yy hz]; rfl

lemma panel_du : (P).du = s.du z := by
  ext1; rw [Panel.du, s.panel_u hz]; rfl

lemma panel_pedestal : (P).pedestal = s.pedestal z := by
  ext1; rw [Panel.pedestal, s.panel_u hz]; rfl

lemma panel_q : (P).q = s.q z := by
  ext1; rw [Panel.q, s.face_yy hz, s.panel_pedestal hz]; rfl

lemma panel_dq : (P).dq = s.dq z := by
  ext1; rw [Panel.dq, s.panel_u hz, s.panel_q hz]; rfl

end

omit [ElemTheory] [Cal.ZoomTheory] in
lemma extend {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    {f g : K → A} (hf : Gloss s.Z f) (hg : Gloss s.Z g)
    (e : EqOn f g (Ioc 0 s.Z)) : EqOn f g (Icc 0 s.Z) := by
  intro z hz
  obtain ⟨p, h⟩ := interval_germ s.pos hz (hf.hol z hz) (hg.hol z hz) e
  exact h (by simp)

section
variable {i : Fin 3} (h : s.Solves (.leaf i))
include h

lemma leaf_screen :
    EqOn (s.screen (.leaf i)) (fun z => hat (s.u z i)) (Ioc 0 s.Z) := by
  intro z hz
  rw [← s.face_yy hz, (s.ready hz h).leaf_screen, s.panel_u hz]

lemma trace_slope :
    (Tint.wash ((s.t.H 0)⁻¹) * slopeAt (s.amp (.leaf i))).trace = 0 := by
  have e := s.extend (s.screen_gloss _)
    ((s.u_gloss i).lin (hatL.restrictScalars K)) (s.leaf_screen h) s.span.lower
  change s.screen (.leaf i) 0 = hat (s.u 0 i) at e
  have ht := congrArg Matrix.trace e
  have a := s.span.site s.span.lower
  rw [s.screen_wall, hat_trace, Matrix.trace_smul, a.trace_toFrame, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (dye_ne a.chi_pos.ne'))

lemma leaf_step (hz : z ∈ Ioc 0 s.Z) :
    (P).Done (.leaf i) ∧
    HasDifZ (fun y => s.u y i) z (rate s.t z) (s.du z i) := by
  have d := ((s.u_gloss i).hol z (Ioc_subset_Icc_self hz)).hasDifZ (rate s.t z)
  have v := s.face_vel hz _ (d.linear (hatL.restrictScalars K)) (s.leaf_screen h)
  obtain ⟨a, e⟩ := (s.ready hz h).leaf_done v
  rw [s.panel_du hz] at e
  exact ⟨a, d.congr_value e⟩

end

variable {s} {sl : Slopes}

namespace Polyphony

variable (h : s.Polyphony sl)
include h

lemma done_leaf (hz : z ∈ Ioc 0 s.Z) (i) : (s.panel z).Done (.leaf i) :=
  (s.leaf_step (h.solves _) hz).1

lemma has_u (hz : z ∈ Ioc 0 s.Z) (i) :
    HasDifZ (fun y => s.u y i) z (rate s.t z) (s.du z i) :=
  (s.leaf_step (h.solves _) hz).2

lemma has_pedestal (hz : z ∈ Ioc 0 s.Z) (i) :
    HasDifZ (fun y => s.pedestal y i) z (rate s.t z) ((s.panel z).dp i) := by
  rw [Panel.dp, s.panel_du hz, s.panel_u hz]
  exact (h.has_u hz _).bilinear (h.has_u hz _) ((inkC.pedestalL i).restrictScalars₁₂ K K)

lemma pair_screen (i) :
    EqOn (s.screen (.pair i)) (fun z => s.pedestal z i + hat (s.q z i)) (Ioc 0 s.Z) := by
  intro z hz
  rw [← s.face_yy hz, (s.ready hz (h.solves _)).pair_screen (h.done_leaf hz),
    s.panel_pedestal hz, s.panel_q hz]

lemma pair_step (hz : z ∈ Ioc 0 s.Z) (i) :
    (s.panel z).Done (.pair i) ∧
    HasDifZ (fun y => s.q y i) z (rate s.t z) (s.dq z i) := by
  have d := ((s.q_gloss i).hol z (Ioc_subset_Icc_self hz)).hasDifZ (rate s.t z)
  have v := s.face_vel hz _ ((h.has_pedestal hz i).add
    (d.linear (hatL.restrictScalars K))) (h.pair_screen i)
  obtain ⟨a, e⟩ := (s.ready hz (h.solves _)).pair_done (h.done_leaf hz) v
  rw [s.panel_dq hz] at e
  exact ⟨a, d.congr_value e⟩

lemma has_q (hz : z ∈ Ioc 0 s.Z) (i) :
    HasDifZ (fun y => s.q y i) z (rate s.t z) (s.dq z i) :=
  (h.pair_step hz i).2

lemma force (hz : z ∈ Ioc 0 s.Z) :
    (s.uAxis * (Lt z : KC) ^ 2 * s.song (-1) z) •
        toFrame s.t s.e z (yy (cubic (s.patch z).ein)) =
      inkC.force (s.tempo z) (s.tilt z) (s.u z) (s.q z) := by
  rw [← s.cubic_frame hz, Panel.force (h.done_leaf hz) (fun i => (h.pair_step hz i).1),
    s.panel_u hz, s.panel_q hz]; rfl

end Polyphony
end Session

/-! ## Leaf solution -/

def spinL : Vec KC →ₗ[K] Vec KC := JL.restrictScalars K

lemma cast_spin (x) : castVec (J x) = spinL (castVec x) := by
  change _ = J _
  apply Prod.ext <;> simp [castVec_fst, castVec_snd, J]

lemma spin_sq (x) : spinL (spinL x) = -x := by
  change J (J x) = _
  apply Prod.ext <;> rfl

def rotate (θ : K) : Vec KC →ₗ[K] Vec KC :=
  θ.cos • LinearMap.id + θ.sin • spinL

lemma rotate_apply (θ x) : rotate θ x = θ.cos • x + θ.sin • spinL x := rfl

lemma cast_rot (θ x) : castVec (rot θ x) = rotate θ (castVec x) := by
  simp [rot, cast_spin, rotate_apply]

lemma rotate_zero (x) : rotate 0 x = x := by simp [rotate_apply]

lemma rotate_neg (θ x) : rotate θ (rotate (-θ) x) = x := by
  simp only [rotate_apply, map_add, map_smul, K.cos_neg, K.sin_neg, spin_sq]
  calc
    _ = (θ.sin ^ 2 + θ.cos ^ 2) • x := by module
    _ = _ := by rw [K.sin_sq_add_cos_sq, one_smul]

lemma spin_scale (e : Scale K) (x) :
    inkC.spin (castScale e) x = (2 * e.b) • spinL x + (inkK.mu e) • x := by
  have h (c : K) (y : Vec KC) : c • y = (c : KC) • y := (algebraMap_smul KC c y).symm
  rw [h, h (inkK.mu e), KC.ofK_mul, KC.ofK_ofNat, cast_mu]
  rfl

lemma unspin_has [ElemTheory] {z v : K} {m b : K} {a : K → K} {f : K → Vec KC}
    (hf : HasDifZ f z v (b • spinL (f z) + m • f z))
    (ha : HasDifZ a z v b) :
    HasDifZ (fun y => rotate (-a y) (f y)) z v (m • rotate (-a z) (f z)) := by
  refine ((ha.neg.cos.smul hf).add (ha.neg.sin.smul (hf.linear spinL))).congr_value ?_
  simp only [map_add, map_smul, spin_sq, rotate_apply]
  module

lemma renorm_has {z v : K} {m : K} {e : K → K} {f : K → Vec KC}
    (hf : HasDifZ f z v (m • f z)) (he : HasDifZ e z v (m * e z)) (hn : e z ≠ 0) :
    HasDifZ (fun y => (e y)⁻¹ • f y) z v 0 := by
  refine ((he.inv hn).smul hf).congr_value ?_
  rw [smul_smul, ← add_smul, show -(m * e z) / e z ^ 2 + (e z)⁻¹ * m = 0 by
    field_simp; ring, zero_smul]

lemma uIoo_sub {Z z : K} (hz : z ∈ Icc 0 Z) : uIoo 0 z ⊆ Ioo 0 Z := by
  rw [uIoo_of_le hz.1]
  exact Ioo_subset_Ioo le_rfl hz.2

namespace Session
variable (s : Session) {z : K}

def stationary (i) (z) :=
  (env s.t z)⁻¹ • rotate (-angle s.t s.e z) (s.u z i)

lemma env_ne (hz : z ∈ Icc 0 s.Z) : env s.t z ≠ 0 :=
  (s.span.site hz).env_pos.ne'

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma stationary_lift (i) :
    LiftsOn (s.stationary i) (Icc 0 s.Z) :=
  have a := (s.span.angle_lift s.e).neg
  have h := (s.u_gloss i).lift
  (s.span.env_gloss.lift.inv (fun _ hz => s.env_ne hz)).smul
    ((a.cos.smul h).add (a.sin.smul (h.linear spinL)))

variable [Cal.ZoomTheory] {i : Fin 3}

section
variable (h : s.Solves (.leaf i))
include h

lemma stationary_has (hz : z ∈ Ioo 0 s.Z) :
    HasDifZ (s.stationary i) z 1 0 := by
  have hz' := Ioo_subset_Ioc_self hz
  apply has_unscale (s.rate_ne hz')
  rw [smul_zero]
  have d := (s.leaf_step h hz').2
  rw [du, tempo, spin_scale] at d
  exact renorm_has (unspin_has d (s.span.has_angle s.e hz))
    (s.span.has_env hz' s.e) (s.env_ne (Ioo_subset_Icc_self hz))

lemma u_eq (hz : z ∈ Icc 0 s.Z) :
    s.u z i =
      (env s.t z / env s.t 0) • rotate (angle s.t s.e z) (s.u 0 i) := by
  have e := eq_of_hasDifZ_zero ((s.stationary_lift i).mono (uIcc_subset_Icc s.span.lower hz))
    (fun _ hy => s.stationary_has h (uIoo_sub hz hy))
  rw [stationary, stationary, s.span.angle_zero, neg_zero, rotate_zero] at e
  rw [div_eq_mul_inv, mul_smul, ← map_smul, ← e, map_smul, rotate_neg,
    smul_inv_smul₀ (s.env_ne hz)]

lemma kill (hw : slopeAt (s.amp (.leaf i)) = 0) :
    EqOn (s.amp (.leaf i)) (fun _ => 0) (Icc 0 s.Z) := by
  have w : s.u 0 i = 0 := by
    rw [u, s.screen_wall, hw, map_zero, smul_zero, pol_zero]
  apply s.extend (s.fair _).gloss (.const 0)
  intro y hy
  apply s.amp_zero hy ((s.leaf_step h hy).1.leaf_zero ?_)
  rw [s.panel_u hy, s.u_eq h (Ioc_subset_Icc_self hy), w, map_zero, smul_zero]

end

variable {s} {sl : Slopes}

lemma Polyphony.leaf_formula (h : s.Polyphony sl) (hz : z ∈ Icc 0 s.Z) (i) :
    castVec (leaf s.t s.e z (sl i)) = s.u z i := by
  rw [s.u_eq (h.solves _) hz, u, s.screen_wall, h.note, wash_eq]
  rw [leaf, map_smul, cast_rot, start, cast_pol, castSq_smul, KC.ofK_inv, cast_inFrame]

lemma Polyphony.cast_peak (h : s.Polyphony sl) (hz : z ∈ Icc 0 s.Z) :
    castVec (peak s.t s.e sl z) = inkC.source (s.u z) := by
  rw [peak, cast_source]
  exact congrArg _ (funext (h.leaf_formula hz))

end Session
end Score

open Score

theorem makeZeroTheory [ArcTheory] [ElemTheory] [IntegrationTheory] [Cal.ZoomTheory] :
    ZeroTheory where
  slopeKill i _ _ st l hk hv hf hw hd := by
    obtain ⟨s, -, rfl, rfl, h⟩ := session_leaf i st l hk hv hf hd
    exact fun _ hz => s.kill h hw hz
  trace_at i _ _ st l hk hv hf hd := by
    obtain ⟨s, rfl, -, rfl, h⟩ := session_leaf i st l hk hv hf hd
    exact s.trace_slope h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Plane.makeZeroTheory

namespace Score

/-! ## Differentiating the memory variables -/

section
variable {R : Type} [Field R]

lemma dot_comm (x y : Vec R) : dot x y = dot y x := by unfold dot; ring

lemma dot_add (x y z : Vec R) : dot x (y + z) = dot x y + dot x z :=
  map_add (dotL x) y z

lemma dot_sc (x y : Vec R) (c) : dot x (sc c y) = c * dot x y :=
  map_smul (dotL x) c y

lemma J_add (x y : Vec R) : J (x + y) = J x + J y := map_add JL x y
lemma J_sc (x : Vec R) (c) : J (sc c x) = sc c (J x) := map_smul JL c x

lemma dot_skew (x y : Vec R) : dot (J x) y = -dot x (J y) := by simp [dot, J]

namespace Ink
variable (k : Ink R) (e : Scale R)

lemma J_spin (x) : J (k.spin e x) = k.spin e (J x) := by simp [spin, J_add, J_sc]

lemma spin_pair (x y) :
    dot (k.spin e x) y + dot x (k.spin e y) = 2 * k.mu e * dot x y := by
  rw [dot_comm _ y]
  simp only [spin, dot_add, dot_sc]
  rw [dot_comm y x, dot_comm y (J x), dot_skew]
  ring

lemma dot_grad (u i z) :
    dot (u i) (k.grad i z (u (i + 1)) (u (i + 2))) = dot z (k.source u) := by
  have h (f : Fin 3 → R) : sum3 f = f i + f (i + 1) + f (i + 2) := by
    fin_cases i <;> simp [sum3] <;> ring
  unfold grad source sum3
  simp only [dot_add, dot_sc]
  conv => rhs; change sum3 (fun j => k.alpha j * dot (u (j + 1)) (u (j + 2)) * dot z (u j))
  rw [h, dot_comm (u i) z, dot_comm (u i) (u (i + 2))]
  simp [add_assoc]
  ring

lemma dot_Jgrad (u z) :
    sum3 (fun i => dot (J (u i)) (k.grad i z (u (i + 1)) (u (i + 2)))) =
      dot z (J (k.source u)) := by
  simp [sum3, grad, source, dot_add, dot_sc, J_add, J_sc]
  rw [dot_comm z (J _), dot_comm z (J _), dot_comm z (J _)]
  have h (i j) : dot (J (u i)) (u j) = -dot (J (u j)) (u i) := by
    rw [dot_skew, dot_comm]
  rw [h 0 1, h 1 2, h 2 0]
  ring

def bias (t : R) := 2 * k.mu e + e.l - k.drift t

lemma pair_rule (t : R) (i w x y q) :
    dot (k.spin e w) q + dot w (k.rhs e t i x y q) =
      k.bias e t * dot w q + k.ri i * dot w (k.grad i e.aim x y) := by
  rw [rhs, dot_add, dot_add, dot_sc, dot_sc, bias]
  linear_combination k.spin_pair e w q

abbrev Trio (R : Type) := Fin 3 → Vec R

def mem (u q : Trio R) := ![k.M u q, k.N u q]

/-- Bilinear presentation of M, N. -/
def memL (j : Cell) : Trio R →ₗ[R] Trio R →ₗ[R] R :=
  let p (i) : Trio R →ₗ[R] Vec R := LinearMap.proj i
  let t i := dotL.compl₁₂ (p i) (p i)
  let v i := k.r i • dotL.compl₁₂ (JL.comp (p i)) (p i)
  ![(4 - 2 * k.s) • (t 0 + t 1), v 0 + v 1 + v 2] j

lemma memL_apply (u q j) : k.memL j u q = k.mem u q j := by fin_cases j <;> rfl

variable [CharZero R]
variable {k e} {t : R} {u q du dq : Trio R}
variable (ok : k.Ok) (a : ∀ i, du i = k.spin e (u i))
variable (b : ∀ i, dq i = k.rhs e t i (u (i + 1)) (u (i + 2)) (q i))

include ok in
lemma coeff_mass : (4 - 2 * k.s) * (k.ri 0 + k.ri 1) = 2 := by
  simp [ri, ok.half]
  linear_combination - ok.sq

include ok a b

lemma M_rule :
    k.M du q + k.M u dq =
      k.bias e t * k.M u q + 2 * dot e.aim (k.source u) := by
  have h i : dot (du i) (q i) + dot (u i) (dq i) =
      k.bias e t * dot (u i) (q i) + k.ri i * dot e.aim (k.source u) := by
    rw [a, b, pair_rule, dot_grad]
  unfold M
  linear_combination (4 - 2 * k.s) * h 0 + (4 - 2 * k.s) * h 1 + dot e.aim (k.source u) * coeff_mass ok

lemma N_rule :
    k.N du q + k.N u dq =
      k.bias e t * k.N u q + dot e.aim (J (k.source u)) := by
  have h i :
      k.r i * (dot (J (du i)) (q i) + dot (J (u i)) (dq i)) =
        k.r i * (k.bias e t * dot (J (u i)) (q i)) +
        dot (J (u i)) (k.grad i e.aim (u (i + 1)) (u (i + 2))) := by
    rw [a, b, J_spin, pair_rule, mul_add, ← mul_assoc _ (k.ri i), ok.r_ri, one_mul]
  rw [← dot_Jgrad]
  unfold N sum3
  linear_combination h 0 + h 1 + h 2

/-- The two scalar memory variables have the *same* homogeneous
term and are driven directly by the trilinear source. -/
lemma mem_rule (j) :
    k.mem du q j + k.mem u dq j =
      k.bias e t * k.mem u q j + e.drive (k.source u) j := by
  fin_cases j <;> simp [mem, Scale.drive, M_rule ok a b, N_rule ok a b, dot, Scale.aim, J]
  <;> ring

end Ink
end

variable [Zoom]

/-! ## Integrating the equations -/

namespace Session
variable (s : Session)

def memory (j : Cell) (z : K) := inkC.mem (s.u z) (s.q z) j
def bias (z) := inkC.bias (s.tempo z) (s.tilt z)
def sourceTerm (j : Cell) (z) := (s.tempo z).drive (inkC.source (s.u z)) j

/-- Integrating factor. -/
def weight (z : K) := s.song 1 z / (Lt z * (env s.t z : KC) ^ 2)

lemma weight_zero : s.weight 0 = 0 := by simp [weight, Lt]

variable [ArcTheory] [ElemTheory] {z : K}

lemma weight_lift : LiftsOn s.weight (Icc 0 s.Z) := by
  have l : Gloss s.Z (fun y => (Lt y)⁻¹) := by
    simp only [Lt, inv_div]
    exact sin_gloss.div chi_gloss (fun _ hz => (s.span.site hz).chi_pos.ne')
  have e := (s.span.env_gloss.inv (fun _ hz => s.env_ne hz)).wash
  refine ((((s.song_gloss 1).mul l.wash).mul (e.mul e)).lift.congr (fun z _ => ?_))
  unfold weight; push_cast; simp [div_eq_mul_inv, ← inv_pow]; ring

lemma memory_lift (j) : LiftsOn (s.memory j) (Icc 0 s.Z) :=
  (Gloss.lifts_bilin (LiftsOn.pi (p := s.u) (fun i => (s.u_gloss i).lift))
    (LiftsOn.pi (p := s.q) (fun i => (s.q_gloss i).lift))
    ((inkC.memL j).restrictScalars₁₂ K K)).congr fun _ _ => inkC.memL_apply ..

lemma has_weight (hz : z ∈ Ioc 0 s.Z) :
    HasDifZ s.weight z (rate s.t z) (-s.bias z * s.weight z) := by
  have d := dif_wash ((s.site hz).Lt_has hz.1)
  have e := dif_wash (s.span.has_env hz s.e)
  have hd := s.L_ne hz
  have he := dye_ne (s.site hz).env_pos.ne'
  refine ((s.has_song hz 1).div (d.mul (e.pow 2))
    (mul_ne_zero hd (pow_ne_zero 2 he))).congr_value ?_
  unfold weight bias Ink.bias
  rw [s.drift_eq hz, KC.ofK_mul, KC.ofK_mul, cast_mu, tempo,
    show (castScale (scale s.t s.e z)).l = ell s.t z by rfl]
  push_cast
  field_simp
  ring

variable [Cal.ZoomTheory] {s} {sl : Slopes}
namespace Polyphony
variable (h : s.Polyphony sl)
include h

lemma has_memory (hz : z ∈ Ioc 0 s.Z) (j) :
    HasDifZ (s.memory j) z (rate s.t z)
      (s.bias z * s.memory j z + s.sourceTerm j z) := by
  have x : HasDifZ s.u z (rate s.t z) (s.du z) := hasDifZ_pi_iff.mpr (h.has_u hz)
  have y : HasDifZ s.q z (rate s.t z) (s.dq z) := hasDifZ_pi_iff.mpr (h.has_q hz)
  have d := x.bilinear y ((inkC.memL j).restrictScalars₁₂ K K)
  change HasDifZ (fun a => inkC.memL j (s.u a) (s.q a)) _ _
    (inkC.memL j (s.du z) (s.q z) + inkC.memL j (s.u z) (s.dq z)) at d
  simp only [Ink.memL_apply] at d
  exact d.congr_value (Ink.mem_rule inkC_ok (fun _ => rfl) (fun _ => rfl) j)

variable [IntegrationTheory]

local notation "Ω" => response s.t s.e sl

lemma kernel_h (hz : z ∈ Icc 0 s.Z) (j) :
    ((Ω).h z j : KC) = (s.t.D z / (chi z : KC) ^ 2) *
      (s.sourceTerm j z / (env s.t z : KC) ^ 2) := by
  simp only [response, drive]
  rw [sourceTerm, ← h.cast_peak hz, tempo, ← cast_drive]
  push_cast; rfl

lemma weighted_eq (hz : z ∈ Ioc 0 s.Z) (j) :
    s.weight z * s.sourceTerm j z =
      rate s.t z • ((Ω).h z j * s.song 1 z) := by
  rw [h.kernel_h (Ioc_subset_Icc_self hz), weight, Algebra.smul_def,
    show algebraMap K KC (rate s.t z) = rate s.t z by rfl, rate, Lt]
  push_cast
  field_simp [dye_ne (s.site hz).chi_pos.ne', dye_ne (s.site hz).shift]

lemma has_weighted (hz : z ∈ Ioc 0 s.Z) (j) :
    HasDifZ (fun y => s.weight y * s.memory j y) z 1 ((Ω).h z j * s.song 1 z) := by
  apply has_unscale (s.rate_ne hz)
  rw [← h.weighted_eq hz]
  refine ((s.has_weight hz).mul (h.has_memory hz j)).congr_value ?_
  ring

lemma integral (hz : z ∈ Icc 0 s.Z) (j) :
    integralZ (boxZ 0 z) (fun y => (Ω).h y j * s.song 1 y) =
      s.weight z * s.memory j z := by
  have x := s.weight_lift.mul (s.memory_lift j)
  have y : LiftsOn (fun y => (Ω).h y j * s.song 1 y) (Icc 0 s.Z) :=
    ((((s.span.response_lift s.e sl).h.apply j).linear washL).mul (s.song_gloss 1).lift)
  have i := uIcc_subset_Icc s.span.lower hz
  rw [integralZ_eq_sub (x.mono i) (y.mono i)
    (fun _ hy => h.has_weighted (Ioo_subset_Ioc_self (uIoo_sub hz hy)) j),
    s.weight_zero, zero_mul, sub_zero]

omit h [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [IntegrationTheory] in
private lemma combine (X Y S R : Sq 2 KC)
    (L E k phase eta c M N : KC) (hL : L ≠ 0) (hE : E ≠ 0) :
    let w := phase / (L * E ^ 2)
    let d := k / L * eta
    phase • c • X + (k / L * phase) • eta • c • Y +
      ((w * M) • k • (eta * E ^ 2) • c • R +
        (w * N) • L • E ^ 2 • c • S) =
      (phase * c) • (X + N • S + d • (Y + M • R)) := by
  dsimp only
  match_scalars <;> field_simp

/-! ## Returning to the original frame -/

local notation "c" => ((2 : KC) * K.pi)

omit [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [IntegrationTheory] in
lemma roll_tau : s.roll = tau := by simp [roll, h.sign]

lemma tone_frame (hz : z ∈ Ioc 0 s.Z) :
    toFrame s.t s.e z ((Ω).tone s.W s.k z) =
      (s.song 1 z * c) • inkC.force (s.tempo z) (s.tilt z) (s.u z) (s.q z) := by
  have hw y : KC.wave (s.k * s.W y) = s.song 1 y := by simp [song, h.sign]
  have hL (X : Sq 2 KC) : Lt z • X = (Lt z : KC) • X := (algebraMap_smul KC _ _).symm
  have hp := Ioc_subset_Icc_self hz
  simp only [Kernel.tone, hw, h.integral hp, Fin.sum_univ_two, hL, wash_eq]
  simp only [response, Matrix.cons_val_zero, Matrix.cons_val_one, castSq_smul,
    map_zero, smul_zero, zero_add, add_zero]
  simp only [map_add, map_smul, (s.site hz).to_out, cast_slow, cast_fast,
    cast_shear, cast_form, h.cast_peak hp]
  push_cast
  rw [Ink.force, s.drift_eq hz, drift, level, h.roll_tau, div_mul_eq_mul_div tau]
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ (s.L_ne hz) (dye_ne (s.env_ne hp))

theorem stress_eq (hz : z ∈ Ioc 0 s.Z) :
    yy (cubic (s.patch z).ein) =
      (KC.I / (Lt z : KC) ^ 2) • (Ω).tone s.W s.k z := by
  apply (s.site hz).toFrame_inj s.e
  rw [map_smul, h.tone_frame hz, ← h.force hz, smul_smul, smul_smul]
  have hphase : s.song 1 z * s.song (-1) z = 1 := by
    rw [← s.song_add, add_neg_cancel, s.song_zero]
  have e : KC.I / (Lt z : KC) ^ 2 * (s.song 1 z * c) *
      (s.uAxis * (Lt z : KC) ^ 2 * s.song (-1) z) = 1 := by
    rw [uAxis, h.roll_tau]
    field_simp [tau_ne, s.L_ne hz]
    unfold tau
    linear_combination KC.I * (2 * K.pi) * hphase
  rw [e, one_smul]

end Polyphony
end Session
end Score

attribute [local instance] makeKernelData

theorem makeKernelTheory [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [IntegrationTheory] :
    @KernelTheory makeKernelData where
  lift := fun s e sl => s.response_lift e sl
  stress_eq := by
    intro _ t Z e W k sl s p st l hk h z hz
    obtain ⟨x, rfl, rfl, rfl, rfl, rfl, g, hx⟩ := session_played st l hk h
    exact (hx z hz).symm.trans (g.stress_eq hz)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Plane.makeKernelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane
