module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Engine
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Full flight estimates (Paper I, §K)

From the engine with its one-step and many-step bounds, we now derive
the actual physical, analytic and algorithmic claims of `K.Flights`.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

/-!
## Bridge to actual and predicted flights (Paper I §K)

Use the linear map `encode` to convert iteration states (after scaling
site positions and time) to outputs in flight coordinates. Match the
abstract iteration's straight line with the prediction based on `far`.
For a flight where we have the hypotheses of the many-step bounds (we
call it a `Ride`), each state realizes the physical apocenter of the
full system, and the encoded endpoint realizes `fly`.

At first we deal with exact identities; estimates come later.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup

open NC Step

variable {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ] (A : Setup ι κ d)

open ContinuousLinearMap in
def encode (x : Z ι κ d) : State ι κ d →L[ℝ] Out κ d :=
  let r := fst ℝ (R κ d) (D ι κ d)
  let u := snd ℝ (R κ d) (D ι κ d)
  let b := (snd ℝ _ _).comp ((fst ℝ _ _).comp u)
  let v := (fst ℝ _ _).comp ((snd ℝ _ _).comp u)
  let y := (Y.ofPhase (A.T.sep x.1)).comp (((fst ℝ _ _).comp r).prod v)
  (b.prod y).prod ((snd ℝ _ _).comp r)

lemma encode_apply (x : Z ι κ d) (r u) :
    A.encode x (r, u) = ((u.b, Y.ofPhase (A.T.sep x.1) (r.1, u.v)), r.2) := rfl

lemma nc_encode {x : Z ι κ d} (hp : x.1.Pos) : NCAt A.encode x := by
  apply NCAt.clm
  rintro ⟨r, u⟩ h
  have H := NCAt.const (x := x) h
  have hy := Y.nc_ofPhase (A.T.ncAt_sep NCAt.id.fst)
    (H.fst.fst.pair (ncAt_v H.snd)) (A.T.sep_pos hp)
  simp only [encode_apply]
  exact ((ncAt_b H.snd).pair hy).pair H.fst.snd

/-- Shorthands for flight outputs. -/
def expected (L : ℝ) (n : ℕ) (x : Z ι κ d) : Out κ d :=
  predict A.T x.1 A.i A.s L n x.2

def actual (L : ℝ) (n : ℕ) (x : Z ι κ d) : Out κ d :=
  fly A.T x.1 A.i A.s L n x.2

/-! ### Prediction formulas -/

section
omit [Fintype ι]
variable (L : ℝ) (n : ℕ) (x : Z ι κ d)

lemma expected_bin : (A.expected L n x).1.1 = (start A.T x.1 A.i A.s x.2).1 := rfl

lemma expected_sites : (A.expected L n x).1.2 =
    Y.free (A.T.sep x.1) (A.expected L n x).2 (start A.T x.1 A.i A.s x.2).2 := rfl

lemma expected_time : (A.expected L n x).2 =
    n / L * per (A.T.k x.1) A.s (start A.T x.1 A.i A.s x.2).1 :=
  side_mul ..

private lemma mul_between {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (c : ℝ) :
    a*c ∈ uIcc 0 (b*c) := by
  rw [mem_uIcc]
  rcases le_total 0 c with hc|hc
  · exact .inl ⟨mul_nonneg ha hc, mul_le_mul_of_nonneg_right hb hc⟩
  · exact .inr ⟨mul_le_mul_of_nonpos_right hb hc, mul_nonpos_of_nonneg_of_nonpos ha hc⟩

lemma expected_between (hL : 0 < L) {j : ℕ} (hj : j ≤ n) :
    (A.expected L j x).2 ∈ uIcc 0 (A.expected L n x).2 := by
  rw [expected_time, expected_time]
  exact mul_between (div_nonneg (Nat.cast_nonneg _) hL.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hL.le) _

lemma start_pos (hp : x.1.Pos) :
    Y.pos (A.T.sep x.1) (start A.T x.1 A.i A.s x.2).2 = (A.nom x).1 :=
  Y.pos_split (A.T.sep_pos hp) ..

/-- Straight prediction of positions and clock (before the initial
position shift in encounter units). -/
def track : R κ d :=
  (Y.pos (A.T.sep x.1) (A.expected L n x).1.2, (A.expected L n x).2)

lemma track_gap (p : Other A.i) : gap p (A.track L n x) =
    Y.gap p.val.1 (A.expected L n x).1.2 - Y.gap p.val.2 (A.expected L n x).1.2 :=
  Y.pos_sub ..

lemma track_clear (hL : 0 < L) {k δ : ℝ}
    (hc : Clear A.i (A.T.sep x.1) (start A.T x.1 A.i A.s x.2).2
      (A.expected L n x).2 k δ)
    (p : Other A.i) :
    k⁻¹ ≤ ‖gap p (A.track L 0 x)‖ ∧ ∀ j ≤ n, δ ≤ ‖gap p (A.track L j x)‖ := by
  simp only [track_gap, expected_sites]
  constructor
  · rw [expected_time, Nat.cast_zero, zero_div, zero_mul, Y.free_zero]
    exact (hc.initial _ _ p.property).le
  · intro j hj
    exact hc.along _ _ p.property _ (A.expected_between L n x hL hj)

end

namespace Engine
variable {A} {k : ℝ} (E : A.Engine k)

/-- Limiting data in isolation. -/
def target (L : ℝ) (x : Z ι κ d) : D ι κ d := E.M.limit (A.init L x)

/-- Straight prediction in iteration coordinates. -/
def line (L : ℝ) (j : ℕ) (x : Z ι κ d) : R κ d := E.M.straight j (A.init L x)

lemma line_eq (L : ℝ) (j : ℕ) (x : Z ι κ d) :
    E.line L j x = L • A.nom x + A.shift x + (j : ℝ) • W (E.target L x) := rfl

lemma line_zero (L : ℝ) (x : Z ι κ d) : E.line L 0 x = (A.init L x).1 := by
  rw [line_eq, Nat.cast_zero, zero_smul, add_zero, init_fst]

variable {L S : ℝ} {x : Z ι κ d}

lemma line_track (hx : E.Ready S x) (hL : L ≠ 0) (j : ℕ) :
    E.line L j x = L • A.track L j x + A.shift x := by
  rw [line_eq, track, A.expected_sites, Y.pos_free (A.T.sep_pos hx.hp),
    A.start_pos x hx.hp, A.expected_time, E.start_bin hx hL, E.start_vel hx hL,
    target, (E.limit_consistent hx hL).correct, (E.arc hx hL).mass_limit]
  have hn : (A.nom x).2 = 0 := rfl
  vector [hL, hn]

lemma expected_encode (hx : E.Ready S x) (hL : L ≠ 0) (n : ℕ) :
    A.expected L n x =
      A.encode x (L⁻¹ • (E.line L n x - A.shift x), E.target L x) := by
  rw [E.line_track hx hL, add_sub_cancel_right, inv_smul_smul₀ hL,
    encode_apply, track, target]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · rw [A.expected_bin]
    exact E.start_bin hx hL
  · have hv : Y.vel (A.T.sep x.1) (A.expected L n x).1.2 = (E.M.limit (A.init L x)).v := by
      rw [expected_sites, Y.vel_free, E.start_vel hx hL]
    dsimp only
    rw [← hv]
    exact (Y.ofPhase_phase (A.T.sep_pos hx.hp) _).symm

/-! ### Actual flight -/

/-- Full iterate. -/
def car (L : ℝ) (j : ℕ) (x : Z ι κ d) : State ι κ d := E.M.step^[j] (A.init L x)

/-- Full phase at step j. -/
def point (L : ℝ) (j : ℕ) (x : Z ι κ d) : Phase ι d := phase A.T (E.car L j x)

/-- Signed clock at step j. -/
def tick (L : ℝ) (j : ℕ) (x : Z ι κ d) : ℝ := (E.car L j x).1.2

lemma car_zero (L : ℝ) (x) : E.car L 0 x = A.init L x := rfl

lemma car_succ (L : ℝ) (j) (x) :
    E.car L (j+1) x = E.f.full (E.car L j x) :=
  Function.iterate_succ_apply' E.M.step j _

lemma tick_zero (L : ℝ) (x) : E.tick L 0 x = 0 := A.init_clock L x

structure Ride (S L : ℝ) (n : ℕ) (B : ℝ) (x : Z ι κ d) : Prop where
  ready : E.Ready S x
  hL : 0 < L
  flight : E.Flight n B (A.init L x)

namespace Ride
variable {E} {B : ℝ} {n j : ℕ} (H : E.Ride S L n B x)
include H

lemma long : E.c ≤ n := H.flight.far.trans H.flight.long

lemma width : E.h ≤ B / 2 := by
  have h1 : 100 * E.h^2 ≤ n := E.hc.trans H.long
  have h2 := H.flight.large
  est [E.one_h, h1, h2, H.flight.pos]

lemma hp : x.1.Pos := H.ready.hp

lemma start :
    E.point L 0 x = (A.T.dock A.i).write (Train.split A.i) x.1 L⁻¹
      (project x.2.1, x.2.2) := by
  rw [point, car_zero, A.init_phase H.hL.ne' H.hp]

lemma bounds (hj : j ≤ n) :
    ‖(E.car L j x).2 - (A.init L x).2‖ ≤ 1 / E.h ∧
    (E.M.s (A.init L x) + j) / (2 * E.h) ≤ ‖active A.i (E.car L j x).1‖ ∧
    (∀ p : Other A.i, B / 2 ≤ ‖gap p (E.car L j x).1‖) ∧
    ‖(E.car L j x).1 - E.line L j x‖ ≤ E.c * Many.err n B :=
  E.bounds.full H.flight j hj

lemma zone (hj : j ≤ n) : E.car L j x ∈ FullZone A.i (A.pack k) E.h := by
  obtain ⟨hd, ha, hg, _⟩ := H.bounds hj
  exact ⟨E.zone H.flight.toLaunch hd ha, fun p => H.width.trans (hg p)⟩

lemma consistent (hj : j ≤ n) : Consistent A.T A.s (E.car L j x).2 := by
  induction j with
  | zero =>
    rw [car_zero, init_snd]
    exact H.ready.regular.toConsistent
  | succ j ih =>
    rw [car_succ]
    have hj' := Nat.le_of_succ_le hj
    exact (E.package.full _ (H.zone hj') (ih hj')).consistent

lemma step (hj : j ≤ n) : FullStep A.T A.s E.h (E.car L j x) (E.car L (j+1) x) := by
  rw [car_succ]
  exact E.package.full _ (H.zone hj) (H.consistent hj)

lemma mass (hj : j ≤ n) : (E.car L j x).2.m = x.1 := by
  induction j with
  | zero => rw [car_zero, init_snd, data_m]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    rw [(H.step hj').mass, ih hj']

lemma hop (hj : j ≤ n) :
    Hop x.1 (A.T.k x.1) (A.T.binary x.1) A.s E.h (E.point L j x) (E.point L (j+1) x)
      (E.tick L j x) (E.tick L (j+1) x) := by
  have h := H.step hj
  rw [← H.mass hj]
  exact ⟨h.advance, h.time, h.duration⟩

lemma along (hj : j ≤ n) :
    Along x.1 (A.T.k x.1) (A.T.binary x.1) A.s E.h (E.point L 0 x) j
      (E.point L j x) (E.tick L j x) :=
  Setup.along (fun i => E.point L i x) (fun i => E.tick L i x) (E.tick_zero ..)
    j (fun _ hi => H.hop (hi.trans hj))

lemma center (hj : j ≤ n) : x.1.com (E.point L j x) = 0 := by
  have h := H.along hj
  rw [← h.flow, Mass.com_flow _ h.time, H.start, StickIdx.com_write _ _ H.hp]
  simp

lemma good (hj : j ≤ n) : A.T.Good x.1 (E.point L j x) := by
  have h := (H.step hj).good
  rw [H.mass hj] at h
  exact h (H.center hj)

lemma mass_pos (hj : j ≤ n) : (E.car L j x).2.m.Pos := by
  rw [H.mass hj]
  exact H.hp

lemma sites_pos (hj : j ≤ n) :
    A.T.sites x.1 (E.point L j x).1 = (E.car L j x).1.1 := by
  rw [← H.mass hj]
  exact sites_phase_fst _ _ (H.mass_pos hj)

lemma sites_vel (hj : j ≤ n) :
    A.T.sites x.1 (E.point L j x).2 = (E.car L j x).2.v := by
  rw [← H.mass hj]
  exact sites_phase_snd _ _ (H.mass_pos hj)

lemma bin (hj : j ≤ n) :
    A.T.binary x.1 (E.point L j x) = (E.car L j x).2.b := by
  rw [← H.mass hj]
  exact binary_phase _ _ (H.mass_pos hj)

lemma actual_eq :
    A.actual L n x = (A.T.read x.1 L⁻¹ (E.point L n x), E.tick L n x / L) := by
  dsimp only [actual, fly]
  rw [← H.start, (H.along le_rfl).steps]

lemma finish : A.T.write x.1 L⁻¹ (A.actual L n x).1 = E.point L n x := by
  rw [H.actual_eq]
  exact A.T.write_read H.hp (inv_ne_zero H.hL.ne') (H.center le_rfl)

lemma actual_encode :
    A.actual L n x =
      A.encode x (L⁻¹ • (E.car L n x).1, (E.car L n x).2) := by
  rw [H.actual_eq, Train.read_apply, H.sites_pos le_rfl, H.sites_vel le_rfl,
    H.bin le_rfl, encode_apply, div_eq_inv_mul]
  rfl

/-- Error read from the two iteration errors (plus initial offset). -/
lemma difference :
    A.actual L n x - A.expected L n x =
      A.encode x
        (L⁻¹ • ((E.car L n x).1 - E.line L n x + A.shift x),
         (E.car L n x).2 - E.target L x) := by
  rw [H.actual_encode, E.expected_encode H.ready H.hL.ne', ← map_sub]
  apply congrArg
  refine Prod.ext ?_ rfl
  dsimp only [Prod.fst_sub]
  rw [← smul_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]

end Ride

/-! ### Computational bridge -/

variable {α : Type} {C : Ctx α}

lemma runs_init {x : α → Z ι κ d} {L : α → ℝ}
    (hx : RunsR .nc C x) (hL : RunsR .nc C L)
    (ht : Tendsto x C.l (𝓝ˢ {y | E.Ready S y})) :
    RunsR .nc C (fun a => A.init (L a) (x a)) := by
  have hK := A.compact_locus (2*k) E.cut S
  have hq := NCAt.runsR_compact hK (fun _ => Locus.nc_nom) hx ht
  have hs := NCAt.runsR_compact hK (fun _ => Locus.nc_shift) hx ht
  have hd := NCAt.runsR_compact hK (fun _ => Locus.nc_data) hx ht
  exact ((hL.smul hq).add hs).pair hd

lemma runs_actual {x : α → Z ι κ d} {L : α → ℝ} {n : α → ℕ}
    (hx : RunsR .nc C x) (hL : RunsR .nc C L) (hn : Runs .nc C n)
    (hv : ∀ᶠ a in C.l, 1 ≤ L a ∧ ∃ B, E.Ride S (L a) (n a) B (x a)) :
    RunsR .nc C (fun a => A.actual (L a) (n a) (x a)) := by
  have ht : Tendsto x C.l (𝓝ˢ {y | E.Ready S y}) := fun _ hu =>
    hv.mono fun _ h => subset_of_mem_nhdsSet hu h.2.choose_spec.ready
  have hi := E.runs_init hx hL ht
  have hf : RunsR .nc C (fun a => E.car (L a) (n a) (x a)) :=
    E.algorithm hi hn (hv.mono fun _ h => ⟨_, h.2.choose_spec.flight⟩)
  have hinv := hL.inv ((Guarded.const zero_lt_one).mono (hv.mono fun _ h =>
    h.1.trans (le_abs_self _)))
  have he := NCAt.runsR_compact (A.compact_locus (2*k) E.cut S)
    (fun _ h => A.nc_encode (Locus.hp h)) hx ht
  exact (he.clm_apply ((hinv.smul hf.fst).pair hf.snd)).congr
    (hv.mono fun _ h => h.2.choose_spec.actual_encode.symm)

end Engine
end OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup

/-!
## Interior of a flight (Paper I §K)

Besides matching the apocenters, we need physical control *throughout*
the flight in between. We propagate safety, track the size of the
active gap and diameter, and give a coarse bound on the deviation
from the straight line drawn back from actual middle data.

Here are quantitative lemmas for a given ride. Multiplicative and
error constants have not been optimized.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup.Engine
open Step

variable {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ] {A : Setup ι κ d}
variable {k : ℝ} (E : A.Engine k)

/-- Sufficient inequalities to obtain physical bounds with constant C.
The last one controls extrapolation error for straight predictions. -/
structure Room (L : ℝ) (n : ℕ) (B : ℝ) (x : Z ι κ d) (C : ℝ) : Prop where
  count : (n : ℝ) / L ∈ Icc k⁻¹ k
  large : 100 * E.h ^ 4 ≤ C
  gap : 4 * E.M.s (A.init L x) ≤ C
  initial : 4 * ‖(A.init L x).1‖ ≤ C * L
  error : (E.h + (2 * (E.c * Many.err n B) +
      n * ‖(E.car L n x).2 - E.target L x‖)) * (1 + 2 * E.h) ≤ Real.sqrt L

/-- Qualitative "during step j", keeping just what we use of it. -/
structure Window (L : ℝ) (x : Z ι κ d) (j : ℕ) (t : ℝ) (y : Phase ι d) : Prop where
  time : t - A.s.time (E.tick L j x) ∈ Icc 0 E.h
  safe : Safe A.T E.h (E.car L j x) y

lemma k_le : k ≤ E.h := by est [E.hk, E.hh]

variable {E}

namespace Ride

private lemma exists_adjacent (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ)
    (ht : t ∈ Icc (f 0) (f n)) : ∃ j < n, t ∈ Icc (f j) (f (j+1)) := by
  cases n with
  | zero => cases hn
  | succ n =>
    clear hn
    induction n with
    | zero => exact ⟨0, Nat.lt_succ_self _, ht⟩
    | succ n ih =>
      rcases le_total (f (n+1)) t with h|h
      · exact ⟨_, Nat.lt_succ_self _, h, ht.2⟩
      · obtain ⟨j, hj, hjj⟩ := ih ⟨ht.1, h⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hjj⟩

private lemma time_local (s : Side) (t a b : ℝ) (h : t ∈ Icc (s.time a) (s.time b)) :
    s.time t - a ∈ uIcc 0 (b-a) := by
  rw [mem_uIcc]
  cases s <;> simp only [Side.time] at h ⊢
  · left; constructor <;> est [h.1, h.2]
  · right; constructor <;> est [h.1, h.2]

variable {S L B C : ℝ} {n : ℕ} {x : Z ι κ d} (H : E.Ride S L n B x)
include H

lemma step_safe {j : ℕ} (hj : j ≤ n) (w : ℝ)
    (hw : w ∈ uIcc 0 (E.tick L (j+1) x - E.tick L j x)) :
    Safe A.T E.h (E.car L j x) ((x.1.vf d).flow w (E.point L j x)) := by
  rw [← H.mass hj]
  exact (H.step hj).safe w hw

lemma window (t : ℝ) (ht : t ∈ Icc 0 (A.s.time (E.tick L n x))) :
    ∃ j ≤ n, E.Window L x j t ((x.1.vf d).flow (A.s.time t) (E.point L 0 x)) := by
  have hn : 0 < n := Nat.cast_pos.mp (H.flight.pos.trans_le H.flight.le)
  have ht' : t ∈ Icc (A.s.time (E.tick L 0 x)) (A.s.time (E.tick L n x)) := by
    rw [E.tick_zero, Side.time_zero]
    exact ht
  obtain ⟨j, hj, h⟩ := exists_adjacent (fun j => A.s.time (E.tick L j x)) n hn t ht'
  have hw := time_local _ _ _ _ h
  have ha := H.along hj.le
  have hb := H.hop hj.le
  refine ⟨j, hj.le, ⟨?_, ?_⟩⟩
  · have hd := hb.duration.2
    rw [Side.time_sub] at hd
    exact ⟨sub_nonneg.mpr h.1, (sub_le_sub h.2 le_rfl).trans hd⟩
  have hw' := (x.1.vf d).uIcc_subset_times hb.time hw
  rw [← ha.flow] at hw'
  have hf := ((x.1.vf d).flow_add_pair ha.time hw').2
  rw [ha.flow, sub_add_cancel] at hf
  rw [hf]
  exact H.step_safe hj.le _ hw

/-- Per-step safety bounds on positions add up to a linear bound
on displacement of the sites from their initial positions. -/
lemma travel (j : ℕ) (hj : j ≤ n) :
    ‖A.T.spread (E.car L j x).1.1 - A.T.spread (A.init L x).1.1‖ ≤
      2 * E.h * j := by
  induction j with
  | zero => rw [E.car_zero, sub_self, norm_zero, Nat.cast_zero, mul_zero]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hi := ih hj'
    have h₁ := (H.step_safe hj' _ right_mem_uIcc).disp
    have h₂ := (H.step_safe hj 0 left_mem_uIcc).disp
    rw [(H.hop hj').flow] at h₁
    rw [VF.flow_zero, norm_sub_rev] at h₂
    rw [Nat.cast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (E.point L (j+1) x).1 _).trans
    refine (add_le_add h₂
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ hi))).trans ?_
    est

/-! ### Interior safety -/

section
omit H

private lemma norm_spread (A : Setup ι κ d) (q : Sites κ d) : ‖A.T.spread q‖ ≤ ‖q‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i =>
    norm_le_pi_norm q (A.T.site i)

omit [Fintype ι] [Fintype κ] in
private lemma spread_apply (A : Setup ι κ d) (q : Sites κ d) (i : ι) :
    A.T.spread q i = q (A.T.site i) := rfl

omit [Fintype κ] in
private lemma span_lip (A : Setup ι κ d) (q : Config ι d) (r : R κ d) :
    |‖q (A.T.bin 0) - q (A.T.sta A.i)‖ - ‖active A.i r‖| ≤
      2 * ‖q - A.T.spread r.1‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  have e : active A.i r = A.T.spread r.1 (A.T.bin 0) - A.T.spread r.1 (A.T.sta A.i) := by
    rw [active_apply, spread_apply, spread_apply, Train.site_bin, Train.site_sta]
  rw [e, sub_sub_sub_comm, two_mul]
  apply (norm_sub_le ..).trans
  exact add_le_add (norm_le_pi_norm (q - A.T.spread r.1) _) (norm_le_pi_norm (q - A.T.spread r.1) _)

private lemma dia_le (p q : Config ι d) : |diameter p - diameter q| ≤ 2 * ‖p - q‖ := by
  have h := (lipschitzWith_diameter (ι := ι) (d := d)).dist_le_mul p q
  rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat] at h

end

lemma initial_gap {j k} (hne : j ≠ k) :
    let q := (A.init L x).1.1
    n / E.h ≤ ‖q (Y.station j) - q (Y.station k)‖ := by
  let p : Other A.i := ⟨(Y.station j, Y.station k), Y.station_injective.ne hne,
    fun h => Y.station_ne_traveler _ h.1, fun h => Y.station_ne_traveler _ h.2⟩
  exact H.flight.initial p

/-- A pair of stations starts with a large gap. -/
lemma initial_dia [Nonempty κ] :
    n / E.h ≤ diameter (A.T.spread (A.init L x).1.1) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  let j := Y.other A.i i
  refine le_trans ?_ (le_diameter _ (A.T.sta j) (A.T.sta A.i))
  rw [spread_apply, spread_apply, Train.site_sta, Train.site_sta]
  exact H.initial_gap (Y.other_ne A.i i)

variable {j : ℕ} {t : ℝ} {y : Phase ι d}

/-- The active pair gap is at least linear in step index. -/
lemma gap_lower (hj : j ≤ n) (w : E.Window L x j t y) :
    (E.c + j) / (3 * E.h) ≤ ‖y.1 (A.T.bin 0) - y.1 (A.T.sta A.i)‖ := by
  have e := span_lip A y.1 (E.car L j x).1
  have g := (H.bounds hj).2.1
  est [e, g, w.safe.disp, H.flight.far, E.hpos, E.hc, Nat.cast_nonneg (α := ℝ) j]

lemma distance_init (hj : j ≤ n) (w : E.Window L x j t y) :
    ‖y.1 - A.T.spread (A.init L x).1.1‖ ≤ E.h + 2 * E.h * j :=
  (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add w.safe.disp (H.travel _ hj))

lemma gap_upper (hj : j ≤ n) (w : E.Window L x j t y) :
    ‖y.1 (A.T.bin 0) - y.1 (A.T.sta A.i)‖ ≤
      E.M.s (A.init L x) + 2 * (E.h + 2 * E.h * j) := by
  change _ ≤ ‖active A.i (A.init L x).1‖ + _
  est [span_lip A y.1 (A.init L x).1, H.distance_init hj w]

lemma dia_upper (hj : j ≤ n) (w : E.Window L x j t y) :
    diameter y.1 ≤ 2 * (E.h + 2 * E.h * n + ‖(A.init L x).1‖) := by
  have hs := (norm_spread A (A.init L x).1.1).trans (norm_fst_le _)
  est [diameter_le_norm y.1, H.distance_init hj w, hs, (Nat.cast_le (α := ℝ)).mpr hj, E.hpos]

/-- Diameter: combine a large exterior gap initially (with at most
linear motion in step index) and linear separation of the active gap. -/
lemma dia_lower [Nonempty κ] (hj : j ≤ n) (w : E.Window L x j t y) :
    n ≤ 14 * E.h ^ 3 * diameter y.1 := by
  have ha := (H.gap_lower hj w).trans (le_diameter ..)
  have hb := dia_le y.1 (A.T.spread (A.init L x).1.1)
  have h : n / E.h ≤ diameter y.1 + 4 * E.h * (E.c + j) := by
    est [hb, H.distance_init hj w, H.initial_dia, E.one_h, E.one_c]
  have h' : 4 * E.h * (E.c + j) ≤ 12 * E.h ^ 2 * diameter y.1 := by
    est [ha, E.hpos]
  est [h, h', E.one_h, diameter_nonneg y.1]

variable (r : E.Room L n B x C)
include r

lemma count_bounds : n ≤ E.h * L ∧ L ≤ E.h * n := by
  constructor
  · est [r.count.2, E.k_le, H.hL]
  · est [r.count.1, E.k_le, E.hk, H.hL]

omit H in lemma big : 10 * E.h ^ 2 ≤ C := by est [r.large, E.one_h]

lemma gap_window (hj : j ≤ n) (w : E.Window L x j t y) :
    ‖y.1 (A.T.bin 0) - y.1 (A.T.sta A.i)‖ ∈ Icc ((1+t)/C) (C*(1+t)) := by
  have ht := (H.along hj).duration
  constructor
  · apply le_trans _ (H.gap_lower hj w)
    est [big r, E.one_h, E.one_c, w.time.2, ht.2, Nat.cast_nonneg (α := ℝ) j]
  · apply (H.gap_upper hj w).trans
    est [big r, E.one_h, r.gap, w.time.1, ht.1, Nat.cast_nonneg (α := ℝ) j]

omit H in lemma large : E.h ≤ C := by est [big r, E.one_h]

lemma dia_window [Nonempty κ] (hj : j ≤ n) (w : E.Window L x j t y) :
    diameter y.1 ∈ Icc (L / C) (C * L) := by
  constructor
  · est [(H.count_bounds r).2, H.dia_lower hj w, r.large, E.hpos, diameter_nonneg y.1]
  · apply (H.dia_upper hj w).trans
    have hn : 2 ≤ (n : ℝ) := by est [H.long, E.hc, E.one_h]
    est [(H.count_bounds r).1, r.initial, hn, big r, E.one_h, H.hL]

lemma safe_window [Nonempty κ] (hj : j ≤ n) (w : E.Window L x j t y) :
    Safety A.T x.1 A.i L C t y := by
  have hc := large r
  have hi : C⁻¹ ≤ E.h⁻¹ := by est [hc, E.hpos]
  refine ⟨H.dia_window r hj w, hi.trans w.safe.sep, w.safe.speed.trans hc,
    ?_, ?_, ?_, H.gap_window r hj w⟩
  · rw [← H.mass hj]
    exact Icc_subset_Icc hi hc w.safe.binary
  · rw [← H.mass hj]
    exact hi.trans w.safe.angular
  · rw [← H.mass hj]
    exact w.safe.bound.trans (neg_le_neg hi)

/-! ### Backward extrapolation -/

omit H r in
private lemma secant_error (a r r' : R κ d) (u z : D ι κ d) {j n b : ℝ}
    (hj : 0 ≤ j) (hn : j ≤ n)
    (h : ‖r - (a + j • W z)‖ ≤ b) (h' : ‖r' - (a + n • W z)‖ ≤ b) :
    ‖r - r' - (j - n) • W u‖ ≤ 2*b + n * ‖u - z‖ := by
  rw [show r - r' - (j - n) • W u =
    (r - (a + j • W z) - (r' - (a + n • W z))) + (n - j) • (W u - W z) by vector]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_sub_le ..).trans ?_) ?_
  · rw [two_mul]; exact add_le_add h h'
  · rw [← map_sub, norm_smul, Real.norm_eq_abs]
    have hw : ‖W (u-z)‖ ≤ ‖u-z‖ := by
      rw [W_apply]
      exact (norm_snd_le _).trans (norm_snd_le _)
    est [hw, hj, hn]

omit H r in
private lemma extrapolate (A : Setup ι κ d) (q : Config ι d) (r r' : R κ d)
    (v : Sites κ d) (τ : ℝ) {p t b h : ℝ}
    (hr : ‖r - r' - p • (τ • v, τ)‖ ≤ b)
    (hq : ‖q - A.T.spread r.1‖ ≤ h)
    (ht : |t - r.2| ≤ h)
    (hv : ‖v‖ ≤ 2*h) :
    ‖q - A.T.spread (r'.1 + (t - r'.2) • v)‖ ≤ (h+b)*(1+2*h) := by
  have hp : ‖r.1 - r'.1 - p • τ • v‖ ≤ b := (norm_fst_le _).trans hr
  have hc : |r.2 - r'.2 - p*τ| ≤ b := (norm_snd_le _).trans hr
  have he : ‖(t - r'.2 - p*τ) • v‖ ≤ (h+b)*(2*h) := by
    rw [norm_smul, Real.norm_eq_abs]
    est [hv, hc, ht]
  have hd : ‖r.1 - (r'.1 + (t - r'.2) • v)‖ ≤ b + (h+b)*(2*h) := by
    rw [show r.1 - (r'.1 + (t - r'.2) • v) =
      r.1 - r'.1 - p • τ • v - (t - r'.2 - p*τ) • v by vector]
    exact (norm_sub_le ..).trans (add_le_add hp he)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A.T.spread r.1) _).trans
  rw [← map_sub, mul_add, mul_one, add_assoc h b]
  exact add_le_add hq ((norm_spread ..).trans hd)

omit r in
lemma velocity_le (hj : j ≤ n) : ‖(E.car L j x).2.v‖ ≤ 2 * E.h := by
  apply ((norm_fst_le (E.car L j x).2.2).trans (norm_snd_le _)).trans
  est [(H.bounds hj).1, E.warm.bounded _ H.flight.data, E.one_h]

omit r in
lemma line_bound (hj : j ≤ n) :
    ‖(E.car L j x).1 - (L • A.nom x + A.shift x + (j : ℝ) • W (E.target L x))‖ ≤
      E.c * Many.err n B := by
  rw [← line_eq]
  exact (H.bounds hj).2.2.2

lemma straight_window (hj : j ≤ n) (w : E.Window L x j t y) :
    ‖y.1 - A.T.spread ((E.car L n x).1.1 +
      (A.s.time t - E.tick L n x) • (E.car L n x).2.v)‖ ≤ Real.sqrt L := by
  have he := secant_error _ _ _ (E.car L n x).2 _ (Nat.cast_nonneg j) (Nat.cast_le.mpr hj)
    (H.line_bound hj) (H.line_bound le_rfl)
  rw [(H.consistent le_rfl).correct] at he
  have htime (s : Side) (a b : ℝ) : |s.time a - b| = |a - s.time b| := by
    cases s
    · rfl
    · rw [← abs_neg, neg_sub]
      simp [add_comm]
  have ht : |A.s.time t - E.tick L j x| ≤ E.h := by
    rw [htime, abs_of_nonneg w.time.1]
    exact w.time.2
  exact (extrapolate A _ _ _ _ _ he w.safe.disp ht (H.velocity_le le_rfl)).trans r.error

/-! ### Assemble -/

omit r in
lemma duration_eq : L * (A.actual L n x).2 = E.tick L n x := by
  rw [H.actual_eq]
  exact mul_div_cancel₀ _ H.hL.ne'

lemma duration : A.s.time (A.actual L n x).2 ∈ Icc C⁻¹ C := by
  have hd := (H.along le_rfl).duration
  rw [← H.duration_eq, side_mul] at hd
  constructor
  · est [hd.1, (H.count_bounds r).2, big r, E.one_h, H.hL]
  · est [hd.2, (H.count_bounds r).1, big r, E.one_h, H.hL]

lemma portion [Nonempty κ] (hp : ⟪x.2.1.1.2, x.2.1.2.2⟫ = 0) :
    Portion A.T x.1 A.i A.s L C (A.actual L n x).2
      ((A.T.dock A.i).write (Train.split A.i) x.1 L⁻¹ x.2)
      (A.T.write x.1 L⁻¹ (A.actual L n x).1) := by
  have hi := Nat.zero_le n
  have h0 := H.start
  rw [project_fixed hp, Prod.eta] at h0
  rw [← h0, H.finish]
  refine ⟨H.duration r, H.good hi, H.good le_rfl, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_⟩
  · rw [H.duration_eq]
    exact (H.along le_rfl).time
  · rw [H.duration_eq]
    exact (H.along le_rfl).flow
  · rw [← side_mul, H.duration_eq] at ht
    obtain ⟨_, hj, w⟩ := H.window t ht
    exact H.safe_window r hj w
  · rw [← side_mul, H.duration_eq] at ht
    obtain ⟨_, hj, w⟩ := H.window t ht
    rw [H.duration_eq, H.sites_pos le_rfl, H.sites_vel le_rfl]
    exact H.straight_window r hj w
  · rw [← H.mass hi]
    exact (H.step hi).spacing _ ⟨ht.1, ht.2.trans (by est [large r, E.one_h])⟩
  · intro j k ne
    have h := A.T.sites_station x.1 (E.point L 0 x).1
    rw [← h, ← h, H.sites_pos hi, car_zero]
    exact le_trans (by est [big r, E.one_h, (H.count_bounds r).2, H.hL]) (H.initial_gap ne)

end Ride
end OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup.Engine

/-!
## Uniform buffers; conclusion of flight estimates (Paper I §K)

Choose analytic buffers after fixing an upper bound S on the
initial distance of the active pair. On this neighborhood the
launch for isolation remains valid; we obtain analyticity of the
isolated limit. For actual flights we give ABound estimates under
a clearance hypothesis on a smaller tube.

We then close the estimates, in particular verifying this clearance
on the tube of interest from the assumed clearance of the prediction
at the single initial datum. Final result `flights` is the `Flights`
part of `K.Spec`, conditional only on the step and iteration lemmas.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup.Engine

open Step Metric

private lemma compact_aBound {X Y : Type} [FastBox X] [FastBox Y]
    {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : AnalyticOnNhd ℝ f s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ in atTop, ∀ x ∈ s, ABound μ⁻¹ f x μ ∧ ABound μ⁻¹ (fun y => f y - f x) x ε := by
  obtain ⟨r, hr, M, hM, h⟩ := exists_aBound_compact hf hs
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop r⁻¹,
    eventually_ge_atTop (2*M/(r*ε))] with μ hμ h₁ h₂ x hx
  have h₃ : μ⁻¹ ≤ r := by est [hr, h₁]
  exact ⟨((h x hx).shrink h₃).mono hμ, ((h x hx).variation h₃).mono (by est [hε, hr, h₁, h₂])⟩

private lemma compact_ball {X : Type} [PseudoMetricSpace X] {s t : Set X}
    (hs : IsCompact s) (h : ∀ x ∈ s, t ∈ 𝓝 x) :
    ∀ᶠ μ in (atTop : Filter ℝ), ∀ x ∈ s, ball x μ⁻¹ ⊆ t := by
  obtain ⟨r, hr, hsub⟩ := hs.exists_thickening_subset_open (t := interior t)
    isOpen_interior (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  filter_upwards [eventually_ge_atTop r⁻¹] with μ hμ x hx y hy
  exact interior_subset (hsub (ball_subset_thickening hx r
    (ball_subset_ball (by est [hr, hμ]) hy)))

variable {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ] {A : Setup ι κ d} {k : ℝ}
  (E : A.Engine k)

/-- Uniform analytic neighborhood; μ is a large constant. -/
structure Buffer (S μ : ℝ) (x : Z ι κ d) : Prop where
  pos : 0 < μ
  locus : ball x μ⁻¹ ⊆ {y | E.Ready S y}
  encode : ABound μ⁻¹ A.encode x μ
  nom : ABound μ⁻¹ A.nom x μ
  shift : ABound μ⁻¹ A.shift x μ
  nom_mov : ABound μ⁻¹ (fun y => A.nom y - A.nom x) x (1/(4*k*E.c))
  shift_mov : ABound μ⁻¹ (fun y => A.shift y - A.shift x) x (1/(4*k*E.c))
  data_mov : ABound μ⁻¹ (fun y => A.data y - A.data x) x (1/E.c)

lemma buffers {r : ℝ} (hr : E.cut < r) (S : ℝ) :
    ∀ᶠ μ in atTop, ∀ x, A.Locus k r S x → E.Buffer (S+1) μ x := by
  have hs := A.compact_locus k r S
  have h₁ : 0 < 1/(4*k*E.c) := by est [E.hk, E.cpos]
  have h₂ : 0 < 1/E.c := by est [E.cpos]
  filter_upwards [
    eventually_gt_atTop 0,
    compact_ball (t := {y | E.Ready (S+1) y}) hs (fun _ hx => E.eventually_ready hr hx),
    compact_aBound hs (fun _ hx => (A.nc_encode (Locus.hp hx)).analyticAt) zero_lt_one,
    compact_aBound hs (fun _ hx => (Locus.nc_nom hx).analyticAt) h₁,
    compact_aBound hs (fun _ hx => (Locus.nc_shift hx).analyticAt) h₁,
    compact_aBound hs (fun _ hx => (Locus.nc_data hx).analyticAt) h₂]
    with μ hμ h he hn hs hd x hx
  exact ⟨hμ, h x hx, (he x hx).1, (hn x hx).1, (hs x hx).1,
    (hn x hx).2, (hs x hx).2, (hd x hx).2⟩

namespace Buffer

variable {E} {S μ : ℝ} {x : Z ι κ d} (H : E.Buffer S μ x)
include H

lemma rpos : 0 < μ⁻¹ := inv_pos.mpr H.pos

lemma ready : E.Ready S x := H.locus (mem_ball_self H.rpos)

lemma vary (L : ℝ) : Many.Variation E.M E.c μ⁻¹ x (A.init L) := by
  refine ⟨H.rpos, H.data_mov, ?_⟩
  have h := H.shift_mov.clm (active A.i)
  have h' := h.mono (N := E.M.s (A.init L x) / E.c)
    (by est [E.hk, E.one_c, norm_active (d := d) A.i, (E.launch L H.ready).far])
  refine h'.congr fun y _ => ?_
  change active A.i (A.init L y).1 - active A.i (A.init L x).1 = _
  rw [active_init, active_init, ← map_sub]

lemma gap_mov {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : L ≤ k * n) (p : Other A.i) :
    ABound μ⁻¹ (fun y => gap p (A.init L y).1 - gap p (A.init L x).1) x (n/E.c) := by
  have h := (((ABound.const L).smul H.nom_mov).add H.shift_mov).clm (gap p)
  have h' := h.mono (N := n / E.c)
    (by est [E.hk, E.one_c, hL, hn, norm_gap (d := d) p])
  refine h'.congr fun y _ => ?_
  rw [init_fst, init_fst, ← map_sub, add_sub_add_comm, ← smul_sub]

lemma target (L : ℝ) : ABound μ⁻¹ (E.target L) x E.c :=
  E.bounds.analyticLimit (E.launch L H.ready) (H.vary L)

/-! ### Isolated estimate -/

omit H in
private lemma norm_offset (i : Option κ) : ‖Y.offset (d := d) i‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
  rw [Y.offset_apply, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (norm_le_pi_norm ..) (norm_le_pi_norm ..))

lemma abound_far :
    ABound μ⁻¹ (fun y : Z ι κ d => far A.T y.1 A.i A.s y.2.1) x (2*E.c) := by
  have h := H.target 1
  have h' := (h.snd.fst.clm (Y.offset A.i)).prodMk h.fst.snd
  refine (h'.mono (N := 2*E.c) (by est [norm_offset (d := d) A.i, E.cpos])).congr ?_
  intro y hy
  exact (E.arc (H.locus hy) one_ne_zero).far_eq

lemma isolated {C : ℝ} (hμ : μ ≤ C) (hc : 2*E.c ≤ C) :
    Isolated A.T x.1 A.i A.s x.2.1 C := by
  apply E.isolated_of_abound H.ready (by est [E.hc, E.one_h, hc])
  let x' := (x.1, x.2.1)
  let f (y : Mass ι × Triple.Pt d) : Z ι κ d := (y.1, y.2, x.2.2)
  have hf : ABound μ⁻¹ (fun y => f y - f x') x' μ⁻¹ := by
    have hi : ABound μ⁻¹ (fun y => y - x') x' μ⁻¹ := ABound.sub_center
    have hz : ABound μ⁻¹ (fun _ => x.2.2 - x.2.2) x' μ⁻¹ := by
      simp only [sub_self]
      exact ABound.zero.mono H.rpos.le
    have hr := hi.fst.prodMk (hi.snd.prodMk hz)
    simp only [max_self] at hr
    exact hr
  exact ((H.abound_far.comp (f := f) (x := x') hf H.rpos).mono hc).shrink
    (by est [hμ, H.pos])

/-! ### Perturbing the prediction -/

variable {L : ℝ} {n : ℕ}

lemma init_bound (hL : 0 ≤ L) :
    ‖(A.init L x).1‖ ≤ L*μ + μ := by
  rw [init_fst]
  est [H.nom.norm_le H.rpos, H.shift.norm_le H.rpos, hL]

lemma gap_bound (L : ℝ) {y} (hy : y ∈ ball x μ⁻¹) : E.M.s (A.init L y) ≤ 2*μ := by
  change ‖active A.i (A.init L y).1‖ ≤ _
  rw [active_init]
  apply le_trans ((active A.i).le_opNorm _)
  est [norm_active (d := d) A.i, H.shift.bound y hy]

lemma abound_line (hL : 0 ≤ L) {j} (hj : j ≤ n) :
    ABound μ⁻¹ (E.line L j) x (L*μ+μ+n*E.c) := by
  have hw : ABound μ⁻¹ (fun y => W (E.target L y)) x E.c :=
    (H.target L).snd.snd
  have h := (((ABound.const L).smul H.nom).add H.shift).add
    ((ABound.const (j : ℝ)).smul hw)
  have h' := h.mono (N := L*μ+μ+n*E.c)
    (by est [hL, E.cpos, (Nat.cast_le (α := ℝ)).mpr hj, Nat.cast_nonneg (α := ℝ) j])
  exact h'.congr (fun y _ => E.line_eq L j y)

omit H in
private lemma varies {X Y : Type} [FastBox X] [FastBox Y] {f : X → Y} {x y}
    {r M t : ℝ} (hr : 0 < r) (hf : ABound r f x M)
    (hd : dist y x ≤ t) (ht : t < r) :
    ‖f y - f x‖ ≤ 2 * M * t / r := by
  have h : ABound r (fun z => f z - f x) x (2*M) :=
    (hf.sub (ABound.const _)).mono (by rw [two_mul]; exact add_le_add le_rfl (hf.norm_le hr))
  refine (h.schwarz (sub_self _) (mem_ball.mpr (hd.trans_lt ht))).trans ?_
  est [hr, hf.nonneg hr, hd]

lemma line_gap (hL : 0 < L) {y} {t} (hd : dist y x ≤ t) (ht : t < μ⁻¹)
    {j} (hj : j ≤ n) (p : Other A.i) :
    L * ‖gap p (A.track L j x)‖ ≤
      ‖gap p (E.line L j y)‖ + 2 * (2 * (L*μ + μ + n*E.c) * t / μ⁻¹ + μ) := by
  have hd' := varies H.rpos (H.abound_line hL.le hj) hd ht
  have he : L • A.track L j x =
      E.line L j y - (E.line L j y - E.line L j x + A.shift x) := by
    rw [← sub_sub, sub_sub_cancel, E.line_track H.ready hL.ne', add_sub_cancel_right]
  nth_rw 1 [← Real.norm_of_nonneg hL.le]
  rw [← norm_smul, ← map_smul, he, map_sub]
  apply (norm_sub_le ..).trans
  refine add_le_add le_rfl (((gap p).le_opNorm _).trans ?_)
  exact mul_le_mul (norm_gap p)
    ((norm_add_le ..).trans (add_le_add hd' (H.shift.norm_le H.rpos)))
    (norm_nonneg _) zero_le_two

/-! ### Error from full to isolated -/

variable {B : ℝ}

lemma internal_error (hf : E.Ride S L n B x)
    (hL : 1 ≤ L) (hn : L ≤ k * n) :
    ABound (μ⁻¹ * (B/n)) (fun y => (E.car L n y).2 - E.target L y)
      x (E.c * (n / B^2)) ∧
    ABound (μ⁻¹ * (B/n)) (fun y => (E.car L n y).1 - E.line L n y)
      x (E.c * Many.err n B) :=
  E.bounds.analytic hf.flight (H.vary L) (H.gap_mov hL hn)

lemma end_error (hf : E.Ride S L n B x)
    (hL : 1 ≤ L) (hn : L ≤ k * n) :
    ‖(E.car L n x).2 - E.target L x‖ ≤ E.c * (n / B^2) :=
  (H.internal_error hf hL hn).1.norm_le (mul_pos H.rpos
    (div_pos hf.flight.pos (hf.flight.pos.trans_le hf.flight.le)))

lemma error (hL : 1 ≤ L) (hn : L ≤ k * n)
    {t : ℝ} (hp : 0 < t) (ht : t ≤ μ⁻¹ * (B/n))
    (hf : ∀ y ∈ ball x t, E.Ride S L n B y) :
    ABound t (fun y => A.actual L n y - A.expected L n y) x
      (2 * μ * max (L⁻¹ * (E.c * Many.err n B + μ)) (E.c * (n / B^2))) := by
  have hf0 := hf x (mem_ball_self hp)
  have ht' : t ≤ μ⁻¹ := by est [H.pos, hf0.flight.pos, hf0.flight.le, ht]
  obtain ⟨hd, hr⟩ := H.internal_error hf0 hL hn
  have hp := (ABound.const L⁻¹).smul ((hr.shrink ht).add (H.shift.shrink ht'))
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hf0.hL.le)] at hp
  have h := (H.encode.shrink ht').clm_apply (hp.prodMk (hd.shrink ht))
  exact h.congr (fun y hy => (hf y hy).difference)

end Buffer

/-! ### Scalar inequalities

Here we check that the numerical conditions in all these estimates
hold uniformly: once C (both flight-size threshold and error constant)
is sufficiently large.
-/

/-- Collect the required inequalities. B is a safety lower bound on
straight exterior gaps, in encounter units; we'll take δ n / (2k). -/
@[mk_iff] structure Scales (k h c μ C L : ℝ) (n : ℕ) (δ B : ℝ) : Prop where
  long : 2*μ ≤ n
  pos : 0 < B
  le : B ≤ n
  large : (n:ℝ)^3 ≤ B^4
  clear : B ≤ L*δ/2
  small : δ/C < μ⁻¹
  radius : δ/C ≤ μ⁻¹ * (B/n)
  shift :
    2 * (2 * (L*μ + μ + n*c) * (δ/C) / μ⁻¹ + μ) ≤ L*δ/(2*k)
  extrapolate :
    (h + (2 * (c * Many.err n B) + n * (c * (n/B^2)))) * (1 + 2*h) ≤ Real.sqrt L
  error :
    2 * μ * max (L⁻¹ * (c * Many.err n B + μ)) (c * (n / B^2)) ≤
      C * (1 + Real.log L) / (L * δ^2)

private lemma scales {h c μ : ℝ} (hk : 1 ≤ k) (hμ : 0 < μ) :
    ∀ᶠ C in atTop, ∀ (L : ℝ) (n : ℕ) (δ : ℝ), 1 ≤ L → C ≤ L →
      k⁻¹ ≤ n/L → n/L ≤ k → 0 < δ → δ ≤ 1 → 1 ≤ L*δ^6 →
      Scales k h c μ C L n δ (δ * n / (2*k)) := by
  rw [eventually_atTop]
  -- Otherwise take a family of failures at C → ∞. But then all terms
  -- have simple size estimates eventually:
  -- n ≍ L,  B ≍ δ L,  1/δ ≤ L^(1/6).
  -- For example n²/B² = O(L^(1/3)) suffices for extrapolation.
  by_contra! bad
  choose C hC L n δ hL hs h₁ h₂ hδ hd hr hn using bad
  have hlog (i) : Real.log (n i) ≤ Real.log k + Real.log (L i) := by
    have hp : 0 < (n i : ℝ) := by est [hk, hL i, h₁ i]
    rw [← Real.log_mul (by est [hk]) (by est [hL i])]
    exact Real.log_le_log hp (by est [hL i, h₂ i])
  have he : ∀ᶠ i in atTop, Scales k h c μ (C i) (L i) (n i) (δ i)
      (δ i * n i / (2*k)) := by
    simp only [scales_iff, Many.err]
    growth [hk, hμ, hC, hL, hs, h₁, h₂, hδ, hd, hr, hlog]
  obtain ⟨i, hi⟩ := he.exists
  exact hn i hi

/-! ### Ready for the ride

We now have clearance as needed by Many, even allowing perturbation
of the input by δ/C.
-/

section
variable {E} {μ r S C L δ B : ℝ} {n : ℕ} {x : Z ι κ d}
  (H : E.Buffer (S+1) μ x)
  (hs : Scales k E.h E.c μ C L n δ B)
  (ha : Allowed A.T x.1 A.i A.s L n x.2 k r S C δ)
  (hC : 1 ≤ C)
include H hs ha hC

private lemma ride {y} (hd : dist y x ≤ δ/C) : E.Ride (S+1) L n B y := by
  have hy : y ∈ ball x μ⁻¹ := mem_ball.mpr (hd.trans_lt hs.small)
  have hL : 0 < L := zero_lt_one.trans_le (hC.trans ha.large)
  have hl (p : Other A.i) {j} (hj : j ≤ n) :
      L * ‖gap p (A.track L j x)‖ ≤ ‖gap p (E.line L j y)‖ + L*δ/(2*k) :=
    (H.line_gap hL hd hs.small hj p).trans (add_le_add le_rfl hs.shift)
  have hg := A.track_clear L n x hL ha.clear
  refine ⟨H.locus hy, hL, ⟨E.launch L (H.locus hy),
    (H.gap_bound L hy).trans hs.long, hs.pos, hs.le, hs.large, ?_, ?_⟩⟩
  · intro p
    have hi := hl p (Nat.zero_le n)
    rw [line_zero] at hi
    change n / E.h ≤ ‖gap p (A.init L y).1‖
    est [hi, (hg p).1, hL, E.hk, E.hh, ha.width.2, ha.count.2]
  · intro j hj p
    change B ≤ ‖gap p (E.line L j y)‖
    est [hs.clear, hl p hj, (hg p).2 j hj, hL, E.hk, ha.width.1]

private lemma estimates [Nonempty κ] (hh : 100 * E.h ^ 4 ≤ C) (hm : 8*μ ≤ C) :
    Estimates A.T x.1 A.i A.s L n x.2 C δ := by
  have hL := hC.trans ha.large
  have hn : L ≤ k*n := by est [ha.count.1, hL, E.hk]
  have hp : 0 < δ/C := by est [ha.width.1, hC]
  have hf : ∀ y ∈ ball x (δ/C), E.Ride (S+1) L n B y :=
    fun _ hy => ride H hs ha hC (mem_ball.mp hy).le
  refine ⟨(H.error hL hn hp hs.radius hf).mono hs.error, ?_⟩
  have hf0 := hf _ (mem_ball_self hp)
  refine hf0.portion ⟨Ioo_subset_Icc_self ha.count, hh, ?_, ?_, ?_⟩
  · est [H.gap_bound L (mem_ball_self H.rpos), hm]
  · est [H.init_bound hf0.hL.le, hL, hm, H.pos]
  · apply le_trans _ hs.extrapolate
    have he := H.end_error hf0 hL hn
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)))) (by est [E.one_h])

end

/-! ### Assemble -/

private structure Here (A : Setup ι κ d) (k r S C : ℝ) : Prop where
  isolated (m : Mass ι) (p : Triple.Pt d)
      (cone : Cone A.T m A.s p k r) (hp : ‖p.1.1‖ < S) : Isolated A.T m A.i A.s p C
  flight (L : ℝ) (n : ℕ) (x : Z ι κ d) (δ : ℝ)
      (ha : Allowed A.T x.1 A.i A.s L n x.2 k r S C δ) :
    Estimates A.T x.1 A.i A.s L n x.2 C δ
  runs : RunsFly A.T A.i A.s d k r S C

variable [Nonempty κ]

include E in
private lemma eventually_here :
    ∀ᶠ r in atTop, ∀ S, ∀ᶠ C in atTop, Here A k r S C := by
  filter_upwards [eventually_gt_atTop E.cut] with r hr S
  obtain ⟨μ, hμ, hbu⟩ := ((eventually_gt_atTop 0).and (E.buffers hr S)).exists
  have hk : 0 < k := zero_lt_one.trans_le E.hk
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2*E.c),
    eventually_ge_atTop (100*E.h^4), eventually_ge_atTop (8*μ),
    scales (h := E.h) (c := E.c) E.hk hμ]
    with C hC hc hh hm hs
  have useCase (L : ℝ) (n : ℕ) (x : Z ι κ d) (δ : ℝ)
      (ha : Allowed A.T x.1 A.i A.s L n x.2 k r S C δ) :
      Estimates A.T x.1 A.i A.s L n x.2 C δ ∧
      (∀ y, dist y x ≤ δ/C → ∃ B, E.Ride (S+1) L n B y) := by
    have H := hbu x (locus_of_cone hk ha.cone ha.bounded ha.exterior)
    have hs' := hs L n δ (hC.trans ha.large) ha.large ha.count.1.le ha.count.2.le
      ha.width.1 ha.width.2 ha.room
    exact ⟨estimates H hs' ha hC hh hm, fun _ hd => ⟨_, ride H hs' ha hC hd⟩⟩
  constructor
  · intro m p cone hp
    have hx := hbu (m, p, 0) (locus_of_cone hk cone hp (by simpa using hk))
    exact hx.isolated (by est [hm, hμ]) hc
  · exact fun L n x δ ha => (useCase L n x δ ha).1
  · intro α R y L n hy hL hn hp
    apply E.runs_actual (S := S+1) hy hL hn
    filter_upwards [hp]
    rintro a ⟨m, u, δ, ha, hd⟩
    exact ⟨hC.trans ha.large, (useCase _ _ (m, u) δ ha).2 _ hd⟩

public lemma flights (hh : Step.Spec) (he : Many.Estimates) (hn : Many.Algorithm)
    (T : Train ι κ) (hd : d = 2 ∨ d = 3) :
    Flights T d := by
  constructor
  · intro k hk
    let a (i : Option κ) (s : Side) : Setup ι κ d := ⟨T, i, s⟩
    have h (i s) : ∀ᶠ r in atTop, ∀ S, ∀ᶠ C in atTop, Here (a i s) k r S C := by
      obtain ⟨E⟩ := engine hh he hn hd (a i s) hk
      exact E.eventually_here
    obtain ⟨r, hr, h₁⟩ := ((eventually_ge_atTop 1).and
      (eventually_all.mpr fun i => eventually_all.mpr (h i))).exists
    refine ⟨r, hr, fun S => ?_⟩
    obtain ⟨C, hC, h₂⟩ := ((eventually_ge_atTop 1).and
      (eventually_all.mpr fun i => eventually_all.mpr (fun s => h₁ i s S))).exists
    exact ⟨C, ⟨hC,
      fun i s m p => (h₂ i s).isolated m p,
      fun i s m L n u => (h₂ i s).flight L n (m, u),
      fun i s => (h₂ i s).runs⟩⟩
  · intro a ha Q hQ m _
    exact fly_move T ha hQ m

end OAI.MathematicalPhysics.NewtonianGravity.One.K.Setup.Engine
