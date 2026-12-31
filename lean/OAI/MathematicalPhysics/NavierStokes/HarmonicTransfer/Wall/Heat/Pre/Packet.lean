module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Green
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.Pre.Approximate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.Pre.TwoFirstOrderGreenKernels

/-!
# Focusing column: assembly

For angular mean the normalized column has fourth-order symbol.
For other angular modes the symbol is second-order, with a factor
of the absolute angular harmonic number in the stiffness coefficient.

All the estimates of the normalized inverse are homogeneous with
constants independent of the mode. Here we assemble these inverses,
establishing `FocusingFixedPoint.GreenLaw`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Removing the spectral mass

Neumann series, on the native focus cylinder. It's enough to feed
back a multiplication operator against the normalized inverse.
In particular this keeps uniformity with respect to all the
nonincreasing-in-scale majorants.
-/

namespace HarmonicTransfer.Wall.Heat.Pre
open Analysis.AsymptoticField Set FocusingFixedPoint
open scoped FastPack

variable [Scale]
open Filter Topology

variable {m : Mode} {f g : Native} {t z : 𝓡}

namespace Regular

lemma zero_field : Regular 0 :=
  ⟨.zero, .zero, fun x _ _ => TrigonometricField.zero_apply x⟩

lemma add (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  ⟨hf.time.add hg.time, hf.space.add hg.space,
   fun _ hx h => by rw [TrigonometricField.add_apply, hf.zero _ hx h, hg.zero _ hx h, add_zero]⟩

lemma smul (hf : Regular f) (c : 𝓒) : Regular (c • f) :=
  ⟨hf.time.smul _, hf.space.smul _, fun _ hx h =>
    by rw [TrigonometricField.smul_apply, hf.zero _ hx h, smul_zero]⟩

lemma neg (hf : Regular f) : Regular (-f) :=
  ⟨hf.time.neg, hf.space.neg, fun _ hx h =>
    by rw [TrigonometricField.neg_apply, hf.zero _ hx h, neg_zero]⟩

lemma limit {u : ℕ → Native} (hu : ∀ n, Regular (u n))
    (h : Tendsto u atTop (𝓝 f)) : Regular f where
  time := (TrigonometricField.isClosed_rate square.t).mem_of_tendsto h
    (Eventually.of_forall fun _ => (hu _).time)
  space := (TrigonometricField.isClosed_rate square.z).mem_of_tendsto h
    (Eventually.of_forall fun _ => (hu _).space)
  zero x hx e :=
    (isClosed_eq (TrigonometricField.evL x).continuous continuous_const).mem_of_tendsto h
      (Eventually.of_forall fun _ => (hu _).zero x hx e)

lemma profile_mul {p w} (hf : Regular f) (hp : Profile p w) :
    Regular (FocusingFixedPoint.clock p 0 * f) := by
  obtain ⟨a, ha⟩ := hp.bounded
  have h := (chart.horizontal_iff square _).mpr
    ⟨hp.real, a, fun _ hx => (hp.pays hx).mono (ha _ hx.1)⟩
  exact ⟨(h.t _).mul hf.time, (h.z _).mul hf.space,
    fun _ hx h => by rw [TrigonometricField.mul_apply, hf.zero _ hx h, mul_zero]⟩

lemma feedback_mul (hf : Regular f) (m : Mode) :
    Regular (m.feedback * f) := by
  rw [Mode.feedback, Mode.beta, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  exact (((hf.profile_mul stiff_profile).profile_mul waveProfile).smul _).smul _

end Regular

lemma star_waveTime : star waveTime = waveTime := by
  ext ⟨t, z⟩ hx
  rw [TrigonometricField.star_apply, waveTime_val hx.1]
  simp

namespace Mode

variable (m : Mode)

lemma star_feedback : star m.feedback = m.feedback := by
  ext ⟨t, z⟩ hx
  rw [TrigonometricField.star_apply, feedback, TrigonometricField.smul_apply, m.beta_val hx.1]
  simp

lemma feedback_small (ht : t ∈ win.tile.dom) (z) :
    ‖m.feedback (t, z)‖ ≤ ‖Dawn‖ ^ 2 * (‖S‖ * ‖gap‖ ^ 2) := by
  have hx : (t, z) ∈ win.slab.dom := ⟨ht, trivial⟩
  rw [feedback, beta, TrigonometricField.smul_apply,
    TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    waveTime_val ht, stiffness_apply hx, norm_smul, norm_smul, norm_mul, norm_pow, norm_pow,
    norm_algebraMap', norm_algebraMap', norm_algebraMap', norm_algebraMap', m.unit,
    one_mul, ← mul_assoc (‖Dawn‖ ^ 2), mul_comm]
  gcongr
  · exact norm_time_le ht
  · exact norm_stiff_le ht

lemma paid_tsum {u : ℕ → Native} {A} (hs : Summable u)
    (h : ∀ n, m.Paid t z A (u n)) : m.Paid t z A (∑' n, u n) := by
  have hL (L : Native →L[𝓒] 𝓒) (p : ∀ n, ‖L (u n)‖ ≤ A) :
      ‖L (∑' n, u n)‖ ≤ A := by
    rw [L.map_tsum hs]
    exact (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le p)
  let e := TrigonometricField.evL (b := win.slab) (t, z)
  constructor
  · exact hL e (fun _ => (h _).val)
  · rw [← norm_smul]
    refine hL (t • e.comp vel) ?_
    intro n
    rw [smul_apply, norm_smul]
    exact (h n).speed
  · rw [← norm_smul]
    refine hL (m.beta (t, z) • e.comp (mom _)) ?_
    intro n
    rw [smul_apply, norm_smul]
    exact (h n).space

end Mode

namespace Pair

variable (P : Pair m)

def err : ℕ → Native → Native
  | 0 => id
  | n + 1 => fun f => -(m.feedback * P.stent (err n f))

def term (n : ℕ) (f : Native) := P.stent (P.err n f)

/-- Sum corrections for the tiny mass to get an exact inverse. -/
def exactSolve (f : Native) := ∑' n, P.term n f

lemma err_succ (n) (f) : P.err (n + 1) f = -(m.feedback * P.term n f) := rfl

lemma regular_err (hf : Regular f) (n) : Regular (P.err n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ((P.regular_stent ih).feedback_mul m).neg

lemma norm_term (hf : Regular f) (n) : ‖P.term n f‖ ≤ ‖P.err n f‖ :=
  TrigonometricField.norm_le (by
    rintro ⟨_, _⟩ hx
    exact (P.paid_stent (P.regular_err hf n)
      (fun _ _ _ _ => TrigonometricField.norm_apply_le _ _) hx.1 _).val)

lemma summ_err (hf : Regular f) : Summable (fun n => ‖P.err n f‖) := by
  let c := ‖Dawn‖ ^ 2 * (‖S‖ * ‖gap‖ ^ 2)
  have h : ‖m.feedback‖ ≤ c := TrigonometricField.norm_le (by
    rintro ⟨_, _⟩ hx
    exact m.feedback_small hx.1 _)
  refine summable_of_ratio_norm_eventually_le (h.trans_lt gap_tiny)
    (Eventually.of_forall fun n => ?_)
  simp only [norm_norm, P.err_succ, norm_neg]
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (P.norm_term hf n) (norm_nonneg _))

lemma summ (hf : Regular f) : Summable (fun n => P.term n f) :=
  (P.summ_err hf).of_norm_bounded (P.norm_term hf)

lemma regular (hf : Regular f) : Regular (P.exactSolve f) := by
  refine Regular.limit ?_ (P.summ hf).hasSum.tendsto_sum_nat
  intro n
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact .zero_field
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (P.regular_stent (P.regular_err hf n))

lemma back_err {A} (hf : Regular f) (hb : Back f t A) (n) : Back (P.err n f) t A := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro v hv h z
    rw [P.err_succ, TrigonometricField.neg_apply, norm_neg, TrigonometricField.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((m.feedback_small hv z).trans gap_tiny.le)).trans
        (P.paid_stent (P.regular_err hf n) (ih.before h) hv z).val

lemma paid {A} (hf : Regular f) (hb : Back f t A) (ht : t ∈ win.tile.dom) (z) :
    m.Paid t z A (P.exactSolve f) :=
  m.paid_tsum (P.summ hf) (fun n => P.paid_stent (P.regular_err hf n)
    (P.back_err hf hb n) ht z)

lemma norm_le (hf : Regular f) : ‖P.exactSolve f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le (by
    rintro ⟨_, _⟩ hx
    exact (P.paid hf (fun _ _ _ _ => TrigonometricField.norm_apply_le _ _) hx.1 _).val)

lemma rig : RigOn P.exactSolve {f | Regular f} := by
  have e (n) : RigOn (P.err n) {f | Regular f} := by
    induction n with
    | zero => exact RigOn.id
    | succ n ih =>
      exact ((RigOn.const _).mul (P.rig_stent.comp ih
        (fun _ hf => P.regular_err hf n))).neg
  exact RigOn.tsum (f := P.term) (fun n => P.rig_stent.comp (e n)
    (fun _ hf => P.regular_err hf n)) (fun _ hf => P.summ hf)

lemma solve_star_native (hf : Regular f) :
    P.exactSolve (star f) = star (P.exactSolve f) := by
  have e (n) : P.err n (star f) = star (P.err n f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [P.err_succ, P.err_succ, term, term, ih, P.stent_star (P.regular_err hf n),
        star_neg, star_mul, m.star_feedback, mul_comm]
  rw [exactSolve, exactSolve, tsum_star]
  exact tsum_congr (fun n => by rw [term, term, e, P.stent_star (P.regular_err hf n)])

omit [Scale] in
private lemma telescope {E : Type} [NormedAddCommGroup E] [CompleteSpace E] {e : ℕ → E}
    (h : Summable e) : ∑' n, (e n - e (n + 1)) = e 0 := by
  have h' : Summable (fun n => e (n + 1)) := h.comp_injective (add_left_injective 1)
  rw [h.tsum_sub h', h.tsum_eq_zero_add, add_sub_cancel_right]

lemma lhs (hf : Regular f) : m.lhs (P.exactSolve f) = f := by
  have e (n) : m.lhs (P.term n f) = P.err n f - P.err (n + 1) f := by
    rw [P.err_succ, term, P.lhs_stent (P.regular_err hf n), sub_neg_eq_add]
  have h := (P.summ_err hf).of_norm
  exact (m.lhs.map_tsum (P.summ hf)).trans ((tsum_congr e).trans (telescope h))

end Pair

end HarmonicTransfer.Wall.Heat.Pre

/-! ## Assembly over the angular harmonics -/

namespace HarmonicTransfer.Wall.Heat.Pre.Assembly

open Analysis.AsymptoticField FocusingFixedPoint
open scoped FastPack

variable [Scale]

abbrev Packets := Packet win.slab

abbrev Hor := Packet.Horizontal (b := win.slab) (fun x => chart.τ x.1) chart.ζ

open Packet

def sign (i : Label) : 𝓒 := if Label.m i = 0 then 1 else -1

def factor (i : Label) : 𝓡 :=
  (if Label.m i = 0 then (1 : 𝓡) else (|Label.m i| : ℤ)) / 2

lemma factor_cast (i) : (factor i : 𝓒) =
    (if Label.m i = 0 then 1 else Label.am i) / 2 := by
  unfold factor
  split <;> simp only [map_div₀, map_intCast, Label.am, map_ofNat, map_one]

lemma factor_pos (i) : 0 < factor i := by
  refine div_pos ?_ zero_lt_two
  split
  · exact zero_lt_one
  · exact Int.cast_pos.mpr (abs_pos.mpr ‹_›)

lemma sign_unit (i) : ‖sign i‖ = 1 := by unfold sign; split <;> simp
lemma sign_mul (i) : sign i * sign i = 1 := by unfold sign; split <;> simp

def mode (i : Label) : Mode where
  n := if Label.m i = 0 then 2 else 1
  c := factor i
  order := by split <;> decide
  pos := factor_pos _
  unit := by
    rw [← norm_algebraMap' 𝓒, factor_cast, norm_div, norm_ofNat_col, div_one]
    split
    · exact norm_one
    · exact Label.norm_am_eq ‹_›

lemma mode_neg (i) : mode (-i) = mode i := by simp [mode, factor]

/-- Inverse inertia per mode. -/
def scale (i : Label) : 𝓒 := sign i * (mode i).c

lemma scale_neg (i) : scale (-i) = scale i := by simp [scale, sign, mode_neg]

lemma scale_unit (i) : ‖scale i‖ = 1 := by
  rw [scale, norm_mul, sign_unit, norm_algebraMap', (mode i).unit, one_mul]

lemma scale_star (i) : star (scale i) = scale i := by unfold scale sign; split <;> simp

lemma inertia_scale (F : Packets) (i) :
    scale i • inertia F i = F i := by
  rw [inertia_apply, Pack.smul_apply, Pack.sub_apply, mean_apply, amInv_apply]
  rw [show scale i = sign i * (factor i : 𝓒) from rfl, factor_cast, sign]
  have h (x : Native) : (2 : 𝓡) • x = (2 : 𝓒) • x := by rw [two_smul, two_smul]
  rw [h]
  split
  · rw [Label.am_eq_zero.mpr ‹_›, inv_zero, zero_smul, sub_zero, smul_smul,
      one_mul, div_mul_cancel₀ _ two_ne_zero, one_smul]
  · have hn := Label.am_eq_zero.not.mpr ‹_›
    rw [zero_sub, smul_neg, smul_neg, smul_smul, smul_smul, neg_one_mul]
    rw [neg_mul, div_mul_cancel₀ _ two_ne_zero, neg_mul, mul_inv_cancel₀ hn, neg_one_smul, neg_neg]

/-- Apply inverse inertia and normalize. -/
def force (i : Label) (F : Packets) : Native :=
  scale i • (waveTime * F i)

lemma force_reg {F : Packets} (h : FlatWall F) (i) : Regular (force i F) :=
  let hf : Regular (F i) :=
    ⟨h.horizontal.t i, h.horizontal.z i, fun x hx e => h.zero x hx e i⟩
  (hf.profile_mul waveProfile).smul _

def bend (F : Packets) := dz (dz (red (red F)))

lemma bend_mode {F} (h : Hor F) (i) :
    bend F i = sign i • mom ((mode i).n + (mode i).n) (F i) := by
  rw [bend, (h.red square).red_eq, h.red_eq]
  simp only [dz, pd_apply, Pack.add_apply, mean_apply, pane_apply]
  unfold mode sign
  split
  · simp only [add_zero, one_smul]
    exact (mom_four _).symm
  · simp only [map_zero, zero_add, neg_one_smul]
    erw [mom_two, neg_neg]
    rfl

lemma stiff_mul (F : Packets) (i) : (stiffness * F) i = stiffness 0 * F i := by
  rw [stiffness, FocusingFixedPoint.clock, Pack.single_mul_apply, sub_zero, Pack.single_self]

lemma force_elastic {F} (h : Hor F) (i) :
    force i (elastic F) = (mode i).lhs (F i) := by
  rw [force, ← mul_smul_comm, elastic_apply, Pack.sub_apply, smul_sub, inertia_scale, mul_sub,
    stiff_mul, (mode i).lhs_apply, Mode.beta]
  congr 1
  rw [← bend, bend_mode h, ← smul_mul_assoc, mul_smul_comm,
      ← smul_mul_assoc, smul_smul]
  rw [scale, ← mul_assoc (sign i), sign_mul, one_mul, ← mul_assoc, mul_smul_comm]

lemma force_norm (F : Packets) (i) {t} (ht : t ∈ win.tile.dom) (z) :
    ‖force i F (t, z)‖ = ‖t‖ ^ 2 * ‖F i (t, z)‖ := by
  rw [force, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    waveTime_val ht, norm_smul, scale_unit, one_mul,
    norm_mul, norm_pow, norm_algebraMap']

lemma force_ext {F G : Packets} (e : ∀ i, force i F = force i G) : F = G := by
  ext i ⟨t, z⟩ hx
  have he := DFunLike.congr_fun (e i) (t, z)
  simp only [force, TrigonometricField.smul_apply,
    TrigonometricField.mul_apply, waveTime_val hx.1, smul_eq_mul] at he
  have hs : scale i ≠ 0 := norm_ne_zero_iff.mp (by rw [scale_unit]; exact one_ne_zero)
  exact mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero _).mpr (time_neg hx.1).ne))
    (mul_left_cancel₀ hs he)

def solution (F : Packets) (i) :=
  (Symbols.pair (mode i)).exactSolve (force i F)

lemma solution_bound {F : Packets} (h : FlatWall F) (i) :
    ‖solution F i‖ ≤ ‖waveTime‖ * ‖F i‖ := by
  refine ((Symbols.pair _).norm_le (force_reg h i)).trans ?_
  rw [force, norm_smul, scale_unit, one_mul]
  exact norm_mul_le _ _

open Classical in
def output (F : Packets) : Packets :=
  if h : FlatWall F then
    ⟨solution F, F.tendsto_of_bound (solution_bound h)⟩
  else 0

lemma out_eq {F : Packets} (h : FlatWall F) (i) :
    output F i = solution F i := by
  rw [output, dite_eq_left h]; rfl

lemma rig : RigOn output {F | FlatWall F} := by
  apply Pack.rigOn_iff.mpr
  intro i
  have hp : RigOn (fun F : Packets => F i) {F | FlatWall F} :=
    (Pack.rigOn_iff (f := fun F : Packets => F)).mp RigOn.id i
  have hf : RigOn (force i) {F | FlatWall F} :=
    (RigOn.const (scale i)).smul ((RigOn.const waveTime).mul hp)
  exact ((Symbols.pair (mode i)).rig.comp hf (fun _ h => force_reg h i)).congr
    (fun _ h => (out_eq h i).symm)

lemma flat {F} (h : FlatWall F) : FlatWall (output F) := by
  have hr (i) : Regular (output F i) := by
    rw [out_eq h]
    exact (Symbols.pair _).regular (force_reg h i)
  refine ⟨⟨?_, ?_, fun i => (hr i).time, fun i => (hr i).space⟩,
    fun x hx e i => (hr i).zero x hx e⟩
  · apply Pack.ext
    intro i
    rw [Pack.star_apply, out_eq h, out_eq h, solution, solution,
      ← Pair.solve_star_native _ (force_reg h (-i)), mode_neg, force, force,
      star_smul, scale_star, scale_neg, star_mul, star_waveTime, mul_comm,
      ← Pack.star_apply, h.horizontal.real]
  · intro i hi
    rw [out_eq h]
    exact norm_le_zero_iff.mp ((solution_bound h i).trans
      (by rw [h.horizontal.low i hi, norm_zero, mul_zero]))

lemma solves {F} (h : FlatWall F) : elastic (output F) = F := by
  apply force_ext
  intro i
  rw [force_elastic (flat h).horizontal, out_eq h]
  exact (Symbols.pair _).lhs (force_reg h i)

/-- Estimates on values before paying for jets. -/
lemma estimates {L : ℝ → ℝ} (hm : Antitone L)
    {F} (h : FlatWall F) (hb : ∀ x ∈ win.slab.dom, ∀ i, ‖F i x‖ ≤ L ‖x.1‖ / ‖x.1‖ ^ 2)
    {t} (ht : t ∈ win.tile.dom) (z) (i) :
    let X := output F
    ‖X i (t, z)‖ ≤ L ‖t‖ ∧
    ‖Packet.dt X i (t, z)‖ ≤ L ‖t‖ / ‖t‖ ∧
    ‖Packet.dt (Packet.dt X) i (t, z)‖ ≤ L ‖t‖ / ‖t‖ ^ 2 ∧
    ‖bend X i (t, z)‖ ≤ L ‖t‖ / ‖t‖ ^ 2 / ‖stiff t‖ := by
  have ht' := norm_pos_iff.mpr (time_neg ht).ne
  let X := output F
  have bk : Back (force i F) t (L ‖t‖) := by
    intro u hu hv y
    rw [force_norm _ _ hu]
    exact ((le_div_iff₀' (pow_pos (norm_pos_iff.mpr (time_neg hu).ne) _)).mp
      (hb (u, y) ⟨hu, trivial⟩ i)).trans (hm hv)
  have hp : (mode i).Paid t z (L ‖t‖) (X i) := by
    unfold X
    rw [out_eq h]
    exact (Symbols.pair _).paid (force_reg h i) bk ht z
  refine ⟨hp.val, (le_div_iff₀' ht').mpr hp.speed, ?_, ?_⟩
  · have he : (mode i).lhs (X i) = force i F := by
      unfold X
      rw [out_eq h]
      exact (Symbols.pair _).lhs (force_reg h i)
    have e := DFunLike.congr_fun he (t, z)
    rw [Mode.lhs_apply, TrigonometricField.sub_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply, waveTime_val ht,
      sub_eq_iff_eq_add] at e
    apply (le_div_iff₀' (pow_pos ht' 2)).mpr
    have hd := (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (bk _ ht le_rfl z) (le_trans (norm_mul _ _).le hp.space))
    rw [← e, norm_mul, norm_pow, norm_algebraMap'] at hd
    exact hd
  · rw [bend_mode (flat h).horizontal, TrigonometricField.smul_apply, norm_smul, sign_unit, one_mul,
      le_div_iff₀' (norm_stiff_pos ht), le_div_iff₀' (pow_pos ht' 2)]
    have hs := hp.space
    rw [Mode.beta, TrigonometricField.smul_apply, norm_smul, norm_algebraMap', (mode i).unit, one_mul,
      TrigonometricField.mul_apply, waveTime_val ht, norm_mul, norm_pow, norm_algebraMap',
      stiffness_apply (x := (t, z)) ⟨ht, trivial⟩, norm_algebraMap', mul_assoc] at hs
    exact hs

lemma paid {L : ℝ → ℝ} (hm : Antitone L)
    {F} (h : FlatWall F) (hb : ∀ x ∈ win.slab.dom, ∀ i, ‖F i x‖ ≤ L ‖x.1‖ / ‖x.1‖ ^ 2)
    (x) (hx : x ∈ win.slab.dom) :
    WallPaid L (output F) x := by
  have pay {g : Packets} {A} (hg : Hor g)
      (ha : ∀ t ∈ win.tile.dom, ‖t‖ = ‖x.1‖ → ∀ z i, ‖g i (t, z)‖ ≤ A) :
      Pays (chart.box x) g A := by
    unfold Memory.Chart.box
    rw [← chart.square win.slab]
    apply hg.promote square hx
    rintro ⟨t, z⟩ hy ht _
    have e : ‖t‖ = ‖x.1‖ := by
      rw [← chart_S hy.1, ← chart_S hx.1]
      exact chart.S_stable (lt_of_lt_of_le ht (chart.inv_τ_lt _).le)
    exact Pack.norm_le (ha t hy.1 e z)
  have ht := (flat h).horizontal
  constructor
  · exact pay ht (fun _ hy e z i => (estimates hm h hb hy z i).1.trans_eq (by rw [e]))
  · exact pay (ht.dt square)
      (fun _ hy e z i => (estimates hm h hb hy z i).2.1.trans_eq (by rw [e]))
  · exact pay ((ht.dt square).dt square)
      (fun _ hy e z i => (estimates hm h hb hy z i).2.2.1.trans_eq (by rw [e]))
  · apply pay ((((ht.red square).red square).dz square).dz square)
    intro t hy e z i
    exact (estimates hm h hb hy z i).2.2.2.trans_eq
      (by rw [norm_stiff hy, norm_stiff hx.1, e])

end HarmonicTransfer.Wall.Heat.Pre.Assembly

namespace HarmonicTransfer.Wall.Heat.Pre

open Analysis.AsymptoticField FocusingFixedPoint Assembly

public theorem step :
    WStep () (Green : GreenLaw) := by
  filter_upwards
  intros
  let : Green := ⟨output⟩
  exact ⟨inferInstance, rig, flat, solves, fun hm h => paid hm h⟩

end HarmonicTransfer.Wall.Heat.Pre

end

end OAI.MathematicalPhysics.NavierStokes
