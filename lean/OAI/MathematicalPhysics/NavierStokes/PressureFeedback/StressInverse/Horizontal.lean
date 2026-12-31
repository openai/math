module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Post
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives
import OAI.Analysis.AsymptoticField.MovingDomain.ArcVariation
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.SkewCorrection
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

namespace ProbeBudget.Trim
variable [Scale] [Params] {d : ProbeBudget}
local notation "N" => d.theta 2
local notation "G" => d.tier.G

section

lemma g_lo [HarmonicTransfer.FarApart] (d : ProbeBudget) : 1 ≤ d.tier.G :=
  four.1.le.trans d.tier.G_large.le

variable {t : 𝓡}
local notation "R" => d.stretch t

/-!
### Support and pricing outside the workdays

The fields here are compact; in tiers P and K they start late. Thus in
quoting daily prices we need only treat workdays, i.e. the whole clock
in E, active days otherwise.
-/

/-- Support marker. -/
def band (d : ProbeBudget) := if d.tier = .E then d.K else d.roof

lemma band_late (h : d.tier ≠ .E) : band d = d.roof := ite_eq_right h

lemma band_sub : band d ⊆ d.K := by
  unfold band
  split
  · exact subset_rfl
  · exact inter_subset_left

section

variable [HarmonicTransfer.FarApart] (c : d.Climate)
include c

omit [HarmonicTransfer.FarApart] in
lemma band_open : IsOpen (d.D \ band d) := by
  unfold band
  split
  · exact c.layout.complement
  · exact c.diff_roof

variable {Y : Type} {Y₀ : ℕ → Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Model Y Y₀]
  {f : ST → Y} {b : ℝ} (hi : MovingDomain.Inside d.D (band d) f)
include hi

lemma ship (hf : MovingDomain.HasLineExtensionBound d.L f) : d.Ship f := by
  refine ⟨hf, ?_, hi.weaken band_sub⟩
  by_cases he : d.tier = .E
  · exact c.starry (he ▸ by decide)
  rw [band_late he] at hi
  exact c.starry_late fun _ hp hn => hi.eq_zero hp fun hm => hn (late_active hm.2.1)

lemma by_work (ht : t ∈ d.U) (hb : 0 ≤ b)
    (hf : d.Workday t → MovingDomain.LineExtensionBound (d.L.day t) f b) :
      MovingDomain.LineExtensionBound (d.L.day t) f b := by
  by_cases hw : d.Workday t
  · exact hf hw
  have he : d.tier ≠ .E := fun he => hw ⟨ht, .inl he⟩
  rw [band_late he] at hi
  exact ((LineExtensionBound.zero _).mono hb).congr fun _ hp => hi.eq_zero hp.1 fun hm =>
    hw ⟨ht, .inr ((c.timing.same_active ht hp.2).mp (late_active hm.2.1))⟩

lemma loan (reg : RegularOn f d.D) (hb : 0 ≤ b)
    (hf : ∀ t, d.Workday t → MovingDomain.LineExtensionBound (d.L.day t) f b) :
      MovingDomain.LineExtensionBound d.L f b :=
  LineExtensionBound.of_days c.ok hb reg.ni fun _ ht => by_work c hi ht hb (hf _)

lemma primitive_support [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] (hf : d.Ship f) :
    MovingDomain.Inside d.D (band d) (d.integral d.launch f) := by
  have hk := c.integral_inside hf.inside c.launch
  unfold band at *
  split_ifs at *
  · exact hk
  intro p hp hn
  refine ⟨hk hp hn, by_contra fun he => hn ?_, mem_univ _⟩
  refine norm_le_zero_iff.mp (hf.integral_norm c c.timing.start (c.time hp) le_rfl fun _ hs hq =>
    norm_le_zero_iff.mpr (hi.eq_zero hq fun hm => ?_))
  rcases mem_uIcc.mp hs with h | h
  · exact he (late_upper h.2 hm.2.1)
  · exact (h.2.trans c.timing.pier).not_gt (c.timing.pier_active (late_active hm.2.1))

end

/-!
### The unit pairing and normalizer

We need Loan prices including a time derivative. The delicate factor
is the inverse normal-square. The reciprocal must be paid even on
complex discs. On a workday the normal N has Keel (relative stability
for the squared norm) along every required line.

* Time: we already control its time derivative. Even at great
  depth, the lower bound for N has the same depth dependence as
  this derivative estimate, hence the narrow temporal span gives
  small relative variation.
* Space: as we shift a pair of label points along parallel test
  slits, Slip preserves their physical separation (sharp norm).
  Passing to derivatives this gives the relative frame price,
  hence the norm of N, a coframe column, doesn't grow either. Along this slit,
  N also has Fare (at some price). Hence on its **open valuation disc**
  it has BDisc at the base point price. So on a scaled-down slit we
  obtain Keel. This suffices since the spatial width test is strict.

Thus (before charging time derivative) 1/(N · N) works at the
price suggested by the **real** lower bound for N.
-/

/-- Inverse normal-square. -/
def q (d : ProbeBudget) (p : ST) := (d.theta 2 p ⬝ᵥ d.theta 2 p)⁻¹

section

variable (c : d.Climate) {p : ST}
include c

lemma tangent (hp : p ∈ d.D) (i : Horiz) : d.beta i p ⬝ᵥ N p = 0 := by
  rw [c.pair_beta hp]
  simp [asymptoticUnitVec, i.prop.symm]

lemma unit_pair (hp : p ∈ d.D) : d.beta 2 p ⬝ᵥ N p = 1 := by
  rw [c.pair_beta hp]
  simp [asymptoticUnitVec]

lemma denom_ne (hp : p ∈ d.D) : N p ⬝ᵥ N p ≠ 0 :=
  (asymptoticVector_dot_self_pos fun h => zero_ne_one
    ((dotProduct_zero _).symm.trans (h ▸ unit_pair c hp))).ne'

lemma reg_q : RegularOn (q d) d.D :=
  ((c.theta_reg _).dot (c.theta_reg _)).inv fun _ => denom_ne c

variable [HarmonicTransfer.FarApart]

variable (w : d.Workday t)
include w

lemma normal_lower {p} (hp : p ∈ (d.L.day t).dom) :
    1 ≤ G * R^2 * ‖N p‖ := by
  have lo := norm_dotProduct_le (d.beta 2 p) (N p)
  rw [unit_pair c hp.1, norm_one] at lo
  have b := (c.beta_day w 2).bound hp
  rw [flare_two] at b
  exact lo.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

omit [HarmonicTransfer.FarApart] in
lemma space_compare {s x v} (hp : (s, x) ∈ (d.L.day t).dom)
    (hv : ‖(d.L.day t).cap s v‖ < 1) {a} (ha : a ∈ MovingDomain.slit) :
    ‖N (s, x + a • v)‖ ≤ ‖N (s, x)‖ := by
  have ok := c.ok.day w.time
  have hp' : (s, x + a • v) ∈ (d.L.day t).dom := by
    simpa [Ledger.sheet] using (ok.space_ray hp hv).stays a ha
  let F := MovingDomain.frame d.Y
  have b : ‖F (s, x) * (F (s, x + a • v))⁻¹‖ ≤ 1 := by
    let f := MovingDomain.freeze d.Y s
    change ‖jacobianWithin univ f x * (jacobianWithin univ f (x + a • v))⁻¹‖ ≤ 1
    rw [← jacobianWithin_comp_add_right]
    apply secant_jacobian (g := fun y => f (y + a • v)) ((c.germ c.move.reg hp.1).freeze.diff)
      ((c.germ c.move.reg hp'.1).freeze.diff.comp (f := fun y => y + a • v) (g := f) x (by fun_prop))
    · rw [jacobianWithin_comp_add_right]
      exact (c.move.det _ hp'.1).isUnit
    · have nh := (ok.slice (ok.time hp)).open_dom.mem_nhds (x := x) hp
      filter_upwards [nh] with y hy
      have e := ((c.ribbon.geometry _ w.time).slip (x := y) hy hp (0, v)
        (.inr ⟨rfl, hv⟩)).norm_eq ha
      simpa using e.ge
  have e : (F (s, x) * (F (s, x + a • v))⁻¹)ᵀ *ᵥ N (s, x) = N (s, x + a • v) := by
    rw [c.theta_two hp.1, c.theta_two hp'.1, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, ← mul_assoc, Matrix.nonsing_inv_mul _ (c.move.det _ hp.1).isUnit,
      one_mul]
  rw [← e]
  apply (norm_mulVec_le ..).trans
  rw [Matrix.norm_transpose]
  exact mul_le_of_le_one_left (norm_nonneg _) b

lemma space_test {s x v} (hp : (s, x) ∈ (d.L.day t).dom)
    (hv : ‖(d.L.day t).cap s v‖ < 1) : MovingDomain.Keel (fun a => N (s, x + a • v)) := by
  have ok := c.ok.day w.time
  obtain ⟨z, hz, hv'⟩ := MovingDomain.cap_dilates (ok.linear (ok.time hp)) v hv
  have hd : BDisc (fun a : 𝓡 => N (s, x + a • z • v)) ‖N (s, x + (0 : 𝓡) • z • v)‖ := by
    rw [zero_smul, add_zero]
    exact ⟨((c.theta_day w 2).space_fare ok hp hv').bdisc.1,
      fun ha => space_compare c w hp hv' (MovingDomain.slit_of_norm_lt ha)⟩
  have hne := norm_pos_iff.mp (zero_lt_one.trans hz)
  have eq (a : 𝓡) : (z⁻¹ * a) • z • v = a • v := by rw [mul_comm, mul_smul, inv_smul_smul₀ hne]
  simpa [eq] using Keel.of_bdisc hd (show ‖z⁻¹‖ < 1 by trop [hz])

omit c w [Params] [HarmonicTransfer.FarApart] in
lemma time_gap {L : MovingDomain.Ledger AsymptoticVector3} {f : ST → AsymptoticVector3} {A : ℝ}
    (ok : L.OK) (hf : MovingDomain.HasLineExtensionBound L f)
      (hd : MovingDomain.LineExtensionBound L (MovingDomain.dot f) A)
    {s x v} (hp : (s, x) ∈ L.dom) (hv : v ∈ L.clock.width s) :
    Fare (fun a => f (s + a * v, x) - f (s, x)) (‖v‖ * A) :=
  have hn : NearlyInternalOn (fun r => f (r, x)) {r | (r, x) ∈ L.dom} :=
    hf.ni.comp (NearlyInternalOn.id.prod (.const _)) (fun _ h => h)
  LineExtensionBound.fare_prim_gap
    (f := fun s => MovingDomain.dot f (s, x)) (hd.time_fare ok hp hv) hn
    (fun _ h => hf.hasDerivAt ok h)
    (fun _ ha => ok.time_mem hp (ok.clock.same_slit (ok.time hp) hv ha))

lemma time_test {s x v} (hp : (s, x) ∈ (d.L.day t).dom)
    (hv : v ∈ (d.L.day t).clock.width s) : MovingDomain.Keel (fun a => N (s + a * v, x)) := by
  have ok := c.ok.day w.time
  have hs := ok.time hp
  have n := c.theta_post w 2
  rw [flare_two] at n
  refine (Keel.const (N (s, x))).perturb_rel
    ((time_gap ok n.loan.filed n.one_dot hp hv).mono ?_)
    (show G⁻¹ < 1 by ratify d.tier [])
  have hv' := (ok.clock.norm_le hs hv).trans (c.span (c.time hp.1))
  ratify d.tier [hv', normal_lower c w hp, c.stretch_pos w.time]

lemma q_lineExtensionBound : MovingDomain.LineExtensionBound (d.L.day t) (q d) (G^2 * R^4) := by
  have b {p} (hp : p ∈ (d.L.day t).dom) :
      (‖N p‖ ^ 2)⁻¹ ≤ G^2 * R^4 := by trop [normal_lower c w hp, c.stretch_pos w.time]
  refine LineExtensionBound.of_both (c.ok.day w.time)
    (by positivity) ((reg_q c).ni.mono inter_subset_left)
    (fun p hp _ hv => (time_test c w hp hv).dot_inv.mono ?_)
    (fun p hp _ hv => (space_test c w hp hv).dot_inv.mono ?_) <;>
    simpa using b hp

lemma q_post : Post (d.L.day t) (1, 0) 1 (q d) (G^8 * R^4) := by
  have n := c.theta_post w 2
  rw [flare_two] at n
  have v := n.dotProduct n
  have b := q_lineExtensionBound c w
  have hg := g_lo d
  have hr := c.stretch_pos w.time
  refine Post.via (b.mono (by trop [hg, hr]))
    (((v.one_dot.mul (b.pow 2)).neg).mono (by trop [hr])) ?_
  intro p hp
  simp only [q, inv_pow, ← div_eq_mul_inv]
  exact (v.cdAt hp).inv (denom_ne c hp.1)

end

/-!
### The primitive

Forward/dual frame pairing: each integrand benefits from
`stretch^(-1)` and `stretch^(-2)`. These improve as we go back,
so also hold for the primitive. Together with the normalizer
estimate this will ensure a cheap K even through deep strain.
-/

/-- Stress price accounting for refinement in P, unit in E/K. -/
def tariff (d : ProbeBudget) := if d.tier = .P then refinement else 1

lemma tariff_pos (d : ProbeBudget) : 0 < tariff d := by
  unfold tariff
  split
  · exact Real.exp_pos _
  · exact one_pos

lemma tariff_le [HarmonicTransfer.FarApart] (d : ProbeBudget) : tariff d ≤ 1 := by
  unfold tariff
  split
  · trop []
  · exact le_rfl

/-- Integrand contracting stress between a forward and a dual. -/
def drive (d : ProbeBudget) (M : Stress) (i : Horiz) (p : ST) :=
  -(d.beta i p ⬝ᵥ M p *ᵥ d.theta 2 p)

lemma drive_bill [HarmonicTransfer.FarApart] (c : d.Climate) (w : d.Workday t)
    {Z : MovingDomain.Sheet ST} (z : Z.Sub (d.L.day t))
      {M : Stress} {b} (h : MovingDomain.LineExtensionBound Z M b)
    (i : Horiz) : MovingDomain.LineExtensionBound Z (drive d M i) (G^2 * b / R^3) := by
  have v := (c.beta_day w i).restrict z
  have n := (c.theta_day w 2).restrict z
  refine (v.dot (h.mulVec n)).neg.mono ?_
  rw [flare_h i.prop, flare_two]
  trop [h.nonneg, c.stretch_pos w.time]

variable [HarmonicTransfer.Return.Baseline]

/-- Data for the reduction. -/
structure Load (d : ProbeBudget) where
  world : d.World
  S : Stress
  X : 𝓡
  rough : d.Rough S X 1

namespace Load

variable (l : Load d)

include l in
lemma c : d.Climate := l.world.toClimate

/-- Integral, anchored at launch. -/
def a (i : Horiz) := d.integral d.launch (drive d l.S i)

lemma low : MovingDomain.LineExtensionBound d.L l.S (tariff d) := by
  unfold tariff
  split
  · exact mul_one refinement ▸ l.rough.small ‹_›
  · exact l.rough.loan

lemma localized : MovingDomain.Inside d.D (band d) l.S := by
  unfold band
  split
  · exact l.rough.inside
  · exact l.rough.late ‹_›

lemma drive_loc (i) : MovingDomain.Inside d.D (band d) (drive d l.S i) := by
  refine l.localized.of_imp fun _ _ h => ?_
  simp only [drive, h, Matrix.zero_mulVec, dotProduct_zero, neg_zero]

section

variable [HarmonicTransfer.FarApart]

lemma drive_day (ht : t ∈ d.U) (i) :
    MovingDomain.LineExtensionBound (d.L.day t) (drive d l.S i) (G^2 * tariff d / R^3) :=
  by_work l.c (l.drive_loc _) ht (by trop [tariff_pos d, l.c.stretch_pos ht]) fun w =>
    drive_bill l.c w ⟨subset_rfl, fun _ => subset_rfl⟩ (l.low.day _) i

lemma drive_ship (i) : d.Ship (drive d l.S i) := by
  have reg := ((l.c.beta_reg i).dot ((l.low.reg l.c.sheet).mulVec (l.c.theta_reg 2))).neg
  refine ship l.c (l.drive_loc i) ⟨G^2 * tariff d, ?_⟩
  exact LineExtensionBound.of_days l.c.ok (by trop [tariff_pos d]) reg.ni fun _ ht =>
    (l.drive_day ht i).mono (by trop [tariff_pos d, l.c.stretch_lo ht])

lemma a_loc (i) : MovingDomain.Inside d.D (band d) (l.a i) :=
  primitive_support l.c (l.drive_loc i) (l.drive_ship i)

lemma a_dot (i) : EqOn (MovingDomain.dot (l.a i)) (drive d l.S i) d.D :=
  (l.drive_ship i).dot_integral l.c l.c.launch

variable [EpochAPI]

lemma a_reg (i) : RegularOn (l.a i) d.D :=
  ((l.drive_ship i).integral l.c l.c.launch).reg l.c

lemma a_day (ht : t ∈ d.U) (i) : MovingDomain.LineExtensionBound
    (d.L.day t) (l.a i) (G^2 * tariff d / R^3) := by
  refine (l.drive_ship i).integral_day l.c l.c.launch ht (l.drive_day ht i) ?_
  intro p hp s hs hq
  refine ((l.drive_day (l.c.time hq) i).bound (l.c.ok.day_mem hq)).trans ?_
  change G^2 * tariff d / d.stretch s ^ 3 ≤ _
  have h : R ≤ d.stretch s :=
    (l.c.stretch_same ht hp.2).trans_le (l.c.stretch_reach (l.c.time hp.1) hs)
  trop [h, tariff_pos d, l.c.stretch_pos ht]

end

/-!
### The skew stress

Take K to be the skew formed with the normal and a dual-frame
combination r, so the prescribed aᵢ are indeed attained.
-/

def r (p : ST) := ∑ i : Horiz, l.a i p • d.theta i p

/-- The skew with prescribed pairings. -/
def K (p : ST) :=
  q d p • (Matrix.vecMulVec (l.r p) (N p) - Matrix.vecMulVec (N p) (l.r p))

/-- Patched total, also with alternative input M for valuation. -/
def U (M : Stress) := M + MovingDomain.recoilStress d.Y l.K

/-- Pressure removing the remaining normal coefficient. -/
def pressure (M : Stress) (p : ST) := d.beta 2 p ⬝ᵥ l.U M p *ᵥ N p

/-- Negative cleared stress. -/
def Q (M : Stress) : Stress := (fun p => l.pressure M p • (1 : AsymptoticMatrix3)) - l.U M

/-- Corresponding reservoir component. -/
def tank (M : Stress) (i : Horiz) (p : ST) := l.Q M p *ᵥ d.theta i p

/-- Inputs for the algebraic estimate. We can change S, preserving
its drive. We can price on any subsheet of a workday. -/
structure Quote (t : 𝓡) (Z : MovingDomain.Sheet ST) (M : Stress) (b : ℝ) : Prop where
  day : d.Workday t
  sub : Z.Sub (d.L.day t)
  same : ∀ i, EqOn (drive d M i) (drive d l.S i) d.D
  cost : MovingDomain.LineExtensionBound Z M b
  primitive : ∀ i, MovingDomain.LineExtensionBound Z (l.a i) (G^2 * b / d.stretch t ^ 3)

variable [HarmonicTransfer.FarApart] [EpochAPI]

lemma day (w : d.Workday t) : l.Quote t (d.L.day t) l.S (tariff d) :=
  ⟨w, ⟨subset_rfl, fun _ => subset_rfl⟩, fun _ => eqOn_refl _ _,
    l.low.day _, l.a_day w.time⟩

namespace Quote

variable {l} {Z : MovingDomain.Sheet ST} {M : Stress} {b} (h : l.Quote t Z M b)
include h

omit [HarmonicTransfer.FarApart] [EpochAPI] in
lemma rates : 1 ≤ R ∧ 0 ≤ b := ⟨l.c.stretch_lo h.day.time, h.cost.nonneg⟩

lemma a_post (i) : Post Z (1, 0) 1 (l.a i) (G^2 * b / R^3) := by
  refine ⟨h.primitive i, ?_, fun hp => l.c.germ (l.a_reg _) (h.sub.dom hp).1⟩
  rw [max_eq_left zero_le_one, one_mul]
  exact (drive_bill l.c h.day h.sub h.cost i).congr
    (((l.a_dot i).trans (h.same i).symm).mono fun _ hp => (h.sub.dom hp).1)

lemma K_post : Post Z (1, 0) 1 l.K (G^14 * b) := by
  have v : Post Z (1, 0) 1 l.r (G^4 * b / R^2) := by
    apply Post.sum (by trop [h.rates])
    intro i _
    refine ((h.a_post i).smul ((l.c.theta_post h.day i).restrict h.sub)).mono ?_
    rw [flare_h i.prop]
    trop [h.rates]
  have n := (l.c.theta_post h.day 2).restrict h.sub
  have w := (v.vecMulVec n).sub (n.vecMulVec v)
  refine (((q_post l.c h.day).restrict h.sub).smul w).mono ?_
  rw [flare_two]
  trop [h.rates]

lemma patched : MovingDomain.LineExtensionBound Z (l.U M) (G^15 * b) := by
  have k := h.K_post
  have v := (l.world.ribbon.geometry _ h.day.time).grad.restrict h.sub
  have e := (k.one_dot.add (v.matMul k.loan)).sub (k.loan.matMul v.transpose)
  exact (h.cost.add e).mono (by trop [g_lo d, h.rates])

lemma cleared : MovingDomain.LineExtensionBound Z (l.Q M) (G^17 * b) := by
  have v := (l.c.beta_day h.day 2).restrict h.sub
  have n := (l.c.theta_day h.day 2).restrict h.sub
  have press := v.dot (h.patched.mulVec n)
  refine ((press.smul (LineExtensionBound.const ..)).sub h.patched).mono ?_
  rw [norm_one, flare_two]
  trop [g_lo d, h.rates]

lemma horizontal (i : Horiz) : MovingDomain.LineExtensionBound Z (l.tank M i) (G^18 * b * R) := by
  refine (h.cleared.mulVec ((l.c.theta_day h.day i).restrict h.sub)).mono ?_
  rw [flare_h i.prop]
  trop [h.rates]

end Quote

/-!
### Full skew budget and localization
-/

lemma K_reg : RegularOn l.K d.D := by
  have v : RegularOn l.r d.D :=
    RegularOn.sum fun i _ => (l.a_reg i).smul (l.c.theta_reg _)
  have n := l.c.theta_reg 2
  exact (reg_q l.c).smul ((v.vecMulVec n).sub (n.vecMulVec v))

omit [HarmonicTransfer.FarApart] [EpochAPI] in
lemma skew (p : ST) : (l.K p)ᵀ = -l.K p := by
  simp [K, smul_sub]

omit [HarmonicTransfer.FarApart] [EpochAPI] in
lemma K_zero (p : ST) (h : ∀ i, l.a i p = 0) : l.K p = 0 := by
  simp [K, r, h]

omit [EpochAPI] in
lemma K_loc : MovingDomain.Inside d.D (band d) l.K :=
  MovingDomain.inside_iff.mpr fun _ hp hn => l.K_zero _ fun i => (l.a_loc i).eq_zero hp hn

lemma K_budget :
    MovingDomain.LineExtensionBound d.L l.K ((d.tier.speed / d.tier.resolution ^ 2) * 1) :=
  loan l.c l.K_loc l.K_reg (by trop []) fun _ w =>
    (l.day w).K_post.loan.mono (by ratify d.tier [tariff_le d])

omit [EpochAPI] in
lemma Q_loc : MovingDomain.Inside d.D (band d) (l.Q l.S) := by
  refine MovingDomain.inside_iff.mpr fun p hp hn => ?_
  have zero : MovingDomain.dot l.K p = 0 :=
    (l.K_loc.cd (band_open l.c) _).eq_zero hp hn
  have u : l.U l.S p = 0 := by
    simp only [U, Pi.add_apply, MovingDomain.recoilStress, l.localized.eq_zero hp hn, zero,
      l.K_loc.eq_zero hp hn, mul_zero, zero_mul, zero_add, sub_zero]
  simp [Q, pressure, u]

end Load

end

namespace Load

variable [HarmonicTransfer.Return.Baseline] (l : Load d) {p : ST}

/-!
### Why the skew works

Differentiate its prescribed pairings. We get a term Aᵀ K where
recoil would use A K. The difference vanishes in this pairing by
the tangency property of the skew part of A.
-/

lemma pairing (i : Horiz) :
    EqOn (fun p => d.beta i p ⬝ᵥ l.K p *ᵥ N p) (l.a i) d.D := by
  intro p hp
  have hr : d.beta i p ⬝ᵥ l.r p = l.a i p := by
    simp only [r, dotProduct_sum, dotProduct_smul, l.c.pair_beta hp]
    simp [asymptoticUnitVec, Pi.single_apply, Subtype.val_inj]
  simp only [K, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, dotProduct_sub, hr, tangent l.c hp i, smul_zero, sub_zero]
  exact inv_smul_smul₀ (denom_ne l.c hp) _

lemma transfer (hp : p ∈ d.D) (hw : d.Workday p.1) (i : Horiz) :
    (d.A p *ᵥ d.beta i p) ⬝ᵥ l.K p *ᵥ N p = d.beta i p ⬝ᵥ d.A p *ᵥ l.K p *ᵥ N p := by
  apply sub_eq_zero.mp
  rw [← Matrix.vecMul_transpose (d.A p) _, ← Matrix.dotProduct_mulVec,
    ← dotProduct_sub, ← Matrix.sub_mulVec]
  apply l.c.tangent_pair hp hw.turn (tangent l.c hp i)
  apply neg_eq_self.mp
  calc
    _ = N p ⬝ᵥ -l.K p *ᵥ N p := by rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm]
    _ = _ := by rw [← l.skew, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

section

variable [HarmonicTransfer.FarApart] [EpochAPI]

lemma cancel (hp : p ∈ d.D) (hw : d.Workday p.1) (i : Horiz) :
    d.beta i p ⬝ᵥ l.U l.S p *ᵥ N p = 0 := by
  have db := ((l.c.germ (l.c.beta_reg i) hp).cdat (1, 0)).of_eq (l.c.dot_beta hp i)
  have dk := (l.c.germ l.K_reg hp).cdat (1, 0)
  have dn := ((l.c.germ (l.c.theta_reg 2) hp).cdat (1, 0)).of_eq (l.c.dot_theta hp 2)
  have eq : d.beta i p ⬝ᵥ MovingDomain.recoilStress d.Y l.K p *ᵥ N p = drive d l.S i p := by
    rw [← l.a_dot i hp, MovingDomain.dot,
      ← MovingDomain.dirDerivWithin_congr ((l.pairing i).eventuallyEq_of_mem (l.c.move.nhds hp)),
      (db.dot (dk.mulVec dn)).eqn, l.transfer hp hw i, ← dotProduct_add]
    rw [MovingDomain.recoilStress, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
    rw [← add_assoc, add_comm (d.A p *ᵥ l.K p *ᵥ N p)]
  rw [U, Pi.add_apply, Matrix.add_mulVec, dotProduct_add, eq]
  exact add_neg_cancel _

lemma column (hp : p ∈ d.D) : l.Q l.S p *ᵥ N p = 0 := by
  by_cases h : p ∈ band d
  · have w : d.Workday p.1 := by
      refine ⟨l.c.time hp, or_iff_not_imp_left.mpr fun he => ?_⟩
      rw [band_late he] at h
      exact late_active h.2.1
    apply l.c.beta_ext hp
    intro i
    rw [Q, Pi.sub_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_zero]
    by_cases hi : i = 2
    · rw [hi, unit_pair l.c hp, smul_eq_mul, mul_one, pressure, sub_self]
    · rw [l.cancel hp w ⟨i, hi⟩, tangent l.c hp ⟨i, hi⟩, smul_zero, sub_zero]
  · rw [l.Q_loc.eq_zero hp h, Matrix.zero_mulVec]

/-!
### The transaction
-/

/-- Final force; we transfer the Rough receipt into a stream plus a
velocity pose. -/
def force := MovingDomain.sdivY d.Y (l.Q l.S)

lemma reg_U : RegularOn (l.U l.S) d.D :=
  (l.low.reg l.c.sheet).add (l.c.move.reg_recoilStress l.K_reg)

lemma reg_p : RegularOn (l.pressure l.S) d.D :=
  (l.c.beta_reg _).dot (l.reg_U.mulVec (l.c.theta_reg _))

lemma Q_ship : d.Ship (l.Q l.S) :=
  ship l.c l.Q_loc
    ⟨_, loan l.c l.Q_loc ((l.reg_p.smul (.const _)).sub l.reg_U)
      (by trop [tariff_pos d]) (fun _ w => (l.day w).cleared)⟩

lemma force_ship : d.Ship l.force :=
  l.Q_ship.sdivY l.c

lemma pay (g : d.Office) (b : d.Bonus) :
    ∃ y, d.Money y 1 ∧ d.stress l.S = d.raw l.force + d.ρ y := by
  have k := ship l.c l.K_loc l.K_budget.filed
  obtain ⟨m, r, e⟩ := b.skew_pose zero_le_one l.K_budget k.lit k.inside
    (fun p _ => l.skew p) (fun _ _ => l.K_zero _ fun _ => integral_start _)
  have h : d.stress (l.Q l.S) = -d.raw l.force := g.raw_neg (l.force_ship.reg l.c)
  rw [Q, g.stress_sub (l.reg_p.smul (.const _)) l.reg_U,
    Bureau.pressure l.c l.reg_p, zero_sub, neg_inj, U,
    g.stress_add (l.low.reg l.c.sheet) r] at h
  exact ⟨_, m, by rw [e, ← h, add_neg_cancel_right]⟩

/-!
### Horizontal pricing of the force

No vertical derivative is charged: use conservative horizontal
spills by `overflow`. This suffices to absorb even one horizontal
derivative in tier P because of the refinement small factor.
-/

local notation "Fee" => d.tier.rate 25

lemma spill_eq :
    EqOn l.force (∑ i, d.spill i (l.tank l.S i)) d.D := by
  intro p hp
  rw [Finset.sum_apply]
  exact l.c.overflow hp (l.c.germ (l.Q_ship.reg l.c) hp) (fun _ => l.column)

omit [EpochAPI] in
lemma tank_loc (i) : MovingDomain.Inside d.D (band d) (l.tank l.S i) :=
  l.Q_loc.of_imp fun _ _ e => by rw [tank, e, Matrix.zero_mulVec]

lemma tank_reg (i) : RegularOn (l.tank l.S i) d.D :=
  (l.Q_ship.reg l.c).mulVec (l.c.theta_reg _)

lemma tank_day {t} (ht : t ∈ d.U) (i) :
    MovingDomain.LineExtensionBound (d.L.day t) (l.tank l.S i) (G^18 * tariff d * d.stretch t) :=
  by_work l.c (l.tank_loc i) ht (by trop [tariff_pos d, l.c.stretch_pos ht]) fun w =>
    (l.day w).horizontal i

lemma well (hne : d.tier ≠ .P) (i) : d.Well (l.tank l.S i) Fee := by
  refine ⟨ship l.c (l.tank_loc i) ?_, ?_, fun he => band_late he ▸ l.tank_loc i,
    fun hp => (hne hp).elim⟩
  · refine ⟨G^18 * tariff d * d.tier.resolution,
      LineExtensionBound.of_days l.c.ok (by trop [tariff_pos d])
      (l.tank_reg i).ni ?_⟩
    exact fun _ ht =>
      (l.tank_day ht i).mono (by trop [tariff_pos d, l.c.stretch_lo ht, l.c.stretch_hi ht])
  · exact fun _ ht =>
      (l.tank_day ht i).mono (by ratify d.tier [l.c.stretch_pos ht, tariff_le d])

lemma absorbs (hp : d.tier = .P) : d.Raw l.force Fee := by
  have he : d.tier ≠ .E := hp ▸ by decide
  refine l.c.raw_late ?_ (band_late he ▸ l.Q_loc.sdivY (band_open l.c))
  apply LineExtensionBound.of_days l.c.ok (Real.exp_pos _).le (l.force_ship.filed.ni)
  intro t ht
  refine LineExtensionBound.congr ?_ fun _ hq =>
    (l.spill_eq hq.1).trans (Finset.sum_apply ..)
  refine LineExtensionBound.sum (Real.exp_pos _).le fun i _ => ?_
  refine (l.c.spill_day ht (l.tank_day ht i) i).mono ?_
  rw [tariff, ite_eq_left hp, stretch_other he]
  ratify hp []

lemma spill :
    ∃ r : Horiz → Vec, (∀ i, d.Well (r i) Fee) ∧
      d.Raw (l.force - ∑ i, d.spill i (r i)) Fee := by
  by_cases hp : d.tier = .P
  · exact (l.c.stream_raw (l.absorbs hp)).spill
  have e : EqOn (l.force - ∑ i, d.spill i (l.tank l.S i)) 0 d.D :=
    fun _ hp => sub_eq_zero.mpr (l.spill_eq hp)
  exact ⟨_, l.well hp, l.c.raw_late
    (((LineExtensionBound.zero _).mono (Real.exp_pos _).le).congr e)
    (Inside.zero.congr e)⟩

end
end Load

/-!
### The stronger price

By linearity and circle normal-column cancellation, the strong
estimate reduces to the same pricing on the *combined* stress,
modulo scalars. Re-run the algebra at a point (a singleton sheet)
since we only have the weighted input price on values. At the last
step we need the horizontal derivatives of the reservoirs as well:
here we promote from value bounds to full spatial-slice Loan by
interpolation (having filing in hand).
-/

section
omit [Params]

def spot (p : ST) : MovingDomain.Sheet ST := ⟨{p}, fun _ => ∅⟩

lemma spot_sub {S : MovingDomain.Sheet ST} {p} (hp : p ∈ S.dom) : (spot p).Sub S :=
  ⟨singleton_subset_iff.mpr hp, fun _ => empty_subset _⟩

lemma spot_lineExtensionBound {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : ST → Y} {p b} : MovingDomain.LineExtensionBound (spot p) f b ↔ ‖f p‖ ≤ b :=
  ⟨fun h => h.bound rfl, fun h =>
    ((LineExtensionBound.const _ _).mono h).congr fun _ hp => congrArg f hp⟩

end

namespace Load

variable [HarmonicTransfer.Return.Baseline] (l : Load d) {p : ST}

/-- Credit to be subtracted after clearing. -/
def credit := l.X • d.circleS

def joint := l.Q l.S - l.credit

/-- Strong input, the combined stress modulo scalars. -/
def adjusted := deviator ∘ (l.S + l.credit)

lemma circle_col (he : d.tier = .E) (hp : p ∈ d.D) :
    l.credit p *ᵥ N p = 0 := by
  obtain ⟨_, _, _, _, g⟩ := l.world.circle he
  rw [l.c.theta_two hp, credit, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    g.column p hp, smul_zero]

lemma same (he : d.tier = .E) (i) :
    EqOn (drive d l.adjusted i) (drive d l.S i) d.D := by
  intro p hp
  rw [drive, adjusted, Function.comp_apply, deviator, Pi.add_apply,
    Matrix.sub_mulVec, Matrix.add_mulVec, l.circle_col he hp, Matrix.smul_mulVec,
    Matrix.one_mulVec, add_zero, dotProduct_sub, dotProduct_smul, tangent l.c hp i,
    smul_zero, sub_zero]
  rfl

lemma joint_eq (he : d.tier = .E) (hp : p ∈ d.D) :
    l.joint p = l.Q l.adjusted p := by
  let a := (l.S p + l.credit p).trace / 3
  have e : l.U l.adjusted p = l.U l.S p + l.credit p - a • 1 :=
    (sub_add_eq_add_sub ..).trans (congrArg (· - a • 1) (add_right_comm ..))
  simp only [joint, Q, pressure, Pi.sub_apply, e, Matrix.sub_mulVec, Matrix.add_mulVec,
    l.circle_col he hp, Matrix.smul_mulVec, Matrix.one_mulVec, add_zero, dotProduct_sub,
    dotProduct_smul, unit_pair l.c hp, smul_eq_mul, mul_one, sub_smul]
  rw [sub_sub_sub_cancel_right, sub_add_eq_sub_sub]

variable (he : d.tier = .E)
include he

lemma spot_input (hp : p ∈ d.D) (ht : p.1 ≤ d.pier) :
    MovingDomain.LineExtensionBound (spot p) l.adjusted (weight / d.stretch p.1 ^ 4) := by
  rw [spot_lineExtensionBound, stretch_E he]
  exact (l.rough.weighted he p hp ht).trans_eq (mul_one _)

variable [HarmonicTransfer.FarApart]

lemma spot_drive (hp : p ∈ d.D) (ht : p.1 ≤ d.pier) (i) :
    ‖drive d l.S i p‖ ≤ G^2 * (weight / d.stretch p.1 ^ 4) / d.stretch p.1 ^ 3 := by
  rw [← l.same he i hp]
  exact spot_lineExtensionBound.mp (drive_bill l.c ⟨l.c.time hp, .inl he⟩
    (spot_sub (l.c.ok.day_mem hp)) (l.spot_input he hp ht) i)

lemma quote_spot (hp : p ∈ d.D) (ht : p.1 ≤ d.pier) :
    l.Quote p.1 (spot p) l.adjusted (weight / d.stretch p.1 ^ 4) := by
  have pt := l.c.time hp
  refine ⟨⟨pt, .inl he⟩, spot_sub (l.c.ok.day_mem hp), l.same he, l.spot_input he hp ht, fun i => ?_⟩
  have hr := l.c.stretch_pos pt
  refine spot_lineExtensionBound.mpr
    ((l.drive_ship i).integral_norm l.c l.world.timing.start pt (by trop [hr]) ?_)
  intro s hs hq
  have sp : s ≤ d.pier := hs.2.trans (max_le l.world.timing.pier ht)
  refine (l.spot_drive he hq sp i).trans ?_
  dsimp
  trop [l.c.stretch_reach pt hs, hr]

variable [EpochAPI]

omit he in
lemma joint_hasLineExtensionBound : MovingDomain.HasLineExtensionBound d.L l.joint :=
  (l.Q_ship.filed.loan.sub ((LineExtensionBound.const _ l.X).smul
    (Bureau.prestress l.world).loan)).filed

lemma joint_bound (hp : p ∈ d.D) (ht : p.1 ≤ d.pier) :
    ‖MovingDomain.sdivY d.Y l.joint p‖ ≤
      d.tier.H * (G^18 * (weight / d.stretch p.1 ^ 4) * d.stretch p.1) := by
  have f := l.joint_hasLineExtensionBound
  have pt := l.c.time hp
  have hr := l.c.stretch_pos pt
  have hz (x) (hx : (p.1, x) ∈ d.D) : l.joint (p.1, x) *ᵥ N (p.1, x) = 0 := by
    rw [joint, Pi.sub_apply, Matrix.sub_mulVec, l.column hx, l.circle_col he hx, sub_self]
  rw [l.c.overflow hp (l.c.germ (f.reg l.c.sheet) hp) hz]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hr])
  intro i _
  have v : MovingDomain.HasLineExtensionBound d.L (d.theta i) := by
    unfold theta
    rw [l.c.frameLate_simple (he ▸ by decide)]
    exact (l.c.belt.inv.transpose.mulVec (LineExtensionBound.const _ _)).filed
  have w := (f.loan.mulVec v.loan).filed
  refine l.c.spill_slice hp (l.c.germ (w.reg l.c.sheet) hp)
    ((w.slice l.c.ok pt).improve_slice l.c.ok pt (by trop [hr]) ?_) _
  intro x hx
  rw [l.joint_eq he hx]
  exact spot_lineExtensionBound.mp ((l.quote_spot he hx ht).horizontal i)

omit he in
lemma stream : d.Stream l.X l.force (d.tier.rate 25) := by
  refine ⟨l.force_ship, l.spill, ?_⟩
  intro he p hp ht
  have q := l.c.germ (l.Q_ship.reg l.c) hp
  have s := l.c.germ ((Bureau.prestress l.world).reg l.c.sheet) hp
  rw [force, ← MovingDomain.sdivY_const_smul, ← MovingDomain.sdivY_sub q
    ((RegularAt.const l.X).smul s),
    ← stretch_E he]
  exact (l.joint_bound he hp ht).trans (by ratify he [l.c.stretch_pos (l.c.time hp)])

end Load

end ProbeBudget.Trim

variable [Scale] [Params] [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart] [EpochAPI]

/-- Reduce a rough (not body) stress to a stream, retaining the weight
test with the same circle coefficient. The accompanying pose corrects
for a skew; use its signed receipt, no properties of its presentation
are needed later. -/
public theorem ProbeBudget.World.feed {d : ProbeBudget} (w : d.World) (o : d.Office) (b : d.Bonus)
    {S : Stress} {X : 𝓡} (hs : d.Rough S X 1) :
    ∃ f y, d.Stream X f (d.tier.rate 25) ∧ d.Money y 1 ∧ d.stress S = d.raw f + d.ρ y :=
  let l : Trim.Load d := ⟨w, S, X, hs⟩
  let ⟨y, h, e⟩ := l.pay o b
  ⟨l.force, y, l.stream, h, e⟩

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
