module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Staff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz

/-!
# Two-term Weyl calculus on a patch

Internal to `Cal`. Implements the local (single torus) part via Micro.PDO.

* `Expansion`: a full Weyl symbol and its principal/subprincipal truncation,
  with order estimates sharp for one derivative of the principal. Closed
  under composition; remainder improves by `1 + gain`.
* `local_bound`: lower bound for an operator energy (`score`) with skew
  principal and nonnegative subprincipal modulo lower order.
* `Matches`: local/global sheet agreement of an energy after localization.
  `matched_bound` and `matched_positive` estimate respectively the negative
  part and the `pay`-adjusted negative part, with losses in a lower norm.
* `sandwich` + `average`: the symbol of the localized two-sided pairing of
  operators. The shutter (partition summand) is applied at the input of
  either operator, symmetrically; the volume window between the operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal

set_option autoImplicit false

@[expose] public section
noncomputable section

open PDO Torus
open scoped Matrix.Norms.Elementwise

abbrev Rate := DSS.Regime
abbrev plan (r : Rate) : Plan 4 := r.plan
abbrev gain (r : Rate) := r.ρ - r.δ
abbrev Weyl := (1/2 : ℝ)
abbrev Paint := Symb 4 Staff

variable {r : Rate} {m n : ℝ} {c d : ℋ ℝ}

/-- Local expansion in Weyl quantization with ordinary derivatives on the sheet. -/
structure Ink where
  full : Paint
  sh : Loc → Sheet

namespace Ink

abbrev p (w : Ink) : Paint := fun z => (w.sh z).a
abbrev dx (w : Ink) (i : Fin 4) : Paint := fun z => (w.sh z).dx i
abbrev dv (w : Ink) (i : Fin 4) : Paint := fun z => (w.sh z).dk i
abbrev q (w : Ink) : Paint := fun z => (w.sh z).q

instance : Add Ink := ⟨fun w v => ⟨w.full + v.full, w.sh + v.sh⟩⟩
instance : SMul ℝ Ink := ⟨fun a w => ⟨a • w.full, a • w.sh⟩⟩
instance : Zero Ink := ⟨⟨0, 0⟩⟩
instance : Star Ink := ⟨fun w => ⟨star w.full, star w.sh⟩⟩

def comp (w v : Ink) : Ink :=
  ⟨compM Weyl w.full v.full, fun z => Sheet.hash (w.sh z) (v.sh z)⟩

end Ink

structure Expansion (r : Rate) (m : ℝ) (c : ℋ ℝ) (w : ℋ Ink) : Prop where
  p : (plan r).S m c w.p
  dx (i) : (plan r).S m c (w.dx i)
  dv (i) : (plan r).S (m-1) c (w.dv i)
  q : (plan r).S (m-1) c w.q
  err : (plan r).S (m-1-gain r) c (w.full - w.p - w.q)
  dx_eq (i) : Ev (w.dx i = PDO.dx i w.p)
  dv_eq (i) : Ev (w.dv i = PDO.dv i w.p)

variable {w v : ℋ Ink}

lemma gpos (r : Rate) : 0 < gain r := sub_pos.mpr r.lt
lemma gle (r : Rate) : gain r ≤ 1 :=
  (sub_le_self _ r.δ_nonneg).trans r.ρ_le

lemma Expansion.diffFull (h : Expansion r m c w) :
    (plan r).S (m-1) c (w.full - w.p) :=
  ((h.err.order (sub_le_self _ (gpos _).le)).add h.q).congr
    (Ev.all (sub_add_cancel _ _))

lemma Expansion.full (h : Expansion r m c w) : (plan r).S m c w.full :=
  ((h.diffFull.order (sub_le_self _ zero_le_one)).add h.p).congr
    (Ev.all (sub_add_cancel _ _))

lemma Expansion.mono (h : Expansion r m c w) (hm : m ≤ n) (hc : r.g.Dom c d) :
    Expansion r n d w :=
  ⟨h.p.mono hm hc, fun i => (h.dx i).mono hm hc,
   fun i => (h.dv i).mono (by gcongr) hc, h.q.mono (by gcongr) hc,
   h.err.mono (by gcongr) hc, h.dx_eq, h.dv_eq⟩

abbrev Ink.dc (w : Ink) (i : Letter 4) : Paint := i.elim w.dx w.dv

lemma Expansion.dc_eq (h : Expansion r m c w) (i : Letter 4) :
    Ev (w.dc i = pd i w.p) := by
  cases i with
  | inl i => exact h.dx_eq i
  | inr i => exact h.dv_eq i

lemma Expansion.zero : Expansion r m c 0 := by
  refine ⟨.zero, fun _ => .zero, fun _ => .zero, .zero, ?_, fun _ => ?_, fun _ => ?_⟩
  · exact Plan.S.zero.congr (Ev.all (show (0 : Paint) = 0 - 0 - 0 by simp))
  all_goals
    evt []
    symm; funext z; exact pd_const _ _

lemma Expansion.add (h : Expansion r m c w) (h' : Expansion r m c v) :
    Expansion r m c (w + v) := by
  have D (i : Letter 4) : Ev (w.dc i + v.dc i = pd i (w.p + v.p)) := by
    evt [h.dc_eq i, h'.dc_eq i, h.p.diff le_top, h'.p.diff le_top] with hw hv fw fv
    rw [hw, hv]
    symm; funext z
    exact pd_add i (fw z) (fv z)
  exact ⟨h.p.add h'.p, fun i => (h.dx i).add (h'.dx i), fun i => (h.dv i).add (h'.dv i),
    h.q.add h'.q, (h.err.add h'.err).congr <| Ev.all (show
      _ = w.full + v.full - (w.p + v.p) - (w.q + v.q) by abel),
    fun i => D (.inl i), fun i => D (.inr i)⟩

private def mapInk (L : Staff →L[ℝ] Staff) (w : Ink) : Ink :=
  ⟨fun z => L (w.full z), fun z => (L (w.p z), fun i => L (w.dx i z),
    fun i => L (w.dv i z), L (w.q z))⟩

private lemma Expansion.map (h : Expansion r m c w) (L : Staff →L[ℝ] Staff) :
    Expansion r m c (mapInk L w) := by
  have D (i : Letter 4) : Ev ((fun z => L (w.dc i z)) = pd i (fun z => L (w.p z))) := by
    evt [h.dc_eq i, h.p.diff le_top] with hw fw
    rw [hw]
    symm; funext z
    exact pd_clm i L (fw z)
  refine ⟨h.p.map L, fun i => (h.dx i).map L, fun i => (h.dv i).map L, h.q.map L,
    (h.err.map L).congr ?_, fun i => D (.inl i), fun i => D (.inr i)⟩
  evt []; funext z
  erw [Pi.sub_apply, Pi.sub_apply, map_sub, map_sub]; rfl

lemma Expansion.adj (h : Expansion r m c w) : Expansion r m c (star w) :=
  h.map (starL' ℝ).toContinuousLinearMap

lemma Expansion.smul (h : Expansion r m c w) (t : ℝ) : Expansion r m c (t • w) :=
  h.map (t • ContinuousLinearMap.id ℝ Staff)

lemma pd_paint (i : Letter 4) {f g : Paint} {z : Loc} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    pd i (f*g) z = pd i f z * g z + f z * pd i g z := by
  let A : Staff →L[ℝ] Staff →L[ℝ] Staff := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ Staff))
  exact pd_bilinear A i hf hg

-- The composition remainder with two pairs gains `1 + gain`, not merely
-- `2*gain`: one pair uses the better first derivative orders.

private lemma rem2 (h : Expansion r m c w) (h' : Expansion r n d v) :
    (plan r).S (m+n-1-gain r) (c*d) (compRemM Weyl 2 w.p v.p) := by
  apply h.p.compRemM_of h'.p
  intro w hw
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hw
  have hi : (plan r).cost i + (plan r).cost i.swap ≤ - gain r := (plan r).gain_cost i
  cases j with
  | inl j =>
    exact ⟨_, _, _, _, ((h.dx j).congr (h.dx_eq j)).pd i,
      ((h'.dv j).congr (h'.dv_eq j)).pd i.swap, by linarith only [hi], .refl⟩
  | inr j =>
    exact ⟨_, _, _, _, ((h.dv j).congr (h.dv_eq j)).pd i,
      ((h'.dx j).congr (h'.dx_eq j)).pd i.swap, by linarith only [hi], .refl⟩

private def bracket (w v : Ink) : Paint :=
  (-Complex.I / 2) • ∑ i, (w.dv i * v.dx i - w.dx i * v.dv i)

private lemma qcomp (w v : Ink) :
    (w.comp v).q = w.q * v.p + w.p * v.q + bracket w v := by
  funext z
  simp only [bracket, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]; rfl

lemma evfin {ι : Type} [Finite ι] {p : ι → ℋ Prop} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) :=
  Filter.eventually_all.mpr h

private lemma term (h : Expansion r m c w) (h' : Expansion r n d v) :
    Ev (compTerm Weyl 1 w.p v.p = bracket w v) := by
  evt [evfin h.dx_eq, evfin h.dv_eq,
    evfin h'.dx_eq, evfin h'.dv_eq] with hx hv hx' hv'
  norm_num only [compTerm, Weyl, bracket, hx, hv, hx', hv', Finset.sum_sub_distrib,
    ← smul_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    smul_smul, div_one, mul_one_div]
  rfl

private lemma bracket_S (h : Expansion r m c w) (h' : Expansion r n d v) :
    (plan r).S (m+n-1) (c*d) (bracket w v) := by
  apply Plan.S.const_smul
  apply Plan.S.sum
  intro i _
  exact (((h.dv i).mat_mul (h'.dx i)).order (by linarith)).sub
    (((h.dx i).mat_mul (h'.dv i)).order (by linarith))

private lemma rem1 {a b : ℋ Paint} (ha : (plan r).S m c a) (hb : (plan r).S n d b) :
    (plan r).S (m+n-gain r) (c*d) (compM Weyl a b - a*b) := by
  simpa only [Nat.cast_one, one_mul, compRemM_succ, compRemM_zero, compTerm] using!
    ha.compRemM hb Weyl 1

-- Expand first on p × p (keep distinct bracket); on all lower-order
-- products one can compose as pointwise multiplication up to the error.

private lemma errcomp (h : Expansion r m c w) (h' : Expansion r n d v) :
    (plan r).S (m+n-1-gain r) (c*d)
      (compM Weyl w.full v.full - w.p * v.p - (w.comp v).q) := by
  refine Plan.S.congr (Plan.S.add (Plan.S.add (Plan.S.add
    (((rem2 h h').add ((rem1 h.diffFull h'.p).order (by linarith))).add
      ((rem1 h.full h'.diffFull).order (by linarith)))
    ((h.err.mat_mul h'.p).order (by linarith)))
    ((h.p.mat_mul h'.err).order (by linarith)))
    ((h.diffFull.mat_mul h'.diffFull).order (by linarith [gle r]))) ?_
  evt [term h h', h.diffFull.add_compM h.p h'.p Weyl, h.full.compM_add h'.diffFull h'.p Weyl]
    with ht h1 h2
  rw [sub_add_cancel] at h1 h2
  rw [h2, h1, qcomp, compRemM_succ, compRemM_succ, compRemM_zero, ht, compTerm]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sub_mul, mul_sub]
  abel

lemma Expansion.comp (h : Expansion r m c w) (h' : Expansion r n d v) :
    Expansion r (m+n) (c*d) (w.comp v) := by
  have D (i : Letter 4) :
      Ev (w.dc i * v.p + w.p * v.dc i = pd i (w.p * v.p)) := by
    evt [h.dc_eq i, h'.dc_eq i, h.p.diff le_top, h'.p.diff le_top] with hw hv fw fv
    rw [hw, hv]
    symm; funext z; exact pd_paint i (fw z) (fv z)
  refine ⟨h.p.mat_mul h'.p, fun i => ((h.dx i).mat_mul h'.p).add (h.p.mat_mul (h'.dx i)),
    fun i => (((h.dv i).mat_mul h'.p).order (by linarith)).add
      ((h.p.mat_mul (h'.dv i)).order (by linarith)),
    ?_, errcomp h h', fun i => D (.inl i), fun i => D (.inr i)⟩
  exact ((((h.q.mat_mul h'.p).order (by linarith)).add
    ((h.p.mat_mul h'.q).order (by linarith))).add (bracket_S h h')).congr
      (Ev.all (qcomp w v).symm)

/-! Rebase a left symbol, possibly altered by smoothing. -/

def leftInk (a b : Paint) : Ink :=
  ⟨rebaseM (-Weyl) b, fun z => (a z, fun i => dx i a z, fun i => dv i a z,
    (Complex.I / 2) • ∑ i, dv i (dx i a) z)⟩

def lowInk (a b : Paint) : Ink :=
  ⟨rebaseM (-Weyl) b, fun z => Sheet.sub (a z)⟩

variable {a b : ℋ Paint}

private lemma left_rem (ha : (plan r).S m c a)
    (h : ∀ i, (plan r).S (m-1) c (dv i (dx i a))) :
    (plan r).S (m-1-gain r) c (rebaseRemM (-Weyl) 2 a) := by
  apply ha.rebaseRemM_of
  intro w hw
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hw
  have hi : (plan r).cost i + (plan r).cost i.swap ≤ - gain r := (plan r).gain_cost i
  cases j with
  | inl j =>
    refine (((h j).pd i.swap).pd i).order (by linarith only [hi]) |>.congr ?_
    exact ha.perm (w := [i, i.swap, .inr j, .inl j]) (.cons _ <|
      (List.Perm.cons _ (.swap ..)).trans (.swap ..)) le_top
  | inr j =>
    refine (((h j).pd i.swap).pd i).order (by linarith only [hi]) |>.congr
      (ha.perm (w := [i, i.swap, .inr j, .inl j]) (.cons _ (.swap ..)) le_top)

lemma left_expansion (ha : (plan r).S m c a)
    (hx : ∀ i, (plan r).S m c (dx i a))
    (hv : ∀ i, (plan r).S (m-1) c (dv i a))
    (hm : ∀ i, (plan r).S (m-1) c (dv i (dx i a)))
    (hd : (plan r).S (m-1-gain r) c (b-a)) :
    Expansion r m c (leftInk a b) := by
  refine ⟨ha, hx, hv, ?_, ?_, fun _ => Ev.all rfl, fun _ => Ev.all rfl⟩
  · refine ((Plan.S.sum (a := fun i => dv i (dx i a)) (u := .univ)
      (fun i _ => hm i)).const_smul (Complex.I/2)).congr (Ev.all ?_)
    intro
    funext z; rw [Pi.smul_apply, Finset.sum_apply]; rfl
  refine ((hd.rebaseM (-Weyl)).add (left_rem ha hm)).congr ?_
  evt [hd.rebaseM_add ha (-Weyl)] with he
  rw [sub_add_cancel] at he
  have ht : rebaseTerm (-Weyl) 1 a = (leftInk a b).q := by
    funext z
    rw [rebaseTerm, Pi.smul_apply, Finset.sum_apply]
    have : -Complex.I * ((-Weyl : ℝ) : ℂ) / ((0 : ℕ) + 1) = Complex.I / 2 := by
      unfold Weyl; push_cast; ring
    rw [this]
    simp only [rebaseTerm]; rfl
  change _ = rebaseM _ b - a - (leftInk a b).q
  rw [rebaseRemM_succ, rebaseRemM_succ, rebaseRemM_zero, ht, rebaseTerm, he]
  abel

lemma low_expansion (ha : (plan r).S (m-1) c a)
    (hd : (plan r).S (m-1-gain r) c (b-a)) :
    Expansion r m c (lowInk a b) := by
  have hb := ((hd.order (sub_le_self _ (gpos _).le)).add ha).congr (Ev.all (sub_add_cancel _ _))
  refine ⟨.zero, fun _ => .zero, fun _ => .zero, ha, ?_,
    (Expansion.zero (r := r) (m := m) (c := c)).dx_eq,
    (Expansion.zero (r := r) (m := m) (c := c)).dv_eq⟩
  have he := hb.rebaseRemM (-Weyl) 1
  simp only [Nat.cast_one, one_mul, rebaseRemM_succ, rebaseRemM_zero, rebaseTerm] at he
  exact (he.add hd).congr (Ev.all (show _ = rebaseM _ b - 0 - a by abel))

/-! Weyl pairings with test fields at every fixed regularity. -/

abbrev Data := IX → D 4
abbrev VectorScale := (torR 4 1).pi IX

def Rich (u : ℋ Data) : Prop := ∀ s : ℝ, Ev (VectorScale.Has s u)
abbrev run (a : Paint) (u : Data) := opM Weyl a u
def innerR (u v : Data) : ℝ := (VectorScale.pair u v).re
def score (a : Paint) (u : Data) : ℝ := innerR u (run a u)

variable {t : ℝ} {x y z : ℋ Data}

lemma Rich.run' (hx : Rich x) (ha : (plan r).S m c a) : Rich (run a x) := by
  intro t
  simpa only [add_sub_cancel_right] using! ha.opM_has Weyl (hx (t+m))

lemma innerR_comm (u v : Data) : innerR u v = innerR v u := by
  unfold innerR
  rw [← VectorScale.pair_conj u v, Complex.conj_re]

lemma innerR_add (hx : Rich x) (hy : Rich y) (hz : Rich z) :
    Ev (innerR x (y+z) = innerR x y + innerR x z) := by
  evt [hx 0, hy (-0), hz (-0)] with hx hy hz
  exact congrArg Complex.re (hx.pair_add_right hy hz)

lemma score_add (hx : Rich x) (ha : (plan r).S m c a) (hb : (plan r).S n d b) :
    Ev (score (a+b) x = score a x + score b x) := by
  evt [ha.opM_add_left hb Weyl (hx 0), innerR_add hx (hx.run' ha) (hx.run' hb)] with h h'
  unfold score run; rw [h]; exact h'

lemma score_smul (t : ℝ) (a : Paint) (u : Data) : score (t • a) u = t * score a u := by
  unfold score innerR run
  rw [← Complex.coe_smul, opM_smul_left, VectorScale.pair_smul_right, Complex.re_ofReal_mul]

lemma adjoint (hx : Rich x) (hy : Rich y) (ha : (plan r).S m c a) :
    Ev (innerR x (run a y) = innerR (run (star a) x) y) := by
  evt [ha.opM_pair Weyl (hy m) (hx 0) (by simp)] with he
  rw [show 1 - Weyl = Weyl by norm_num [Weyl]] at he
  exact congrArg Complex.re he

lemma score_skew (hx : Rich x) (ha : (plan r).S m c a) (hs : Ev (star a = -a)) :
    Ev (score a x = 0) := by
  evt [adjoint hx hx ha, hs] with h hs'
  rw [innerR_comm _ x] at h
  change score a x = score (star a) x at h
  rw [hs', ← neg_one_smul ℝ a, score_smul] at h
  linarith only [h]

lemma score_dom (hx : Rich x) (ha : (plan r).S (2*t) c a) :
    r.g.Dom (score a x) (c * VectorScale.norm t x ^ 2) := by
  have hv := ha.opM_dom Weyl (hx t)
  rw [show t - 2*t = -t by ring] at hv
  refine ((hv.mul_left (VectorScale.norm t x)).congr_right (Ev.all (show VectorScale.norm t x *
    (c * VectorScale.norm t x) = _ by ring))).mono_left ?_
  evt [hx t, hx.run' ha (-t)] with hx hy
  exact (Complex.abs_re_le_norm _).trans ((hx.pair_norm_le hy).trans (le_abs_self _))

abbrev weight (m : ℝ) : Paint := fun z => (br z.2 ^ m) • 1

def staffR : ℝ →L[ℝ] Staff := (ContinuousLinearMap.id ℝ ℝ).smulRight 1

lemma S_weight (r : Rate) (m : ℝ) : (plan r).S m 1 (weight m) :=
  ((plan r).s_weight m).map staffR

lemma score_weight (t : ℝ) (u : Data) :
    score (weight (2*t)) u = VectorScale.norm t u ^ 2 := by
  unfold score innerR
  suffices VectorScale.pair u (run (weight (2*t)) u) = (↑(VectorScale.norm t u ^ 2) : ℂ) by
    rw [this]; rfl
  unfold HScale.pair
  rw [VectorScale.norm_sq, Complex.ofReal_tsum]
  apply tsum_congr
  rintro ⟨i, k⟩
  change starRingEnd ℂ (u i k) * run _ u i k =
    (↑((wtR 1 k ^ t * ‖u i k‖)^2) : ℂ)
  have h : run (weight (2*t)) u i k = (br (lat k) ^ (2*t)) • u i k := by
    unfold run weight
    rw [opM_freq Weyl (fun ξ => (br ξ ^ (2*t)) • 1)]
    simp [Matrix.one_apply]
  have hp : 0 ≤ br (lat k) := Real.sqrt_nonneg _
  erw [h, wtR, max_self, ← br, mul_pow, ← Real.rpow_mul_natCast hp, Complex.real_smul,
    mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow,
    mul_comm 2 t]
  norm_num

open StaffForm

private abbrev dimCost := (Fintype.card IX : ℝ)^2

private lemma quadratic_le (A : Staff) (u : IX → ℂ) :
    |qeval u A| ≤ dimCost * ‖A‖ * size u := by
  apply (Complex.abs_re_le_norm _).trans
  unfold dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  suffices ∀ i j, ‖(star u) i * (A i j * u j)‖ ≤ ‖A‖ * size u by
    refine (norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => this i j))).trans ?_
    simp [dimCost, pow_two, mul_assoc]
  intro i j
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star, mul_left_comm]
  have he (k : IX) : ‖u k‖^2 ≤ size u :=
    Finset.single_le_sum (f := fun k => ‖u k‖^2) (by intros; positivity) (Finset.mem_univ k)
  gcongr
  · exact Matrix.norm_entry_le_entrywise_sup_norm _
  · nlinarith only [he i, he j, sq_nonneg (‖u i‖ - ‖u j‖)]

open Gauge

lemma br_pos (ξ : X 4) : 0 < br ξ := lt_of_lt_of_le zero_lt_one (one_le_br _)

private lemma offset_exists {R D : ℝ} (hR : 0 < R)
    (ha : (plan r).S (2*t+gain r) c a)
    (hh : Ev (∀ z : Loc, R ≤ br z.2 → ∀ u,
      -(D * |c|) * br z.2 ^ (2*t) * size u ≤ qeval u (a z))) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧
      Ev (∀ z u, 0 ≤ qeval u ((a + C • weight (2*t)) z)) := by
  obtain ⟨M, hM, h⟩ := Dom.uniform (G := r.g) (x := a)
    (a := fun z => c * br z.2 ^ (2*t+gain r)) (p := fun _ => True) (fun z _ => ha.val z)
  let B := dimCost * R ^ gain r
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hR.le _)
  refine ⟨(|D| + B*M) * |c|, ?_, ?_⟩
  · exact (((Dom.const _).add (hM.const_mul B)).mul_real (Dom.refl (a := c)).norm).congr_right
      (Ev.all (one_mul _))
  evt [hh, h] with hh h
  intro z u
  rw [Pi.add_apply, Pi.smul_apply, map_add, weight, map_smul, map_smul, qeval_one,
    smul_eq_mul, smul_eq_mul]
  have hu := size_nonneg u
  have hb := br_pos z.2
  have hm : 0 ≤ M := le_trans zero_le_one h.1
  rw [← mul_assoc, add_comm, ← neg_le_iff_add_nonneg]
  have hb' := Real.rpow_nonneg hb.le (2*t)
  have mono : Monotone fun x => x * |c| * br z.2 ^ (2*t) * size u := fun _ _ h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (abs_nonneg _)) hb') hu
  rcases le_total R (br z.2) with high | low
  · have v := hh z high u
    rw [neg_mul, neg_mul, neg_le] at v
    exact v.trans (mono ((le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg hB hm))))
  · apply ((neg_le_abs _).trans (quadratic_le (a z) u)).trans
    have he := h.2 z trivial
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb _), Real.rpow_add hb] at he
    have hg := gpos r
    have hd : 0 ≤ dimCost := sq_nonneg _
    calc
      _ ≤ dimCost * (M * (|c| * (br z.2 ^ (2*t) * R ^ gain r))) * size u := by
        apply mul_le_mul_of_nonneg_right _ hu
        apply mul_le_mul_of_nonneg_left (he.trans _) hd
        apply mul_le_mul_of_nonneg_left _ hm
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le low hg.le) hb'
      _ = B*M * |c| * br z.2 ^ (2*t) * size u := by dsimp [B]; ring
      _ ≤ _ := mono (le_add_of_nonneg_left (abs_nonneg _))

/-- Gårding after adding C times the weight to fix low frequencies and
absorb the negative part. Principal contributes zero by skewness; subprincipal
then needs one `gain` from Gårding. -/
lemma local_bound {R D : ℝ} (hR : 0 < R)
    (h : Expansion r (2*t+gain r+1) c w) (hx : Rich x)
    (hs : Ev (star w.p = -w.p))
    (hq : Ev (∀ z : Loc, R ≤ br z.2 → ∀ u,
      -(D * |c|) * br z.2 ^ (2*t) * size u ≤ qeval u (w.q z))) :
    r.g.Dom (max (-score w.full x) 0) (c * VectorScale.norm t x ^ 2) := by
  have ha := h.q
  rw [add_sub_cancel_right] at ha
  obtain ⟨C, hC, hpos⟩ := offset_exists hR ha hq
  have hb := (S_weight r (2*t)).const_smul' hC
  simp only [mul_one] at hb
  obtain ⟨M, hM, hg⟩ := (ha.add (hb.order (le_add_of_nonneg_right (gpos r).le))).gardingM Weyl hpos
  have : (2*t+gain r-(plan r).gain)/2 = t := by change (_ + _ - gain r)/_ = _; ring
  rw [this] at hg
  have he := h.err
  rw [add_sub_cancel_right, add_sub_cancel_right] at he
  refine (((hC.add hM).mul_right (VectorScale.norm t x ^ 2)).sub (score_dom hx he)).mono_left ?_
  evt [hg, hx ((2*t+gain r)/2), score_skew hx h.p hs, score_add hx ha hb,
    score_add hx he ha, score_add hx h.diffFull h.p] with hg hx h0 hadd h1 h2
  have hg' : -M * VectorScale.norm t x ^ 2 ≤ score _ x := hg.2 x hx
  rw [hadd, score_smul, score_weight] at hg'
  rw [sub_add_cancel] at h1 h2
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  apply max_le _ (norm_nonneg _)
  rw [h2, h1, h0, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  linarith only [hg']

/-! Scalar spatial windows. -/

open DSS Set Filter
open scoped Topology ContDiff

abbrev SpaceFun := X 4 → ℝ

variable {φ : SpaceFun}

lemma roll_cube (h : Window φ) : EqOn (roll φ) φ (cube 4) :=
  roll_eqOn_cube ((subset_tsupport φ).trans h.in_cube)

def pane (φ : SpaceFun) : Ink :=
  ⟨fun z => roll φ z.1 • 1, fun z =>
    (roll φ z.1 • 1, fun i => pd i (roll φ) z.1 • 1, 0, 0)⟩

lemma star_pane (φ : SpaceFun) : star (pane φ).full = (pane φ).full := by
  funext z
  change star (roll φ z.1 • (1 : Staff)) = roll φ z.1 • (1 : Staff)
  simp

lemma S_roll (r : Rate) (h : Window φ) :
    (plan r).S 0 1 (fun z => roll φ z.1) := by
  have hc : r.S 0 1 (fun _ : Loc => (1 : ℂ)) := .const (.const _)
  apply (hc.draw h 0).re.congr
  evt []
  funext z
  simp [draw, roll, ← Complex.ofReal_tsum]

abbrev std := standard ordinary

lemma expansion_pane (r : Rate) (h : Window φ) :
    Expansion r 0 1 (pane φ) := by
  have hp (r : Rate) : (plan r).S 0 1 (pane φ).p := (S_roll r h).map staffR
  have dp := Ev.const_iff.mp ((hp r).diff le_top)
  have dx' (i) : Ev ((pane φ).dx i = dx i (pane φ).p) := by
    evt []; symm; funext z
    exact (pd_inl i (dp z)).trans (pd_clm i staffR
      (((contDiff_roll h.compact h.smooth).differentiable (by simp)) z.1))
  refine ⟨hp r, fun i => ?_, fun i => .zero, .zero,
    Plan.S.zero.congr (Ev.all (show 0 = (pane φ).p - (pane φ).p - 0 by simp)), dx', fun i => ?_⟩
  · have hd := (hp std).dx i
    rw [zero_add] at hd
    refine (hd.transfer (Q := plan r) (.inl rfl) .refl .refl ?_).congr
      ((dx' i).mono fun h => h.symm)
    rintro (i|i)
    · exact r.δ_nonneg
    · exact neg_le_neg r.ρ_le
  · evt []; symm; funext z
    exact (pd_inr i (dp z)).trans (pd_const i ((pane φ).p z))

abbrev shutter : SpaceFun := fun x => χ x ^ 2

lemma win_shutter : Window shutter :=
  ⟨window_χ.smooth.pow _, (closure_mono
    (show Function.support shutter ⊆ Function.support χ from
      fun x hx hx' => hx (by simp [shutter, hx']))).trans window_χ.supp⟩

/-- Average the two placements of the shutter in a pairing. -/
def average (w : Ink) : Ink :=
  (1/2 : ℝ) • (w.comp (pane shutter) + (pane shutter).comp w)

lemma Expansion.average' (h : Expansion r m c w) :
    Expansion r m c (average w) := by
  have hp := expansion_pane r win_shutter
  have h1 := h.comp hp
  have h2 := hp.comp h
  simp only [add_zero, zero_add, mul_one, one_mul] at h1 h2
  exact (h1.add h2).smul _

lemma average_p (w : Ink) (z : Loc) :
    (average w).p z = roll shutter z.1 • w.p z := by
  change (1/2 : ℝ) • (w.p z * (roll shutter z.1 • 1) +
    (roll shutter z.1 • 1) * w.p z) = _
  rw [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  module

lemma average_q (w : Ink) (z : Loc) :
    (average w).q z = roll shutter z.1 • w.q z := by
  change (1/2 : ℝ) • ((Sheet.hash (w.sh z) ((pane shutter).sh z)).q +
    (Sheet.hash ((pane shutter).sh z) (w.sh z)).q) = _
  simp only [Sheet.q, Sheet.hash, Sheet.a, pane, Algebra.mul_smul_comm, mul_one, Sheet.dx,
    Sheet.dk, Pi.zero_apply, mul_zero, add_zero, sub_zero, Algebra.smul_mul_assoc, one_mul,
    zero_mul, zero_add, zero_sub, Finset.sum_neg_distrib, smul_neg, smul_add, Ink.q]
  module

lemma score_average (h : Expansion r m c w) (hx : Rich x) :
    Ev (score (average w).full x =
      (1/2 : ℝ) * (innerR x (run w.full (run (pane shutter).full x)) +
        innerR (run (pane shutter).full x) (run w.full x))) := by
  have hp := (expansion_pane r win_shutter).full
  evt [score_add hx (h.full.compM hp Weyl) (hp.compM h.full Weyl),
    h.full.opM_compM hp Weyl (hx 0), hp.opM_compM h.full Weyl (hx 0),
    adjoint hx (hx.run' h.full) hp] with ha h1 h2 he
  change score ((1/2 : ℝ) • (compM _ _ _ + compM _ _ _)) _ = _
  rw [score_smul, ha]
  rw [star_pane] at he
  unfold score run
  rw [h1, h2, he]

/-- Payment for coercivity. -/
def payCore (s : ℝ) : Ink :=
  ⟨weight (2*s), fun z => Sheet.sub (weight (2*s) z)⟩

def pay (s : ℝ) : Ink :=
  (pane χ).comp ((payCore s).comp (pane χ))

lemma pay_p (s : ℝ) : (pay s).p = 0 := by
  funext z; change _ * (0 * _) = (0 : Staff); simp

lemma pay_q (s : ℝ) (z : Loc) :
    (pay s).q z = roll χ z.1 ^ 2 • weight (2*s) z := by
  simp [pay, payCore, pane, Ink.q, Ink.comp, Sheet.q, Sheet.a, Sheet.dx, Sheet.dk,
    Sheet.hash, Sheet.sub, pow_two, smul_smul, mul_assoc, mul_comm (br z.2 ^ (2*s))]

lemma pay_expansion (r : Rate) (s : ℝ) :
    Expansion r (2*s+1) 1 (pay s) := by
  have hz := Expansion.zero (r := r) (m := 2*s+1) (c := 1)
  have hc : Expansion r (2*s+1) 1 (payCore s) := by
    refine ⟨.zero, fun _ => .zero, fun _ => .zero, ?_, ?_, hz.dx_eq, hz.dv_eq⟩
    · rw [add_sub_cancel_right]; exact S_weight r _
    · exact Plan.S.zero.congr (Ev.all (show 0 = weight (2*s) - 0 - weight (2*s) by simp))
  have hp := expansion_pane r window_χ
  simpa only [add_zero, zero_add, one_mul] using! hp.comp (hc.comp hp)

lemma score_pay (s : ℝ) (hx : Rich x) :
    Ev (score (pay s).full x = VectorScale.norm s (run (pane χ).full x) ^ 2) := by
  have hp := (expansion_pane std window_χ).full
  have hc := S_weight std (2*s)
  evt [hp.opM_compM (hc.compM hp Weyl) Weyl (hx 0), hc.opM_compM hp Weyl (hx 0),
    adjoint hx ((hx.run' hp).run' hc) hp] with he he' h
  rw [star_pane] at h
  rw [← score_weight]
  change innerR _ (opM Weyl (compM Weyl (pane χ).full
    (compM Weyl (weight _) (pane χ).full)) x) = _
  rw [he, he']
  exact h

/-! Comparison with a global sheet. -/

abbrev Global := Loc → Sheet

abbrev zoom (i : ℤ) (x : X 4) := (2 : ℝ) ^ i • x
def chart (i : ℤ) (z : Loc) : Loc := (zoom i z.1, len z.1 • z.2)
abbrev density (x : X 4) := (len x ^ 4)⁻¹

/-- Principal and subprincipal of a localized energy. -/
def Matches (w : Ink) (i : ℤ) (a : Global) : Prop :=
  ∀ z : Loc, z.1 ∈ cube 4 →
    w.p z = (χ z.1 ^ 2 * density z.1) • (a (chart i z)).a ∧
    w.q z = (χ z.1 ^ 2 * density z.1) • (a (chart i z)).q

lemma Matches.add {w v : Ink} {a b : Global} {i : ℤ}
    (h : Matches w i a) (k : Matches v i b) : Matches (w+v) i (a+b) := by
  intro z hz
  change w.p z + v.p z = _ ∧ w.q z + v.q z = _
  rw [(h z hz).1, (h z hz).2, (k z hz).1, (k z hz).2, ← smul_add, ← smul_add]
  exact ⟨rfl, rfl⟩

lemma χ_range {x : X 4} (h : χ x ≠ 0) : len x ∈ Icc (1/2) 2 :=
  Ioo_subset_Icc_self (tsupport_χ (subset_tsupport _ h))

lemma chart_ne {z : Loc} {i : ℤ} (h : χ z.1 ≠ 0) : (chart i z).1 ≠ 0 :=
  smul_ne_zero (by positivity) (fun he => h (he ▸ window_χ.zero))

lemma chart_br {z : Loc} (i : ℤ) (h : χ z.1 ≠ 0) :
    br (chart i z).2 / br z.2 ∈ Icc (1/2) 2 := by
  let r := len z.1
  have hlo : 1/2 ≤ r := (χ_range h).1
  have hhi : r ≤ 2 := (χ_range h).2
  have hp : 0 < r := by linarith
  have h1 := br_pos z.2
  have h2 := br_pos (r • z.2)
  constructor
  · rw [le_div_iff₀ h1]
    change _ ≤ br (r • z.2)
    have ha := br_smul_le r⁻¹ (r • z.2)
    rw [inv_smul_smul₀ hp.ne', abs_of_pos (by positivity)] at ha
    have hb : max 1 r⁻¹ ≤ 2 := max_le (by norm_num)
      (by rw [inv_eq_one_div, div_le_iff₀ hp]; linarith)
    linarith only [ha.trans (mul_le_mul_of_nonneg_right hb h2.le)]
  · rw [div_le_iff₀ h1]
    apply (br_smul_le r z.2).trans
    gcongr
    rw [abs_of_pos hp]
    exact max_le (by norm_num) hhi

private lemma factors (m : ℝ) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (i : ℤ) (z : Loc), χ z.1 ≠ 0 →
    density z.1 * br (chart i z).2 ^ m ∈ Icc (a * br z.2 ^ m) (b * br z.2 ^ m) := by
  let f : ℝ × ℝ → ℝ := fun x => (x.1 ^ 4)⁻¹ * x.2 ^ m
  let B := (Icc (1/2) (2 : ℝ)) ×ˢ (Icc (1/2) (2 : ℝ))
  have hp {x : ℝ} (h : x ∈ Icc (1/2) 2) : 0 < x := lt_of_lt_of_le (by norm_num) h.1
  have hc : ContinuousOn f B := by
    intro x hx
    have h := hp hx.1; have h' := hp hx.2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | positivity | exact .inl h'.ne')
  have hf {x} (h : x ∈ B) : 0 < f x := by
    have h₀ := hp h.1; have h₁ := hp h.2
    unfold f; positivity
  have hcpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hne : B.Nonempty := ⟨(1, 1), by norm_num [B]⟩
  obtain ⟨x, hx, hx'⟩ := hcpt.exists_isMinOn hne hc
  obtain ⟨y, hy, hy'⟩ := hcpt.exists_isMaxOn hne hc
  refine ⟨_, _, hf hx, hf hy, ?_⟩
  intro i z hz
  have h1 := br_pos z.2
  have h2 := br_pos (chart i z).2
  rw [mem_Icc, ← le_div_iff₀ (Real.rpow_pos_of_pos h1 _), ← div_le_iff₀ (Real.rpow_pos_of_pos h1 _),
    mul_div_assoc, ← Real.div_rpow h2.le h1.le]
  have hb : (len z.1, br (chart i z).2 / br z.2) ∈ B := ⟨χ_range hz, chart_br i hz⟩
  exact ⟨(hx' hb :), (hy' hb :)⟩

lemma on_cube {A : Paint} (h : ∀ ξ, Torus.Per fun x => A (x, ξ))
    (p : X 4 → Staff → Prop) (hh : ∀ z : Loc, z.1 ∈ cube 4 → p z.2 (A z))
    (z : Loc) : p z.2 (A z) := by
  obtain ⟨x, ξ⟩ := z
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  simpa only [h ξ x k] using hh (x + step k, ξ) hk

variable {A : ℋ Global} {i : ℋ ℤ}

def Skew (a : Global) : Prop := ∀ z, z.1 ≠ 0 → star (a z).a = -(a z).a

lemma skew_local (he : Expansion r m c w) (h : Ev (Matches w i A))
    (hs : Ev (Skew A)) : Ev (star w.p = -w.p) := by
  evt [he.p.per, h, hs] with hp h hs
  funext z
  refine on_cube hp (fun _ a => star a = -a) ?_ z
  intro z hz
  rw [(h z hz).1]
  by_cases h0 : χ z.1 = 0
  · simp [h0]
  · rw [star_smul, star_trivial, hs _ (chart_ne h0), smul_neg]

lemma matched_bound (he : Expansion r (2*t+gain r+1) c w)
    (h : Ev (Matches w i A)) (hs : Ev (Skew A)) (hx : Rich x)
    (hq : Ev (∀ z : Loc, z.1 ≠ 0 → ∀ u,
      -|c| * br z.2 ^ (2*t) * size u ≤ qeval u (A z).q)) :
    r.g.Dom (max (-score w.full x) 0) (c * VectorScale.norm t x ^ 2) := by
  obtain ⟨_, b, _, hb, hf⟩ := factors (2*t)
  refine local_bound (D := b) zero_lt_one he hx (skew_local he h hs) ?_
  evt [he.q.per, h, hq] with hp h hq
  refine fun z _ => on_cube hp
    (fun ξ a => ∀ u, -(b * |c|) * br ξ ^ (2*t) * size u ≤ qeval u a) ?_ z
  intro z hz u
  rw [(h z hz).2, map_smul, smul_eq_mul]
  have hu := size_nonneg u
  rw [neg_mul, neg_mul]
  by_cases h0 : χ z.1 = 0
  · simp only [h0, zero_pow (by decide : 2 ≠ 0), zero_mul, neg_nonpos]
    positivity
  have hχ : χ z.1 ^ 2 ≤ 1 := pow_le_one₀ (χ_mem _).1 (χ_mem _).2
  have hi : χ z.1 ^ 2 * (density z.1 * br (chart i z).2 ^ (2*t)) ≤ b * br z.2 ^ (2*t) :=
    (mul_le_of_le_one_left (by positivity) hχ).trans (hf i z h0).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq _ (chart_ne h0) u) (by positivity))
  have hneg : -(|c| * size u) ≤ 0 := neg_nonpos.mpr (by positivity)
  convert mul_le_mul_of_nonpos_left hi hneg using 1 <;> ring

/-- Ordinary-regime coercivity. First subtract a positive multiple of the
pay operator, uniformly in the particular expansion and cutoff frequency.
Above the modified cutoff the residual subprincipal is nonnegative. -/
lemma matched_positive (s δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {A : ℋ Global} {i : ℋ ℤ} {w : ℋ Ink} {x : ℋ Data} {R : ℝ},
      Expansion std (2*s+1) 1 w →
      Ev (Matches w i A) → Ev (Skew A) → Rich x →
      Ev (∀ z : Loc, z.1 ≠ 0 → R ≤ br z.2 → ∀ u,
        δ * br z.2 ^ (2*s) * size u ≤ qeval u (A z).q) →
      ordinary.Dom
        (max (η * VectorScale.norm s (run (pane χ).full x) ^ 2 - score w.full x) 0)
        (1 * VectorScale.norm (s-0.5) x ^ 2) := by
  obtain ⟨a, _, ha, _, hf⟩ := factors (2*s)
  let η := a*δ
  refine ⟨η, mul_pos ha hδ, ?_⟩
  intro A i w x R he h hs hx hq
  let v : ℋ Ink := w + -η • pay s
  have hp := (pay_expansion std s).smul (-η)
  have hv : Expansion std (2*(s-0.5)+gain std+1) 1 v := by
    rw [show 2*(s-0.5)+gain std = 2*s by change _ + (1-0) = _; ring]
    exact he.add hp
  refine (local_bound (D := 0) (show 0 < max 1 (2*R) by positivity) hv hx ?_ ?_).congr ?_
  · evt [skew_local he h hs] with hh
    change star (w.p + -η • (pay s).p) = -(w.p + -η • (pay s).p)
    simpa [pay_p]
  · evt [hv.q.per, h, hq] with hp h hq
    simp only [zero_mul, neg_zero]
    refine on_cube hp (fun ξ a => max 1 (2*R) ≤ br ξ → ∀ u, 0 ≤ qeval u a) ?_
    intro z hz hr u
    change 0 ≤ qeval u (w.q z + -η • (pay s).q z)
    simp only [(h z hz).2, pay_q, roll_cube window_χ hz, weight, map_add, map_smul, qeval_one,
      smul_eq_mul, neg_mul]
    rw [← sub_eq_add_neg, sub_nonneg]
    by_cases h0 : χ z.1 = 0
    · simp [h0]
    have h1 := br_pos z.2
    have hu := size_nonneg u
    have hr' : R ≤ br (chart i z).2 := by
      linarith only [(le_div_iff₀ h1).mp (chart_br i h0).1, (le_max_right _ _).trans hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq _ (chart_ne h0) hr' u) (by positivity))
    dsimp [η]
    convert mul_le_mul_of_nonneg_left (hf i z h0).1
      (show 0 ≤ δ * χ z.1 ^ 2 * size u by positivity) using 1 <;> ring
  · evt [score_add hx he.full hp.full, score_pay s hx] with h1 h2
    change max (-score (w.full + _) x) 0 = _
    rw [h1]
    change max (-(score _ x + score (-η • (pay s).full) x)) 0 = _
    rw [score_smul, h2]; congr 1; ring

/-! A volume window and the tested sheet. -/

def sleeve := {x : X 4 | len x ∈ Icc 0.4 2.2}
def lapel := {x : X 4 | len x ∈ Icc 0.45 2.1}

lemma lapel_sleeve : lapel ⊆ sleeve :=
  fun _ hx => Icc_subset_Icc (by norm_num) (by norm_num) hx

lemma χ_lapel {x : X 4} (h : χ x ≠ 0) : x ∈ lapel :=
  Icc_subset_Icc (by norm_num) (by norm_num) (χ_range h)

lemma sleeve_pos {x : X 4} (h : x ∈ sleeve) : 0 < len x :=
  lt_of_lt_of_le (by norm_num) h.1

lemma sleeve_cube {x : X 4} (h : x ∈ sleeve) : ‖x‖ < Real.pi :=
  lt_of_le_of_lt ((norm_le_len x).trans h.2) (lt_trans (by norm_num) Real.pi_gt_three)

def volumePane (x : X 4) : ℝ :=
  Real.smoothTransition ((len x - 0.4) * 100) *
  Real.smoothTransition ((2.2 - len x) * 100) * density x

lemma volume_supp : tsupport volumePane ⊆ sleeve := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_len)
  intro x hx
  constructor <;> by_contra! h <;> apply hx <;> unfold volumePane
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos
      (show (2.2 - len x) * 100 ≤ 0 by linarith), mul_zero, zero_mul]

lemma window_volume : Window volumePane := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun x h =>
    ⟨sleeve_cube (volume_supp h), len_pos.mp (sleeve_pos (volume_supp h))⟩⟩
  intro x
  by_cases h : x ∈ tsupport volumePane
  · have hp := sleeve_pos (volume_supp h)
    have hx := len_pos.mp hp
    unfold volumePane density
    fun_prop (disch := first | exact hx | positivity)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)

lemma volume_density {x : X 4} (h : x ∈ lapel) : volumePane =ᶠ[𝓝 x] density := by
  obtain ⟨ha, hb⟩ := h
  filter_upwards [continuous_len.continuousAt (x := x) (Ioo_mem_nhds
    (show 0.41 < len x from lt_of_lt_of_le (by norm_num) ha)
    (show len x < 2.19 from lt_of_le_of_lt hb (by norm_num)))]
    with y ⟨ha', hb'⟩
  unfold volumePane
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ha']),
    Real.smoothTransition.one_of_one_le (by linarith only [hb']), one_mul, one_mul]

lemma pd_len (i : Fin 4) {x : X 4} (h : x ≠ 0) : pd i len x = x i / len x := by
  rw [pd, fderiv_len h]
  change x ⬝ᵥ Pi.single i 1 / _ = _
  simp

lemma pd_density (i : Fin 4) {x : X 4} (h : x ≠ 0) :
    pd i density x = density x * (len x)⁻¹ * (-4 * x i / len x) := by
  refine (pd_scalar i ((hasDerivAt_pow 4 (len x)).inv (by dsimp; positivity))
    ((contDiffAt_len (n := 1) h).differentiableAt one_ne_zero)).trans ?_
  rw [pd_len i h]
  unfold density
  norm_num only
  field_simp

/-- Change normalized to torus derivatives on the sheet. -/
def shrink (r : ℝ) (a : Sheet) : Sheet :=
  (a.a, r⁻¹ • a.dx, r • a.dk, a.q)

lemma shrink_add (r : ℝ) (a b : Sheet) :
    shrink r (a+b) = shrink r a + shrink r b := by
  simp only [shrink, Sheet.dx, Sheet.dk, Prod.fst_add, Prod.snd_add, smul_add]
  rfl

lemma shrink_star (r : ℝ) (a : Sheet) :
    shrink r (star a) = star (shrink r a) := by
  refine Prod.ext rfl (Prod.ext
    (show r⁻¹ • star a.dx = star (r⁻¹ • a.dx) by simp)
    (Prod.ext (show r • star a.dk = star (r • a.dk) by simp) rfl))

lemma shrink_hash {r : ℝ} (hr : r ≠ 0) (a b : Sheet) :
    Sheet.hash (shrink r a) (shrink r b) = shrink r (Sheet.hash a b) := by
  simp [Sheet.hash, shrink, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q,
    smul_smul, hr, smul_add, Pi.smul_def]

private lemma hash_smul (r : ℝ) (a b : Sheet) :
    Sheet.hash (r • a) b = r • Sheet.hash a b ∧ Sheet.hash a (r • b) = r • Sheet.hash a b :=
  ⟨(Sheet.hashLM.flip b).map_smul r a, (Sheet.hashLM a).map_smul r b⟩

lemma zoom_len (i : ℤ) (x : X 4) : len (zoom i x) = 2 ^ i * len x := by
  rw [zoom, len_smul, abs_of_pos (by positivity)]

lemma vol_zoom (i : ℤ) (x : X 4) : Sheet.vol (zoom i x) = Sheet.vol x := by
  unfold Sheet.vol
  rw [zoom_len]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  change (-4 * ((2 : ℝ)^i * x j) / _) • _ = _
  rw [mul_left_comm, mul_div_mul_left _ _ (by positivity)]

lemma pane_volume_sh (i : ℤ) (z : Loc) (hz : z.1 ∈ lapel) :
    (pane volumePane).sh z = density z.1 • shrink (len z.1) (Sheet.vol (chart i z).1) := by
  have he : roll volumePane =ᶠ[𝓝 z.1] density := by
    refine EventuallyEq.trans ?_ (volume_density hz)
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (sleeve_cube (lapel_sleeve hz)))] with x hx
    exact roll_cube window_volume (mem_cube_of_lt hx)
  have hn := len_pos.mp (sleeve_pos (lapel_sleeve hz))
  simp only [chart, vol_zoom]
  simp [pane, Sheet.vol, shrink, Sheet.a, Sheet.dx, Sheet.dk,
    Sheet.q, he.self_of_nhds, fun j => pd_congr j he, fun j => pd_density j hn,
    Pi.smul_def, smul_smul, mul_assoc]

def Aligns (w : Ink) (i : ℤ) (a : Global) : Prop :=
  ∀ z : Loc, z.1 ∈ lapel → w.sh z = shrink (len z.1) (a (chart i z))

lemma Aligns.add {w v : Ink} {i : ℤ} {a b : Global}
    (h : Aligns w i a) (k : Aligns v i b) : Aligns (w+v) i (a+b) := by
  intro z hz
  change w.sh z + v.sh z = _
  rw [Pi.add_apply, shrink_add, h _ hz, k _ hz]

lemma Aligns.comp {w v : Ink} {i : ℤ} {a b : Global}
    (h : Aligns w i a) (k : Aligns v i b) :
    Aligns (w.comp v) i (fun z => Sheet.hash (a z) (b z)) := by
  intro z hz
  change Sheet.hash _ _ = _
  rw [h _ hz, k _ hz, shrink_hash (sleeve_pos (lapel_sleeve hz)).ne']

def sandwich (w v : Ink) : Ink :=
  (star w).comp ((pane volumePane).comp v)

lemma sandwich_expansion (h : Expansion r m c w) (k : Expansion r n d v) :
    Expansion r (m+n) (c*d) (sandwich w v) := by
  simpa only [zero_add, one_mul] using!
    h.adj.comp ((expansion_pane r window_volume).comp k)

lemma Aligns.matches {w v : Ink} {i : ℤ} {a b : Global}
    (h : Aligns w i a) (k : Aligns v i b) :
    Matches (average (sandwich w v)) i (fun z => Sheet.test z.1 (a z) (b z)) := by
  intro z hz
  rw [average_p, average_q, roll_cube win_shutter hz]
  by_cases h0 : χ z.1 = 0
  · simp [shutter, h0]
  have hz' := χ_lapel h0
  have he : (sandwich w v).sh z = density z.1 • shrink (len z.1)
      (Sheet.test (chart i z).1 (a (chart i z)) (b (chart i z))) := by
    change Sheet.hash (star (w.sh z)) (Sheet.hash _ _) = _
    have hp := (sleeve_pos (lapel_sleeve hz')).ne'
    rw [h _ hz', k _ hz', pane_volume_sh i z hz', (hash_smul ..).1, (hash_smul ..).2,
      ← shrink_star, shrink_hash hp, shrink_hash hp]
    rfl
  rw [Ink.p, Ink.q, he, mul_smul, mul_smul]
  exact ⟨rfl, rfl⟩

lemma sandwich_pair (h : Expansion r m c w) (k : Expansion r n d v)
    (hx : Rich x) (hy : Rich y) :
    Ev (innerR x (run (sandwich w v).full y) =
      innerR (run w.full x) (run (pane volumePane).full (run v.full y))) := by
  have hp := (expansion_pane r window_volume).full
  have he := h.adj.full
  evt [he.opM_compM (hp.compM k.full Weyl) Weyl (hy 0),
    hp.opM_compM k.full Weyl (hy 0), adjoint hx ((hy.run' k.full).run' hp) he]
    with h1 h2 h3
  change innerR _ (opM Weyl (compM _ _ (compM _ _ _)) _) = _
  rw [h1, h2]
  simpa only [show star (star w).full = w.full from star_star w.full] using h3

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal
