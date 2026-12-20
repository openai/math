module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Call
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Path
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Recovery error bounds

At a stage on a reflecting path, take finitely many intervals.
A bound on the sum of payoffs (one competitor per interval)
which depends continuously on the probe, and is known for named
competitors, bounds the sum of true calls as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {B : Blocks}

def tests (v : Dims B) : Set (Form v) :=
  ⋃ i, Form.sq v i '' Set.range (TopologicalSpace.denseSeq (v i → ℝ))

theorem tests_countable (v : Dims B) : (tests v).Countable :=
  Set.countable_iUnion fun _ => (Set.countable_range _).image _

variable {v : Dims B} {O : Orchard v} {P : O.Path}

def namedPay (P : O.Path) (A U : O.Term) (z : Probe v) (t : ℝ) : ℝ :=
  z.sq.dot (P.d U - P.d A) + t * (P.r U - P.r A)

private theorem exists_named (b : O.Basic) (c : O.Calls)
    {z : Probe v} {t : ℝ} (see : P.Sees z.sq)
    {n : ℕ} {A C : O.Term} (h : O.Interval (P.stage n) A C)
    (hA : P.Named A) (hC : P.Named C)
    {a : ℝ} (ha : a < O.call (P.stage n) A C z t) :
    ∃ U, P.Named U ∧ A ≤ U ∧ U ≤ C ∧ a < namedPay P A U z t := by
  obtain ⟨d, had, hd⟩ := exists_between ha
  obtain ⟨k, hk, ra, hk'⟩ := ((eventually_ge_atTop n).and ((P.realize hA).and
    (see hA hC (-t) (d + (z.sq.dot (P.d A) + t * P.r A)) (sub_pos.mpr had)))).exists
  rw [← c.stable (P.mono hk) h] at hd
  obtain ⟨_, ⟨i, hi, W, fw, wa, wc, rfl⟩, win, _⟩ :=
    (c.lub (h.further b.toSetup (P.mono hk)) z t).exists_between hd
  rw [Orchard.pay, b.r_stable hi ra.1, b.d_stable hi ra.1, ra.2.1, ra.2.2, map_sub] at win
  obtain ⟨U, hU, ua, uc, uwin⟩ := hk' i hi W fw wa wc (by linarith only [win])
  refine ⟨U, hU, ua, uc, ?_⟩
  rw [namedPay, map_sub]
  linarith only [uwin]

private theorem sum_approx {ι : Type*} [Fintype ι] {w : ι → ℝ} {S : ι → Set ℝ} {b : ℝ}
    (exists_between : ∀ i x, x < w i → ∃ y ∈ S i, x < y)
    (h : ∀ y : ι → ℝ, (∀ i, y i ∈ S i) → ∑ i, y i ≤ b) :
    ∑ i, w i ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / (Fintype.card ι + 1 : ℝ)
  have hd : 0 < d := div_pos hε (by positivity)
  choose y mem near using fun i => exists_between i (w i - d) (sub_lt_self _ hd)
  calc
    _ ≤ ∑ i, (y i + d) := Finset.sum_le_sum fun i _ => (sub_lt_iff_lt_add.mp (near i)).le
    _ = ∑ i, y i + Fintype.card ι * d := by simp [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (h y mem) <| calc
      _ ≤ (Fintype.card ι + 1 : ℝ) * d := by linarith only [hd]
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Simultaneous true-call bound from a continuous named-payoff bound on
the path. The strike can vary continuously with the probe. -/
theorem sum_call_le {ι : Type*} [Fintype ι] (b : O.Basic) (c : O.Calls)
    (see : ∀ X ∈ tests v, P.Sees X)
    {n : ℕ} {A C : ι → O.Term} (h : ∀ i, O.Interval (P.stage n) (A i) (C i))
    (hA : ∀ i, P.Named (A i)) (hC : ∀ i, P.Named (C i))
    {t : ι → Probe v → ℝ} {r : Probe v → ℝ}
    (ct : ∀ i k, Continuous fun x => t i ⟨k,x⟩)
    (cr : ∀ k, Continuous fun x => r ⟨k,x⟩)
    (bound : ∀ z (U : ι → O.Term),
      (∀ i, P.Named (U i) ∧ A i ≤ U i ∧ U i ≤ C i) →
      ∑ i, namedPay P (A i) (U i) z (t i z) ≤ r z)
    (z : Probe v) :
    ∑ i, O.call (P.stage n) (A i) (C i) z (t i z) ≤ r z := by
  have dense (q : Probe v) (hq : q.sq ∈ tests v) :
      ∑ i, O.call (P.stage n) (A i) (C i) q (t i q) ≤ r q := by
    refine sum_approx (S := fun i =>
      (fun U => namedPay P (A i) U q (t i q)) ''
      {U | P.Named U ∧ A i ≤ U ∧ U ≤ C i}) ?_ ?_
    · intro i x hx
      obtain ⟨U, un, ua, uc, uw⟩ :=
        exists_named b c (see q.sq hq) (h i) (hA i) (hC i) hx
      exact ⟨_, ⟨U, ⟨un,ua,uc⟩, rfl⟩, uw⟩
    intro y hy
    choose U good eq using hy
    exact (Finset.sum_congr rfl (fun i _ => eq i)).ge.trans (bound q U good)
  refine sum_approx (S := fun i => O.profits (P.stage n) (A i) (C i) z (t i z)) ?_ ?_
  · intro i x hx
    obtain ⟨y,hy,lt,_⟩ := (c.lub (h i) _ _).exists_between hx
    exact ⟨y,hy,lt⟩
  intro y hy
  choose k hk U fresh ua uc eq using hy
  rw [Finset.sum_congr rfl (fun i _ => eq i)]
  rcases z with ⟨l, x⟩
  have cl : IsClosed {x | ∑ i, O.pay (k i) (A i) (U i) ⟨l,x⟩ (t i ⟨l,x⟩) ≤ r ⟨l,x⟩} :=
    isClosed_le (continuous_finsetSum _ fun i _ =>
      (Form.continuous_dot (Form.continuous_sq v l) continuous_const).add
        ((ct i l).mul continuous_const)) (cr l)
  refine closure_minimal ?_ cl (TopologicalSpace.denseRange_denseSeq _ x)
  intro y hy
  exact (Finset.sum_le_sum fun i _ => c.pay_le (h i) (hk i) (fresh i) (ua i) (uc i)).trans
    (dense ⟨l,y⟩ <| Set.mem_iUnion.mpr ⟨l, y, hy, rfl⟩)


/-! ## Uniform stability for perturbed chain data

Endpoint values (mass and degree) determine step slopes on the
positive-mass locus. In recovery, endpoint errors perturb a covariance
formula. Also intermediate named values determining payoffs are matched
one-sidedly (degree up to `ε • 1`, mass up to `ε`).
We will absorb both errors uniformly on compact sets of tests.
-/

/-- Chain data: low (false) and high (true) endpoint values on each step. -/
abbrev Snap (v : Dims B) (ι : Type*) := ι → Bool → ℝ × Form v

namespace Snap
variable {ι : Type*}

def mass (D : Snap v ι) (i : ι) : ℝ :=
  (D i true).1 - (D i false).1

def Pos (D : Snap v ι) : Prop := ∀ i, 0 < D.mass i

def slope (D : Snap v ι) (i : ι) : Form v :=
  (D.mass i)⁻¹ • ((D i true).2 - (D i false).2)

def value (D : Snap v ι) (i : ι) (X : Form v) : ℝ :=
  X.dot (D.slope i)

/-- Spread payoff for one competitor. -/
def pay (D : Snap v ι) (i : ι) (X : Form v) (r : ℝ) (d : Form v) : ℝ :=
  X.dot (d - (D i false).2) - D.value i X * (r - (D i false).1)

/-- Error for one payoff comparison from D' back to D. -/
def err (D D' : Snap v ι) (ε : ℝ) (i : ι) (X : Form v) : ℝ :=
  ε * X.dot 1 +
  (X.dot (D i false).2 - X.dot (D' i false).2) +
  |D'.value i X| * (ε + |(D' i false).1 - (D i false).1|) +
  |D.value i X - D'.value i X| * D.mass i

theorem pay_compare {D D' : Snap v ι} {ε : ℝ} {i : ι}
    {X : Form v} (hX : 0 ≤ X)
    {r r' : ℝ} {d d' : Form v}
    (lo : (D i false).1 ≤ r) (hi : r ≤ (D i true).1)
    (hr : |r' - r| ≤ ε) (hd : d' ≤ d + ε • 1) :
    D'.pay i X r' d' ≤ D.pay i X r d + D.err D' ε i X := by
  have a := Form.dot_le_dot hd hX
  rw [Form.dot_comm _ X, Form.dot_comm _ X, map_add, map_smul, smul_eq_mul] at a
  have b : D'.value i X * ((r - r') + ((D' i false).1 - (D i false).1)) ≤
      |D'.value i X| * (ε + |(D' i false).1 - (D i false).1|) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _)
    rw [abs_sub_comm r r']
    exact add_le_add hr le_rfl
  have c : (D.value i X - D'.value i X) * (r - (D i false).1) ≤
      |D.value i X - D'.value i X| * D.mass i :=
    mul_le_mul (le_abs_self _) (sub_le_sub hi le_rfl) (sub_nonneg.mpr lo) (abs_nonneg _)
  simp only [pay, err, map_sub]
  linarith only [a,b,c]

theorem err_self (D : Snap v ι) (i : ι) (X : Form v) : D.err D 0 i X = 0 := by
  simp [err]

theorem value_cont (D : Snap v ι) (i : ι) : Continuous (D.value i) :=
  Form.continuous_dot continuous_id continuous_const

theorem err_cont (D D' : Snap v ι) (ε : ℝ) (i : ι) :
    Continuous (D.err D' ε i) := by
  unfold err
  exact (((continuous_const.mul (Form.continuous_dot continuous_id continuous_const)).add
    ((Form.continuous_dot continuous_id continuous_const).sub
      (Form.continuous_dot continuous_id continuous_const))).add
    ((D'.value_cont i).abs.mul continuous_const)).add
    (((D.value_cont i).sub (D'.value_cont i)).abs.mul continuous_const)

def cov [Fintype ι] (D : Snap v ι) (X Y : Form v) : ℝ :=
  ∑ i, D.mass i * (D.value i X * D.value i Y)

section
variable {S : Type*} [TopologicalSpace S] {s : S} {D : S → Snap v ι} {X Y : S → Form v}

private theorem end_at (h : ContinuousAt D s) (i : ι) (b : Bool) :
    ContinuousAt (fun t => D t i b) s := by
  exact (continuous_apply b).continuousAt.comp ((continuous_apply i).continuousAt.comp h)

private theorem mass_at (h : ContinuousAt D s) (i : ι) :
    ContinuousAt (fun t => (D t).mass i) s :=
  (end_at h i true).fst.sub (end_at h i false).fst

private theorem dot_at (hx : ContinuousAt X s) (hy : ContinuousAt Y s) :
    ContinuousAt (fun t => (X t).dot (Y t)) s :=
  have h : Continuous (fun p : Form v × Form v => p.1.dot p.2) :=
    Form.continuous_dot continuous_fst continuous_snd
  (h.continuousAt.comp (hx.prodMk hy) : _)

private theorem value_at (h : ContinuousAt D s) (pos : (D s).Pos)
    (hx : ContinuousAt X s) (i : ι) :
    ContinuousAt (fun t => (D t).value i (X t)) s :=
  dot_at hx (((mass_at h i).inv₀ (pos i).ne').smul
    ((end_at h i true).snd.sub (end_at h i false).snd))

private theorem cov_at [Fintype ι] (h : ContinuousAt D s) (pos : (D s).Pos)
    (hx : ContinuousAt X s) (hy : ContinuousAt Y s) :
    ContinuousAt (fun t => (D t).cov (X t) (Y t)) s :=
  tendsto_finsetSum _ fun i _ =>
    (mass_at h i).mul ((value_at h pos hx i).mul (value_at h pos hy i))

private theorem err_at (D₀ : Snap v ι) (h : ContinuousAt D s) (pos : (D s).Pos)
    {ε : S → ℝ} (he : ContinuousAt ε s)
    (hx : ContinuousAt X s) (i : ι) :
    ContinuousAt (fun t => D₀.err (D t) (ε t) i (X t)) s :=
  (((he.mul (dot_at hx continuousAt_const)).add
    ((dot_at hx continuousAt_const).sub (dot_at hx (end_at h i false).snd))).add
    ((value_at h pos hx i).abs.mul
      (he.add ((end_at h i false).fst.sub continuousAt_const).abs))).add
    ((((D₀.value_cont i).continuousAt.comp hx).sub (value_at h pos hx i)).abs.mul continuousAt_const)
end

variable [Fintype ι]

structure Near (D D' : Snap v ι) (ε : ℝ) (K : Set (Form v)) (η : ℝ) : Prop where
  pos : D'.Pos
  err {X} : X ∈ K → ∑ i, D.err D' ε i X ≤ η
  cov {X Y} : X ∈ K → Y ∈ K → |D'.cov X Y - D.cov X Y| ≤ η

private theorem eventually_near {D : Snap v ι} (pos : D.Pos)
    {K : Set (Form v)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (D, (0:ℝ)), D.Near p.1 p.2 K η := by
  have hp : ∀ᶠ p in 𝓝 (D, (0:ℝ)), p.1.Pos := by
    apply eventually_all.mpr
    intro i
    exact Tendsto.eventually (mass_at continuousAt_fst i) (lt_mem_nhds (pos i))
  have he : ∀ᶠ p in 𝓝 (D, (0:ℝ)), ∀ X ∈ K, ∑ i, D.err p.1 p.2 i X ≤ η := by
    apply hK.eventually_forall_of_forall_eventually
    intro X _
    have c : ContinuousAt (fun a => ∑ i, D.err a.1.1 a.1.2 i a.2) ((D, (0:ℝ)), X) :=
      tendsto_finsetSum _ fun i _ => err_at D continuousAt_fst.fst pos
        continuousAt_fst.snd continuousAt_snd i
    exact Tendsto.eventually c (ge_mem_nhds (by simpa [err_self]))
  have hc : ∀ᶠ p in 𝓝 (D, (0:ℝ)), ∀ xy ∈ K ×ˢ K,
      |p.1.cov xy.1 xy.2 - D.cov xy.1 xy.2| ≤ η := by
    apply (hK.prod hK).eventually_forall_of_forall_eventually
    intro xy _
    have c : ContinuousAt
        (fun a => |cov a.1.1 a.2.1 a.2.2 - D.cov a.2.1 a.2.2|) ((D, (0:ℝ)), xy) :=
      ((cov_at continuousAt_fst.fst pos continuousAt_snd.fst continuousAt_snd.snd).sub
        (cov_at continuousAt_const pos continuousAt_snd.fst continuousAt_snd.snd)).abs
    exact Tendsto.eventually c (ge_mem_nhds (by simpa))
  filter_upwards [hp, he, hc] with p pp pe pc
  exact ⟨pp, fun {X} => pe X, fun {X Y} x y => pc (X,Y) ⟨x,y⟩⟩

/-- Choose a tolerance giving simultaneous stability of payoff estimates
and covariance, uniformly on a compact set of tests. -/
theorem exists_tolerance {D : Snap v ι} (pos : D.Pos)
    {K : Set (Form v)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ D' : Snap v ι,
      (∀ i b, |(D' i b).1 - (D i b).1| < ε) →
      (∀ i b, ‖(D' i b).2 - (D i b).2‖ < ε) →
      D.Near D' ε K η := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_near pos hK hη)
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨ε, hε, fun D' r d => h (y := (D', ε)) ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  change dist D' D < _ ∧ dist ε 0 < _
  constructor
  · rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro b
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    exact ⟨(r i b).trans hεδ, (d i b).trans hεδ⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos hε]

end Snap
end OAI.NumberTheory.BSD.RADCOM.C05.Law
