module
public import OAI.NumberTheory.BSD.C05.Frame.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Levels of approximation and score

Finite levels exactly suffice for score iteration; we do not need to
pass to a maximizing sequence.
Also defines losses detecting approximations, via quadratic interpolation.
To treat both kinds of errors uniformly, use bi-quadratic errors (weighted
dot product for the lane-valued errors).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast
namespace OAI.NumberTheory.BSD.GFrame

open Filter
open scoped Topology

/-- Cost in quadratic interpolation. -/
def fees {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : E) : ℝ :=
  ∑ i, |QGrid.coeff E i x|

lemma fees_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (x : E) : 0 ≤ fees x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma Quad.abs_le {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {q : E → ℝ} (hq : Quad q) {C : ℝ} (h : ∀ i, |q (QGrid.point E i)| ≤ C)
    (x : E) :
    |q x| ≤ fees x * C := by
  rw [hq.interp x]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [fees, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

namespace Bench

variable (B : Bench)

/-- Two kinds of bi-quadratic error, selected by first parameter. -/
def error (t : Bool) (b b' : Bool) (z u : Pair B.ι) :=
  if t then wdot B.w (B.errR b z) (B.errR b' u) else B.errE b b' z u

lemma quad_error_left (t b b' u) : Quad fun z => B.error t b b' z u := by
  cases t
  · exact B.quad_errE_left b b' u
  · exact (B.quad_errR b).map ((wdotBilin B.w).flip (B.errR b' u))

lemma quad_error_right (t b b' z) : Quad (B.error t b b' z) := by
  cases t
  · exact B.quad_errE_right b b' z
  · exact (B.quad_errR b').map (wdotBilin B.w (B.errR b z))

abbrev Cell (m : ℕ) :=
  Bool × Bool × Bool × QGrid.Index (Pair (Fin m)) × QGrid.Index (Pair (Fin m))

variable {m : ℕ}

/-- Finite-grid loss. -/
def loss (F : Frame B.ι m) : ℝ :=
  ∑ i : Cell m, |B.error i.1 i.2.1 i.2.2.1
    (run F (QGrid.point _ i.2.2.2.1)) (run F (QGrid.point _ i.2.2.2.2))|

lemma loss_nonneg (F : Frame B.ι m) : 0 ≤ B.loss F :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma error_bound (F : Frame B.ι m) (t b b') (s u : Pair (Fin m)) :
    |B.error t b b' (run F s) (run F u)| ≤ fees s * fees u * B.loss F := by
  rw [mul_assoc]
  apply ((B.quad_error_left t b b' (run F u)).comp (run F)).abs_le
  intro i
  apply ((B.quad_error_right t b b' _).comp (run F)).abs_le
  intro j
  unfold loss
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ ((t, b, b', i, j) : Cell m)))
  · exact le_refl _
  · exact fun _ _ => abs_nonneg _

@[fun_prop] lemma slow_error {X : Type*} [PseudoMetricSpace X] {z u : X → Pair B.ι}
    (t b b') (hz : Slow z) (hu : Slow u) :
    Slow fun x => B.error t b b' (z x) (u x) := by
  cases t
  · exact B.slow_errE b b' hz hu
  · exact slow_wdot (Slow.const _) ((B.slow_errR b).comp hz) ((B.slow_errR b').comp hu)

@[fun_prop] lemma slow_loss : Slow (B.loss (m := m)) := by
  unfold loss
  fun_prop

def expMiss (t b b' : Bool) (s u : Pair (Fin m)) :=
  av (cols B.ι m) fun F => |B.error t b b' (run F s) (run F u)|

lemma expMiss_diag (b) (s : Pair (Fin m)) :
    B.expMiss true b b s s = av (cols B.ι m) (fun F =>
      wnorm B.w (B.errR b (run F s)) ^ 2) :=
  av_congr fun _ => (abs_of_nonneg (wdot_self_nonneg B.w_nonneg _)).trans
    (wnorm_sq B.w_nonneg _).symm

lemma expMiss_est (t b b') (s u : Pair (Fin m)) :
    0 ≤ B.expMiss t b b' s u ∧
    B.expMiss t b b' s u ≤ fees s * fees u * av (cols B.ι m) B.loss := by
  unfold expMiss
  rw [← av_const_mul]
  exact ⟨av_nonneg fun _ => abs_nonneg _, av_mono fun F => B.error_bound F ..⟩

lemma expMiss_cross (b b') (s u : Pair (Fin m)) :
    B.expMiss true b b' s u ≤
      B.expMiss true b b s s + B.expMiss true b' b' u u := by
  rw [expMiss_diag, expMiss_diag, ← av_add, expMiss]
  have aux (x y : ℝ) : x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  exact av_mono fun _ => (abs_wdot_le B.w_nonneg _ _).trans (aux _ _)

lemma av_loss :
    av (cols B.ι m) B.loss = ∑ i : Cell m, B.expMiss i.1 i.2.1 i.2.2.1
      (QGrid.point _ i.2.2.2.1) (QGrid.point _ i.2.2.2.2) :=
  av_sum ..

end Bench

def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tol_pos (n) : 0 < tol n := by unfold tol; positivity

lemma tol_anti : Antitone tol :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

lemma tendsto_tol : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def denom (k : ℕ) := (8 * (k : ℝ)) ^ (2*k)

lemma denom_pos (k) : 0 < denom k := by
  unfold denom
  cases k
  · simp
  · positivity

namespace Bench

variable (B : Bench)

/-- Loss bounds at sizes through n. -/
def Pass (n : ℕ) : Prop :=
  ∀ m ≤ n, av (cols B.ι m) B.loss ≤ tol n

structure Ready (s : B.State) (n : ℕ) : Prop where
  pass : B.Pass n
  slope : B.slope s ≤ tol n

def penalty (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n+2), B.moment k / denom k

def score (s : B.State) (b : ℝ) (n : ℕ) : ℝ :=
  b * B.gain s - B.residue s - B.penalty n

lemma penalty_term_nonneg (k) : 0 ≤ B.moment k / denom k :=
  div_nonneg (B.moment_nonneg _) (denom_pos _).le

lemma penalty_nonneg (n) : 0 ≤ B.penalty n :=
  Finset.sum_nonneg fun _ _ => B.penalty_term_nonneg _

lemma penalty_mono : Monotone B.penalty := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.add_le_add_right h _))
    (fun _ _ _ => B.penalty_term_nonneg _)

lemma moment_le_penalty {n k} (hk : 1 ≤ k) (hn : k ≤ n+2) :
    B.moment k ≤ B.penalty n * denom k :=
  (div_le_iff₀ (denom_pos _)).mp (Finset.single_le_sum
    (f := fun k => B.moment k / denom k) (fun _ _ => B.penalty_term_nonneg _)
    (Finset.mem_Icc.mpr ⟨hk, hn⟩))

lemma coercive (n) (r : ℝ) :
    2 * r * B.energy ≤ B.penalty n + r ^ 2 * denom 2 := by
  have h := B.energy_sq_le.trans (B.moment_le_penalty (by decide) (Nat.le_add_left _ n))
  cash only [h, denom_pos 2, sq_nonneg (B.energy - r * denom 2)]

lemma score_anti (s : B.State) (b) : Antitone (B.score s b) :=
  fun _ _ h => sub_le_sub_left (B.penalty_mono h) _

variable {B} {s : B.State} {m n : ℕ}

lemma Pass.of_le (hm : B.Pass m) (h : n ≤ m) : B.Pass n :=
  fun _ hl => (hm _ (hl.trans h)).trans (tol_anti h)

lemma Ready.of_le (hm : B.Ready s m) (h : n ≤ m) : B.Ready s n :=
  ⟨hm.pass.of_le h, hm.slope.trans (tol_anti h)⟩

end Bench

/-- Uniform improvement: from sufficiently high level and positive score,
if residue is at least d, we can reparameterize and find a new state gaining
a definite fraction of d in score (at a prescribed lower level).
The false-block parameter is kept fixed. -/
def Progress (κ b d : ℝ) : Prop :=
  ∀ n : ℕ, ∃ N ≥ n, ∀ (B : Bench) (s : B.State), B.κ false = κ →
    B.Ready s N → 1 ≤ B.score s b N → d ≤ B.residue s →
      ∃ (A : Setup B.ι) (t : B.State),
        (B.pull A.change).Ready t n ∧
        B.score s b N + d/16 ≤ (B.pull A.change).score t b n

variable {B : ℕ → Bench}

lemma Approx.pass (h : Approx B) (n : ℕ) :
    ∀ᶠ j in atTop, (B j).Pass n := by
  refine (eventually_all_finite (Set.finite_Iic n)).mpr fun m _ => ?_
  have diag (b s) : Tendsto (fun j => (B j).expMiss (m := m) true b b s s) atTop (𝓝 0) := by
    simp_rw [Bench.expMiss_diag]
    exact h.errR b m s
  have all (t b b' s u) :
      Tendsto (fun j => (B j).expMiss (m := m) t b b' s u) atTop (𝓝 0) := by
    cases t
    · exact h.errE b b' m s u
    · exact squeeze_zero (fun j => ((B j).expMiss_est ..).1)
        (fun j => (B j).expMiss_cross ..) (by simpa using (diag b s).add (diag b' u))
  have lim : Tendsto (fun j => av (cols (B j).ι m) (B j).loss) atTop (𝓝 0) := by
    simp_rw [Bench.av_loss]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Bench.Cell m)))]
    exact tendsto_finsetSum _ fun _ _ => all ..
  exact lim.eventually (eventually_le_nhds (tol_pos _))

lemma approx_of_pass (h : ∀ n, (B n).Pass n) : Approx B := by
  have all (t b b' m s u) :
      Tendsto (fun n => (B n).expMiss (m := m) t b b' s u) atTop (𝓝 0) := by
    have lim := tendsto_tol.const_mul (fees s * fees u)
    rw [mul_zero] at lim
    refine squeeze_zero' (.of_forall fun n => ((B n).expMiss_est ..).1) ?_ lim
    exact (eventually_ge_atTop m).mono fun n hn => ((B n).expMiss_est ..).2.trans
      (mul_le_mul_of_nonneg_left (h n m hn) (mul_nonneg (fees_nonneg _) (fees_nonneg _)))
  exact ⟨fun b m s => by simpa only [Bench.expMiss_diag] using all true b b m s s,
    fun b b' m s u => all false b b' m s u⟩

lemma steady_of_ready (s : ∀ n, (B n).State) (h : Parameters B)
    (e : ∃ C, ∀ n, (B n).energy ≤ C) (H : ∀ n, (B n).Ready (s n) n) :
    Steady B s :=
  ⟨h, approx_of_pass fun n => (H n).pass, e.imp fun _ => Eventually.of_forall,
    squeeze_zero (fun _ => HeckeWeil.AR.size_nonneg _) (fun n => (H n).slope) tendsto_tol⟩

lemma uniform_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ B : Bench, B.Pass n → ∀ v,
      -ε * wnorm B.w v ≤ B.toStudio.D (B.p v) B.K := by
  by_contra! hc
  choose A ha bad using hc
  have approx := approx_of_pass ha
  obtain ⟨j, hj⟩ := (eventually_all.mpr fun b =>
    (approx.errR_base b).eventually (eventually_le_nhds
      (show 0 < (ε/2)^2 by positivity))).exists
  obtain ⟨v, hv⟩ := bad j
  have := (A j).lower_K_est hj v
  rw [Real.sqrt_sq (by positivity : 0 ≤ ε/2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
  exact hv.not_ge this

lemma Progress.iterate {κ b d U : ℝ} (hp : Progress κ b d) (hd : 0 < d)
    (hu : ∀ (B : Bench) s n, B.score s b n ≤ U) (n : ℕ) :
    ∃ N, ∀ (B : Bench) (s : B.State), B.κ false = κ →
      B.Ready s N → 1 ≤ B.score s b N →
      ∃ (A : Setup B.ι) (t : B.State),
        (B.pull A.change).Ready t n ∧
        1 ≤ (B.pull A.change).score t b n ∧
        (B.pull A.change).residue t ≤ d := by
  let Result (B : Bench) := ∃ (A : Setup B.ι) (t : B.State),
    (B.pull A.change).Ready t n ∧
    1 ≤ (B.pull A.change).score t b n ∧
    (B.pull A.change).residue t ≤ d
  suffices ∀ j : ℕ, ∃ N ≥ n, ∀ (B : Bench) (s : B.State), B.κ false = κ →
      B.Ready s N → 1 ≤ B.score s b N →
      U < B.score s b N + j * (d/16) → Result B by
    obtain ⟨j, hj⟩ := exists_nat_ge (U / (d/16))
    obtain ⟨N, _, hN⟩ := this j
    exact ⟨N, fun B s hk hr hs => hN B s hk hr hs (by cash only [hj, hd, hs])⟩
  intro j
  induction j with
  | zero =>
    exact ⟨n, le_rfl, fun B s _ _ _ h => ((hu B s n).not_gt (by simpa using h)).elim⟩
  | succ j ih =>
    obtain ⟨M, hm, hind⟩ := ih
    obtain ⟨N, hn, hN⟩ := hp M
    refine ⟨N, hm.trans hn, fun B s hk hr hs h => ?_⟩
    rcases le_total (B.residue s) d with hl | hl
    · exact ⟨Setup.id B.ι, s, hr.of_le (hm.trans hn),
        hs.trans (B.score_anti s b (hm.trans hn)), hl⟩
    obtain ⟨A, t, ht, hi⟩ := hN B s hk hr hs hl
    obtain ⟨D, u, hu⟩ := hind (B.pull A.change) t hk ht (by cash only [hd, hs, hi])
      (by rw [Nat.cast_succ] at h; cash only [h, hi])
    exact ⟨A.comp D.change, u, hu⟩

end OAI.NumberTheory.BSD.GFrame

/-!
## Compression

A frame of m columns defines a change of inputs (`shrink`) to a problem
with m-dimensional Gaussian halves. A matrix A defines a charge C(A) via
these columns. We use the charge C(I) of the identity in selection.
-/

namespace OAI.NumberTheory.BSD.GFrame

variable {ι : Type*} {m : ℕ}

/-- A good event is cheap to impose: at high level (for fixed false-block
parameter κ and energy bound H) its complement is covered by a cost
function of small average. -/
def Cheap (κ H : ℝ) (m : ℕ) (P : (B : Bench) → B.State → Frame B.ι m → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ (B : Bench) (s : B.State), B.κ false = κ → B.energy ≤ H →
    B.Ready s n →
    ∃ r : Frame B.ι m → ℝ, Slow r ∧ (∀ F, 0 ≤ r F) ∧ av (cols B.ι m) r ≤ ε ∧
      ∀ F, r F < 1 → P B s F

namespace Cheap

variable {κ H : ℝ} {P Q : (B : Bench) → B.State → Frame B.ι m → Prop}

lemma of_all (h : ∀ B s F, P B s F) : Cheap κ H m P :=
  fun _ he => ⟨0, fun _ _ _ _ _ => ⟨fun _ => 0, Slow.const _, fun _ => le_rfl,
    by rw [av_zero]; exact he.le, fun _ _ => h ..⟩⟩

lemma mono (hp : Cheap κ H m P) (h : ∀ B s F, P B s F → Q B s F) : Cheap κ H m Q := by
  intro ε he
  obtain ⟨n, hn⟩ := hp ε he
  refine ⟨n, fun B s hk he hr => ?_⟩
  obtain ⟨r, rs, rp, ra, rg⟩ := hn B s hk he hr
  exact ⟨r, rs, rp, ra, fun F ht => h B s F (rg F ht)⟩

lemma and (hp : Cheap κ H m P) (hq : Cheap κ H m Q) :
    Cheap κ H m (fun B s F => P B s F ∧ Q B s F) := by
  intro ε he
  obtain ⟨i, hi⟩ := hp _ (half_pos he)
  obtain ⟨j, hj⟩ := hq _ (half_pos he)
  refine ⟨max i j, fun B s hk he hr => ?_⟩
  obtain ⟨r, rs, rp, ra, rg⟩ := hi B s hk he (hr.of_le (le_max_left ..))
  obtain ⟨t, ts, tp, ta, tg⟩ := hj B s hk he (hr.of_le (le_max_right ..))
  refine ⟨fun F => r F + t F, rs.add ts, fun F => add_nonneg (rp F) (tp F), ?_, fun F h => ?_⟩
  · rw [av_add]
    exact (add_le_add ra ta).trans_eq (add_halves ε)
  · exact ⟨rg F (lt_of_le_of_lt (le_add_of_nonneg_right (tp F)) h),
      tg F (lt_of_le_of_lt (le_add_of_nonneg_left (rp F)) h)⟩

lemma all {J : Type*} [Finite J] {R : (B : Bench) → B.State → Frame B.ι m → J → Prop}
    (h : ∀ j, Cheap κ H m (fun B s F => R B s F j)) :
    Cheap κ H m (fun B s F => ∀ j, R B s F j) := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ S : Finset J, Cheap κ H m (fun B s F => ∀ j ∈ S, R B s F j) from
    (this .univ).mono fun _ _ _ hp j => hp j (Finset.mem_univ j)
  intro S
  induction S using Finset.induction with
  | empty => exact of_all fun _ _ _ j hj => (Finset.notMem_empty j hj).elim
  | @insert i _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h i).and ih

lemma bound {r : (B : Bench) → B.State → Frame B.ι m → ℝ} {δ : ℝ} (hd : 0 < δ)
    (rs : ∀ B s, Slow (r B s)) (rp : ∀ B s F, 0 ≤ r B s F)
    (ra : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ (B : Bench) (s : B.State), B.κ false = κ → B.energy ≤ H →
      B.Ready s n → av (cols B.ι m) (r B s) ≤ ε) :
    Cheap κ H m (fun B s F => r B s F ≤ δ) := by
  intro ε he
  obtain ⟨n, hn⟩ := ra _ (mul_pos he hd)
  refine ⟨n, fun B s hk he hr => ⟨fun F => r B s F / δ, (rs B s).div_const _,
    fun _ => div_nonneg (rp ..) hd.le, ?_, fun _ h => ((div_lt_one hd).mp h).le⟩⟩
  rw [av_div_const]
  exact (div_le_iff₀ hd).mpr (hn B s hk he hr)

lemma select (hp : Cheap κ H m P) {U δ : ℝ} (hu : 0 < U) (hd : 0 < δ) :
    ∃ n, ∀ (B : Bench) (s : B.State), B.κ false = κ → B.energy ≤ H →
      B.Ready s n →
      ∀ (f : Frame B.ι m → ℝ), Slow f → (∀ F, f F ≤ U) → δ < av (cols B.ι m) f →
      ∃ F, P B s F ∧ av (cols B.ι m) f - δ ≤ f F := by
  obtain ⟨n, hn⟩ := hp _ (div_pos hd hu)
  refine ⟨n, fun B s hk he hr f fs fu fa => ?_⟩
  obtain ⟨r, rs, rp, ra, rg⟩ := hn B s hk he hr
  obtain ⟨F, hF⟩ := exists_av_le (cols B.ι m) (fun F => f F - r F * U)
    (fs.sub (rs.mul (Slow.const _)))
  rw [av_sub, av_mul_const] at hF
  have e := (sub_le_sub_left ((le_div_iff₀ hu).mp ra) _).trans hF
  have h := (sub_pos.mp ((sub_pos.mpr fa).trans_le e)).trans_le (fu F)
  exact ⟨F, rg F ((mul_lt_iff_lt_one_left hu).mp h),
    e.trans (sub_le_self _ (mul_nonneg (rp F) hu.le))⟩

end Cheap

def shrinkLin (f : Fin m → ι → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun s := ∑ i, s i • f i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

def shrink (F : Frame ι m) : Change ι (Fin m) where
  x := (√(m : ℝ))⁻¹ • shrinkLin (fun i => (F i).1)
  y := (√(m : ℝ))⁻¹ • shrinkLin (fun i => (F i).2)

lemma shrink_map (F : Frame ι m) (s) :
    (shrink F).map s = (√(m : ℝ))⁻¹ • run F s := rfl

namespace Bench

variable (B : Bench) (F : Frame B.ι m)

/-- Compressed bench. -/
abbrev compress : Bench := B.pull (shrink F)

lemma compress_c (s : Pair (Fin m)) :
    (B.compress F).c s = (m : ℝ)⁻¹ • B.c (run F s) := by
  change B.c ((shrink F).map s) = _
  rw [shrink_map, B.quad_c.map_smul, inv_pow,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)]

lemma compress_test (b) (s : Pair (Fin m)) :
    (B.compress F).test b s = (m : ℝ)⁻¹ • B.test b (run F s) := by
  change B.test b ((shrink F).map s) = _
  rw [shrink_map, (B.quad_test b).map_smul, inv_pow,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)]

lemma compress_trace (b) :
    (B.compress F).trace b = ((m : ℝ)⁻¹ / 2) •
      ((∑ i, B.test b (F i)) + ∑ i, B.test b ((F i).1, -(F i).2)) := by
  rw [(B.compress F).trace_eq_sum, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compress_test, compress_test]
  simp [stdPair, run_def, Pi.single_apply]
  have e := (B.quad_test b).parallelogram ((F i).1, 0) (0, (F i).2)
  simp at e
  rw [← smul_add, ← smul_add, e, ← smul_add, smul_smul, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma compress_error_bound (t b b') (s u : Pair (Fin m)) :
    |(B.compress F).error t b b' s u| ≤
      fees ((√(m : ℝ))⁻¹ • s) * fees ((√(m : ℝ))⁻¹ • u) * B.loss F := by
  change |B.error t b b' ((√(m : ℝ))⁻¹ • run F s) ((√(m : ℝ))⁻¹ • run F u)| ≤ _
  rw [← map_smul, ← map_smul]
  exact B.error_bound F ..

/-- Reconstruction cost for losses on a compressed bench. -/
def bill {l : ℕ} (G : Frame (Fin m) l) : ℝ :=
  ∑ i : Cell l, fees ((√(m : ℝ))⁻¹ • run G (QGrid.point _ i.2.2.2.1)) *
    fees ((√(m : ℝ))⁻¹ • run G (QGrid.point _ i.2.2.2.2))

lemma compress_loss_bound {l} (G : Frame (Fin m) l) :
    (B.compress F).loss G ≤ bill G * B.loss F := by
  rw [bill, Finset.sum_mul, loss]
  exact Finset.sum_le_sum fun _ _ => B.compress_error_bound F ..

/-- The comparison charges obtained linearly from matrices. -/
def C : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (B.Lane → ℝ) where
  toFun A := ∑ i, ∑ j, A i j • B.c ((F i).1, (F j).2)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

lemma C_apply (A) :
    B.C F A = ∑ i, ∑ j, A i j • B.c ((F i).1, (F j).2) := rfl

lemma C_one : B.C F 1 = ∑ i, B.c (F i) := by
  simp [C_apply, Matrix.one_apply]

lemma C_vecMulVec (x y) :
    B.C F (Matrix.vecMulVec x y) = B.c (run F (x, y)) := by
  simp only [C_apply, Matrix.vecMulVec_apply, run_def, c, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma compress_c_vecMulVec (x y : Fin m → ℝ) :
    (B.compress F).c (x, y) = (m : ℝ)⁻¹ • B.C F (Matrix.vecMulVec x y) :=
  (B.C_vecMulVec F x y).symm ▸ B.compress_c F (x, y)

@[fun_prop] lemma slow_bill {l} : Slow (bill (m := m) (l := l)) := by
  unfold bill fees
  fun_prop

end Bench

namespace Cheap
open Filter

variable {κ H : ℝ}

lemma loss {δ : ℝ} (hd : 0 < δ) :
    Cheap κ H m (fun B _ F => B.loss F ≤ δ) := by
  refine bound hd (fun B _ => B.slow_loss) (fun B _ F => B.loss_nonneg F) fun ε he => ?_
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop m).and
    (tendsto_tol.eventually (eventually_le_nhds he))).exists
  exact ⟨n, fun _ _ _ _ hr => (hr.pass m hn).trans h⟩

lemma pass (n : ℕ) :
    Cheap κ H m (fun B _ F => (B.compress F).Pass n) := by
  suffices Cheap κ H m (fun B _ F => ∀ i : Fin (n+1),
      av (cols (Fin m) i) (B.compress F).loss ≤ tol n) from
    this.mono fun _ _ _ h i hi => h ⟨i, Nat.lt_succ_iff.mpr hi⟩
  refine all fun i => ?_
  have h : 0 < max 1 (av (cols (Fin m) i) Bench.bill) := lt_max_of_lt_left zero_lt_one
  refine (loss (div_pos (tol_pos n) h)).mono fun B _ F hf => ?_
  refine le_trans ?_ ((le_div_iff₀' h).mp hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (B.loss_nonneg _))
  rw [← av_mul_const]
  exact av_mono (B.compress_loss_bound F) (B.compress F).slow_loss
    (Bench.slow_bill.mul (Slow.const _))

end Cheap

end OAI.NumberTheory.BSD.GFrame
