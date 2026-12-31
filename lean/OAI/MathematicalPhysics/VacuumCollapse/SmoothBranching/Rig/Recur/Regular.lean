module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeFaces

/-!
# Higher regularity in sequence recurrence (Nf)

Only the strong hypotheses need higher regularity in a fixed smoothness class.
We do not need differentiability of the solver on a sequence space.
Instead, use cubes ("fill" a cube of solutions by replacing the last vertex to
annul the mixed difference, then apply stability). Induction in cube dimension,
with losses in the exponential weight.

The label is a limit with fast-decaying errors, hence regular by interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur

set_option autoImplicit false
noncomputable section
open scoped RealArith

open Ultra Set Filter Topology Metric
open Hb (End)

/-! ## Filling the top vertex -/

variable {S : Scale} {K M γ : ℝ} {o : Ops} {I : Set ℤ} {k i : ℤ}

lemma stable_top (g : o.Good K S γ) (hI : I.OrdConnected) (hk : k ∈ I)
    {a} (ha : a ∈ Icc S.η S.σ) {s : Finset ℕ} {z : Cu Q} {q p : Cu Track}
    (h : OnCube s (o.Fits I k z q)) (hp : ExceptTop s (q = p))
    (h0 : ∀ i, cdif s (p i) = 0)
    {Z : ℝ} (hz : ‖cdif s z‖ ≤ Z)
    (hF : ∀ i ∈ I, i+1 ∈ I →
      ‖cdif s (o.F i (p i, (p (i+1)).2))‖ ≤ Z * w a k i)
    (hG : ∀ i ∈ I, Inner I i →
      ‖cdif s (o.G i (p (i-1), p i, (p (i+1)).2))‖ ≤ Z * w a k i)
    (hi : i ∈ I) : ‖cdif s (q i)‖ ≤ S.C * Z * w a k i := by
  have hd (j) : cdif s (q j) = vertex s q j - vertex s p j := by
    have hp' : ExceptTop s (q j = p j) := fun _ hv => congrFun (hp hv) j
    simpa only [h0, sub_zero, vertex] using hp'.cdif_sub
  rw [hd]
  have hs : o.Fits I k (vertex s z) (vertex s q) := @h ⟨s⟩ (Finset.Subset.refl _)
  refine (g.stability hI hk ha le_rfl ?_ ?_ ?_ _ hi).1
  · have e : (cdif s (q k)).1 = (cdif s z).1 := by
      rw [fst_cdif, fst_cdif]
      exact cdif_congr fun _ hv => (h hv).at_k
    rw [← Prod.fst_sub, ← hd, e]
    exact (norm_fst_le _).trans hz
  · intro j hj hj'
    have e : cdif s (o.du p j) = o.du (vertex s p) j :=
      hp.cdif_residual (f := fun x => o.du x j) (fun _ hv => (h hv).sol.du hj hj')
    rw [hs.sol.du hj hj', zero_sub, abs_neg, ← e]
    unfold Ops.du
    rw [cdif_sub, cdif_sub, ← fst_cdif, ← fst_cdif, h0, h0, sub_self, zero_sub, abs_neg]
    exact hF j hj hj'
  · intro j hj
    by_cases hm : Inner I j
    · have e : cdif s (o.dx I p j) = o.dx I (vertex s p) j :=
        hp.cdif_residual (f := fun x => o.dx I x j) (fun _ hv => (h hv).sol.dx hj hm)
      rw [hs.sol.dx hj hm, zero_sub, norm_neg, ← e]
      simp only [Ops.dx, ite_eq_left hm]
      rw [cdif_sub, ← snd_cdif, h0, Prod.snd_zero, zero_sub, norm_neg]
      exact hG j hj hm
    have e : (cdif s (q j)).2 = (cdif s z).2 := by
      rw [snd_cdif, snd_cdif]
      exact cdif_congr fun _ hv => (h hv).edge hj hm
    rw [o.dx_of_not_inner _ hm, o.dx_of_not_inner _ hm, ← Prod.snd_sub, ← hd, e]
    exact (norm_snd_le _).trans (hz.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hz)
      (w_one (S.rate_pos ha).le)))

lemma smooth_estimate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : n ≤ 4) {b : Box} (hd : b.dim ≤ n) (hb : b.axes.Nonempty)
    {f : E → F} (hc : ContDiff ℝ 4 f)
    (hm : ∀ x, ∀ j ∈ Icc 1 4, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    {x : Cu E} {D : ℝ} (hD : 1 ≤ D) (hx : b.osc x ≤ D) :
    ‖cdif b.axes (f x)‖ ≤ 4 * max 1 M * D^n * b.step b.axes := by
  have h4 := hd.trans hn
  refine (b.cdif_le_osc (Finset.Subset.refl _) hb _).trans
    (mul_le_mul_of_nonneg_right ?_ (b.step_nonneg _))
  have bd := b.osc_le_of_contDiffAt convex_univ (f := f) (x := x)
    (M := fun _ => max 1 M) (fun _ _ => hc.contDiffAt.of_le (by exact_mod_cast h4))
    (fun j hj hj' y _ => (hm y j ⟨hj, hj'.trans h4⟩).trans (le_max_right ..))
    (fun _ _ => mem_univ _)
  refine bd.trans ?_
  rw [mul_assoc]
  have hD0 : 0 < D := one_pos.trans_le hD
  refine (Finset.sum_le_card_nsmul _ _ (max 1 M * D^n) ?_).trans ?_
  · intro j hj
    have := b.osc_nonneg x
    refine (div_le_self (by positivity) (by exact_mod_cast j.factorial_pos)).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ this hx j).trans
      (pow_le_pow_right₀ hD ((Finset.mem_Icc.mp hj).2.trans hd))) (by positivity)
  · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)

/-! ## Rate budget: factorial growth per cube order -/

def rate (S : Scale) (n : ℕ) : ℝ := n.factorial * S.η

lemma rate_mem {n : ℕ} (hn : n ≤ 4) : rate S n ∈ Icc S.η S.σ := by
  have h : (n.factorial : ℝ) ≤ 24 := by exact_mod_cast Nat.factorial_le hn
  refine ⟨le_mul_of_one_le_left S.η0.le (by exact_mod_cast n.factorial_pos),
    (mul_le_mul_of_nonneg_right h S.η0.le).trans ?_⟩
  unfold Scale.η
  rarith [S.pos]

lemma w_pow (a : ℝ) (n : ℕ) (k i : ℤ) : w a k i ^ n = w (n*a) k i := by
  rw [w, w, mul_assoc, Real.exp_nat_mul]

lemma rate_step (n : ℕ) (k i : ℤ) :
    w (rate S n) k i ^ (n+1) = w (rate S (n+1)) k i := by
  rw [w_pow]
  unfold rate
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- The mixed difference estimate for a cube of solutions. -/
def Estimate (S : Scale) (M : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ {K γ} {o : Ops}, o.Good K S γ → o.High M →
  ∀ {I : Set ℤ} {k}, I.OrdConnected → k ∈ I →
  ∀ {b : Box}, b.dim ≤ n → b.axes.Nonempty →
  ∀ {D}, 1 ≤ D → ∀ {z : Cu Q} {q : Cu Track}, b.osc z ≤ D →
    b.At (o.Fits I k z q) →
    ∀ i ∈ I, ‖cdif b.axes (q i)‖ ≤
      A * D^n.factorial * w (rate S n) k i * b.step b.axes

variable {b : Box} {n : ℕ} {A D : ℝ} {z : Cu Q} {q : Cu Track}

lemma Estimate.face (he : Estimate S M n A)
    (g : o.Good K S γ) (hg : o.High M) (hI : I.OrdConnected) (hk : k ∈ I)
    (hD : 1 ≤ D) (hz : b.osc z ≤ D) (h : b.At (o.Fits I k z q))
    {t} (ht : t ⊆ b.axes) (ht' : t.Nonempty) (hd : t.card ≤ n) (hi : i ∈ I) :
    ‖cdif t (q i)‖ ≤ A * D^n.factorial * w (rate S n) k i * b.step t :=
  he g hg hI hk (b := b.withAxes t) hd ht' hD
    ((b.osc_withAxes_le ht z).trans hz) (OnCube.subset h ht) i hi

lemma small_dim (hd : b.dim ≤ 4) : (2:ℝ)^b.dim ≤ 16 := by
  rw [show (16:ℝ) = 2^4 by norm_num]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd

lemma estimate_step (hn : n+1 ≤ 4) (he : Estimate S M n A) (hA : 1 ≤ A) :
    ∃ B ≥ 1, Estimate S M (n+1) B := by
  let B := 4 * max 1 M * (100 * A)^(n+1)
  have hA0 := one_pos.trans_le hA
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
    (one_le_pow₀ (by rarith [hA]))
  refine ⟨S.C * B, one_le_mul_of_one_le_of_one_le S.C1 hB, ?_⟩
  intro K γ o g hg I k hI hk b hd hb D hD z q hz h i hi
  let T := A * D^n.factorial
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)
  have hT0 := one_pos.trans_le hT
  let p : Cu Track := cfill b.axes q
  have hp : ExceptTop b.axes (q = p) := exceptTop_cfill ..
  have h0 j : cdif b.axes (p j) = 0 := by rw [← cdif_apply, cdif_cfill]; rfl
  let R j := T * w (rate S n) k j
  have hr : rate S n ∈ Icc S.η S.σ := rate_mem (by omega)
  have hR j : 1 ≤ R j := one_le_mul_of_one_le_of_one_le hT (w_one (S.rate_pos hr).le)
  have osc j (hj : j ∈ I) : b.osc (p j) ≤ 16 * R j := by
    have hR0 := zero_le_one.trans (hR j)
    refine (b.osc_le hR0 ?_).trans
      (mul_le_mul_of_nonneg_right (small_dim (hd.trans hn)) hR0)
    intro t ht ht'
    rcases eq_or_lt_of_le (show t ≤ b.axes from ht) with rfl | hs
    · rw [h0, norm_zero]
      exact mul_nonneg hR0 (b.step_nonneg _)
    have heq : cdif t (q j) = cdif t (p j) :=
      cdif_congr fun _ hv => congrFun (hp.subset hs hv) _
    rw [← heq]
    exact he.face g hg hI hk hD hz h ht ht'
      (Nat.lt_succ_iff.mp ((Finset.card_lt_card hs).trans_le hd)) hj
  have edge j (hj : j ∈ I) (hj' : j+1 ∈ I) :
      b.osc (p j, (p (j+1)).2) ≤ 48 * R j := by
    have hneighbor : R (j+1) ≤ R j * 2 := by
      unfold R
      rw [mul_assoc T]
      exact mul_le_mul_of_nonneg_left (Scale.w_add hr) hT0.le
    refine (b.osc_prodMk_le ..).trans ((add_le_add (osc j hj)
      ((b.osc_snd_le _).trans (osc _ hj'))).trans ?_)
    rarith [hneighbor]
  let Z := B * D^(n+1).factorial * b.step b.axes
  have budget j :
      4 * max 1 M * (100 * R j)^(n+1) * b.step b.axes =
        Z * w (rate S (n+1)) k j := by
    unfold R T Z B
    rw [Nat.factorial_succ, Nat.mul_comm (n+1), pow_mul]
    simp only [mul_pow, rate_step]
    ring
  have room j : 1 ≤ 100 * R j := by rarith [hR j]
  refine (stable_top g hI hk (rate_mem hn) h hp h0 (Z := Z) ?_ ?_ ?_ hi).trans_eq ?_
  · refine (b.cdif_le_osc (Finset.Subset.refl _) hb z).trans
      (mul_le_mul_of_nonneg_right (hz.trans ?_) (b.step_nonneg _))
    exact (le_self_pow₀ hD (Nat.factorial_pos _).ne').trans
      (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hD)) hB)
  · intro j hj hj'
    refine (smooth_estimate hn hd hb (hg.F_cd j) (hg.F_bd j) (room j) ?_).trans_eq (budget j)
    exact (edge j hj hj').trans (by rarith [hR j])
  · intro j hj hm
    refine (smooth_estimate hn hd hb (hg.G_cd j) (hg.G_bd j) (room j) ?_).trans_eq (budget j)
    have hneighbor : R (j-1) ≤ R j * 2 := by
      unfold R
      rw [mul_assoc T]
      exact mul_le_mul_of_nonneg_left (Scale.w_sub hr) hT0.le
    exact (b.osc_prodMk_le ..).trans ((add_le_add (osc _ hm.1)
      (edge j hj hm.2)).trans (by rarith [hneighbor, hR j]))
  · unfold Z
    ring

lemma estimate_exists (S M) (hn : n ≤ 4) : ∃ A ≥ 1, Estimate S M n A := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro K γ o g hg I k hI hk b hd hb
    exact False.elim ((not_lt_of_ge hd) (Finset.card_pos.mpr hb))
  | succ n ih =>
    obtain ⟨A,hA,he⟩ := ih (by omega)
    exact estimate_step hn he hA

/-! ## Affine difference bounds with no value bound -/

section Local
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Tested (D : ℝ) (f : E → F) : Prop :=
  ∀ b : Box, b.dim ≤ 4 → b.axes.Nonempty → ∀ x : Cu E, b.Aff 1 x →
    ‖cdif b.axes (f x)‖ ≤ D * b.step b.axes

namespace Tested
variable {f : E → F} {x : E}

lemma ball (h : Tested D f) (hA : ‖f x‖ ≤ A) :
    AxBound 4 (ball x 1) 1 1 (fun j => if j = 0 then A+D else D) f := by
  have hv y (hy : y ∈ Metric.ball x 1) : ‖f y - f x‖ ≤ D := by
    rw [mem_ball, dist_eq_norm] at hy
    have b := h (Box.unit {0}) (by decide) (Finset.singleton_nonempty _)
      (affCu x fun _ => y-x) ⟨_,_, fun _ _ => by simpa [Box.unit] using hy.le,
        fun _ _ => rfl⟩
    simpa [Box.unit, cdif_singleton, vertex, affCu] using b
  intro b hd _ z hz hball
  dsimp only
  split_ifs with he
  · rw [Finset.card_eq_zero.mp he]
    simpa [vertex] using (norm_le_norm_add_norm_sub (f x) (f (vertex ∅ z))).trans
      (add_le_add hA (by rw [norm_sub_rev]; exact hv _ (hball.vertex (Finset.empty_subset _))))
  · exact h b hd (Finset.card_pos.mp (Nat.pos_of_ne_zero he)) z hz

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]

lemma cd (h : Tested D f) : ContDiff ℝ 3 f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (h.ball (x := x) le_rfl).cdAt one_pos one_pos isOpen_ball
    (by decide : 3 < 4) (mem_ball_self one_pos)

lemma jet (h : Tested D f) (x) {j : ℕ} (hj : j ∈ Icc 1 3) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
  simpa [Nat.ne_of_gt hj.1] using
    ((h.ball (x := x) le_rfl).iter_open one_pos one_pos isOpen_ball
      (Nat.lt_succ_of_le hj.2)).norm_le zero_le_one (mem_ball_self one_pos)

lemma tends {ι : Type} {l : Filter ι} [l.NeBot] [ProperSpace E] {g : ι → E → F}
    (h : ∀ᶠ i in l, Tested D (g i))
    (t : ∀ y, Tendsto (fun i => g i y) l (𝓝 (f y))) (x) :
    TendsCAt 2 l g f x :=
  tendsCOn_of_axBound one_pos one_pos isOpen_ball
    ((h.and ((t x).norm.eventually (ge_mem_nhds (lt_add_one _)))).mono
      fun _ a => a.1.ball a.2)
    (fun y _ => t y) (by decide : 2 < 4) x (mem_ball_self one_pos)

end Tested
end Local

namespace Estimate

variable (he : Estimate S M 4 A)
    (g : o.Good K S γ) (hg : o.High M) {s : End}

def base (A : ℝ) := A * 4^Nat.factorial 4

lemma one_base (hA : 1 ≤ A) : 1 ≤ base A :=
  one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))

lemma affine {E : Type} [NormedAddCommGroup E] (hd : b.dim ≤ 4) {x : Cu E}
    (hx : b.Aff 1 x) : b.osc x ≤ 4 := by
  refine hx.osc_le.trans ?_
  rw [mul_one]
  exact_mod_cast hd

include he g hg

lemma center (k i) : Tested (base A * w (rate S 4) k i) (o.center k i) := by
  intro b hd hb x hx
  have hz : b.osc (x, (0 : V 2)) ≤ 4 := (b.osc_prodMk_le ..).trans (by
    rw [b.osc_const, add_zero]; exact affine hd hx)
  exact he g hg ordConnected_univ (mem_univ k) hd hb (by norm_num : (1:ℝ) ≤ 4)
    hz (fun _ _ => g.center_fits k (x,0)) i (mem_univ _)

lemma half (hi : i ∈ tail s k) :
    Tested (base A * w (rate S 4) k i) (o.half s k i) :=
  fun _ hd hb x hx => he g hg (Ops.ord_tail ..) (mem_tail ..) hd hb
    (by norm_num : (1:ℝ) ≤ 4) (affine hd hx)
    (fun _ _ => g.half_fits s k x) i hi

def total (A : ℝ) := A * (16 * base A)^Nat.factorial 4

omit he g hg in
lemma one_total (hA : 1 ≤ A) : 1 ≤ total A := one_le_mul_of_one_le_of_one_le hA
  (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_base hA)))

omit he g hg in
lemma slow (hA : 1 ≤ A) (k i) :
    A * (16 * (base A * w (rate S 4) k i))^Nat.factorial 4 * w (rate S 4) i k ≤
      total A * w (S.σ / 32) k i := by
  rw [← mul_assoc 16, mul_pow, w_pow, w_comm _ i, ← mul_assoc A]
  change total A * _ * _ ≤ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_total hA))
  simp only [w, ← Real.exp_add, ← add_mul]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  unfold rate Scale.η
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]
  rarith [S.pos]

lemma labelAt (hA : 1 ≤ A) (hi : i ∈ tail s k) :
    Tested (total A * w (S.σ / 32) k i) (o.labelAt s k i) := by
  intro b hd hb x hx
  let D := base A * w (rate S 4) k i
  have hr : rate S 4 ∈ Icc S.η S.σ := rate_mem le_rfl
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_base hA)
    (w_one (S.rate_pos hr).le)
  have hD0 := zero_le_one.trans hD
  have hz : b.osc (o.half s k i x) ≤ 16 * D := by
    refine (b.osc_le hD0 ?_).trans (mul_le_mul_of_nonneg_right (small_dim hd) hD0)
    intro t ht ht'
    exact he.face g hg (Ops.ord_tail ..) (mem_tail ..)
      (by norm_num : (1:ℝ) ≤ 4) (affine hd hx)
      (fun _ _ => g.half_fits s k x) ht ht' ((Finset.card_le_card ht).trans hd) hi
  unfold Ops.labelAt
  rw [← fst_cdif]
  refine (norm_fst_le _).trans ?_
  exact (he g hg ordConnected_univ (mem_univ i) hd hb
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 16) hD)
    hz (fun _ _ => g.center_fits i (o.half s k i x)) k (mem_univ _)).trans
      (mul_le_mul_of_nonneg_right (slow hA k i) (b.step_nonneg _))

end Estimate

/-! ## The label by interpolation -/

lemma interp_cost {t X Y : ℝ} (ht : t ∈ Ioc 0 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {j : ℕ} (hj : j ≤ 2) :
    X * t^5 / (t^2)^j + (Y * t⁻¹) * (j * t^2) ≤ (X + Y*2) * t := by
  rw [add_mul]
  refine add_le_add ((div_le_iff₀ (pow_pos (pow_pos ht.1 _) _)).mpr ?_) ?_
  · rw [mul_assoc X t, ← pow_mul, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 (by omega)) hx
  · have he := inv_mul_cancel₀ ht.1.ne'
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have h : t⁻¹ * t^2 = t := by rw [sq, ← mul_assoc, he, one_mul]
    rw [mul_assoc Y, mul_left_comm (t⁻¹), h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' hy) ht.1.le

namespace Estimate

def fee (S : Scale) (K A R : ℝ) :=
  S.C^2 * (R + 3 + K) + 3 * total A * 2

def phase (S : Scale) (n : ℕ) := Real.exp (-(S.σ / 32) * n)

variable (he : Estimate S M 4 A) (hA : 1 ≤ A) (g : o.Good K S γ) (hg : o.High M)
    (s : End) (k : ℤ) {R : ℝ} {x : Q}

def L (o : Ops) (s : End) (k : ℤ) (n : ℕ) := o.labelAt s k (nth s k n)

lemma phase_small (S : Scale) (n : ℕ) : phase S n ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by rarith [S.pos]) (Nat.cast_nonneg _))⟩

lemma phase_fast (S : Scale) (n : ℕ) :
    Real.exp ((S.η - S.σ)*n) ≤ phase S n ^ 5 := by
  rw [phase, ← Real.exp_nat_mul, ← mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by norm_num; unfold Scale.η; rarith [S.pos]) (Nat.cast_nonneg _))

lemma fee_nonneg (hK : 0 ≤ K) (hA' : 1 ≤ A) (hR : 0 ≤ R) :
    0 ≤ fee S K A R := by
  have h := zero_le_one.trans (one_total hA')
  unfold fee; positivity

include he hA g hg

lemma L_tested (n : ℕ) : Tested (total A * (phase S n)⁻¹) (L o s k n) := by
  have hw : w (S.σ / 32) k (nth s k n) = (phase S n)⁻¹ := by
    rw [w, steps_nth, phase, neg_mul, Real.exp_neg, inv_inv]
  rw [← hw]
  exact he.labelAt g hg hA (nth_mem_tail ..)

lemma L_delta (n : ℕ) (hx : ‖x.2‖ ≤ R) :
    AxBound 2 (ball x 1) 1 1 (fun _ => fee S K A R * phase S n)
      (L o s k (n+1) - L o s k n) := by
  have h₁ := he.L_tested hA g hg s k (n+1)
  have h₀ := he.L_tested hA g hg s k n
  let t := phase S n
  have ht : t ∈ Ioc 0 1 := phase_small ..
  have ht2 := pow_pos ht.1 2
  have hK := g.K0
  have hT := zero_le_one.trans (one_total hA)
  have hR := (norm_nonneg _).trans hx
  have cd : ContDiff ℝ 3 (L o s k (n+1) - L o s k n) := h₁.cd.sub h₀.cd
  refine (axBound_of_contDiffOn (n := 2) (M := fun _ => fee S K A R * phase S n)
    (convex_ball ..) isOpen_ball.uniqueDiffOn
    ((cd.of_le (by decide)).contDiffOn) ?_ 1 1).mono_M (by simp)
  intro j hj y hy
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hy]
  have hj3 : ((j+1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hj
  refine (interpolate_jet ht2 (fun _ _ => (cd.of_le hj3).contDiffAt)
    (A := S.C ^ 2 * (R + 3 + K) * t^5) (L := 3 * total A * t⁻¹) ?_ ?_).trans
      (interp_cost ht (by positivity) (by positivity) hj)
  · intro z hz
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    have hz2 : ‖z.2‖ ≤ R + 3 := by
      have hs : (j:ℝ) * t^2 ≤ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ ht.1.le ht.2)).trans (by exact_mod_cast hj)
      have hd : dist z x ≤ 3 := (dist_triangle ..).trans
        ((add_le_add ((mem_closedBall.mp hz).trans hs) (mem_ball.mp hy).le).trans_eq
          (by norm_num))
      rw [dist_comm, dist_eq_norm] at hd
      exact (norm_le_norm_add_norm_sub ..).trans
        (add_le_add hx ((norm_snd_le _).trans hd))
    refine (g.labelAt_cauchy _ _ _ (Nat.le_succ _)).trans ?_
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) g.one)
      (add_le_add_left hz2 _) (by positivity) (by positivity))
      (phase_fast ..) (Real.exp_pos _).le (by positivity)
  · intro z _
    have hj' : j+1 ∈ Icc 1 3 := ⟨by omega, Nat.succ_le_succ hj⟩
    rw [iteratedFDeriv_sub_apply (h₁.cd.contDiffAt.of_le hj3) (h₀.cd.contDiffAt.of_le hj3)]
    refine (norm_sub_le ..).trans ((add_le_add (h₁.jet _ hj') (h₀.jet _ hj')).trans ?_)
    have e : (phase S (n+1))⁻¹ ≤ t⁻¹ * 2 := by
      unfold t phase
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_inv]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.exp_pos _).le)
      rw [Real.exp_neg, inv_inv]
      exact S.exp_le (by rarith [S.pos])
    change _ + total A * t⁻¹ ≤ _
    rarith [hT * e]

def bill (S : Scale) (K A R : ℝ) := ∑' n, fee S K A R * phase S n

omit he hA hg in
lemma L_zero : L o s k 0 = Prod.fst := by
  have : nth s k 0 = k := by cases s <;> simp [nth]
  funext y
  rw [L, this, Ops.labelAt, g.half_self, g.center_self]

lemma diff (hx : ‖x.2‖ ≤ R) :
    AxBound 2 (ball x 1) 1 1 (fun _ => bill S K A R) (o.label s k - Prod.fst) := by
  let f n := fee S K A R * phase S n
  have hf n : 0 ≤ f n := mul_nonneg
    (fee_nonneg g.K0 hA ((norm_nonneg _).trans hx)) (phase_small ..).1.le
  have hs : Summable f := (Real.summable_exp_nat_mul_of_ge
    (show -(S.σ / 32) < 0 by rarith [S.pos])
    (fun _ => le_rfl)).mul_left _
  have b n : AxBound 2 (ball x 1) 1 1 (fun _ => ∑ i ∈ Finset.range n, f i)
      (L o s k n - Prod.fst) := by
    induction n with
    | zero =>
      rw [L_zero g, sub_self]
      intro c _ _ _ _ _
      simp
    | succ n ih =>
      have a := ih.plus (he.L_delta hA g hg s k n hx)
      rw [add_comm (_ - Prod.fst), sub_add_sub_cancel] at a
      simpa only [Finset.sum_range_succ] using a
  exact axBound_limit (.of_forall fun n => (b n).mono_M
    (fun _ _ => hs.sum_le_tsum _ (fun i _ => hf i)))
    (fun y _ => (g.labelAt_tendsto s k y).sub_const _)
def full (S : Scale) (K A : ℝ) (x : Q) (j : ℕ) :=
  bill S K A ‖x.2‖ + (if j = 0 then ‖x.1‖ + total A else total A)

lemma label (x : Q) :
    AxBound 2 (ball x 1) 1 1 (full S K A x) (o.label s k) := by
  have hz : Tested (total A) (Prod.fst : Q → ℝ) := by
    simpa [phase, L_zero g] using he.L_tested hA g hg s k 0
  have h := (he.diff hA g hg s k (x := x) le_rfl).plus
    ((hz.ball le_rfl).of_le (by decide))
  rw [sub_add_cancel] at h
  exact h

/-! ## Small coupling -/

lemma label_cd (x : Q) : ContDiffAt ℝ 1 (o.label s k) x :=
  (he.label hA g hg s k x).cdAt one_pos one_pos isOpen_ball
    (by decide : 1 < 2) (mem_ball_self one_pos)

lemma label_small (hx : ‖x.2‖ ≤ R) {t : ℝ} (ht : t ∈ Ioo 0 1) (hγ : γ ≤ t^2) :
    ‖fderiv ℝ (o.label s k) x - ContinuousLinearMap.fst ℝ ℝ (V 2)‖ ≤
      (4*S.C * (R + 1 + K) + max 0 (bill S K A R)) * t := by
  have hval y (hy : y ∈ closedBall x (((1 : ℕ) : ℝ) * t)) :
      ‖(o.label s k - Prod.fst : Q → ℝ) y‖ ≤ t^2 * (4*S.C * (R + 1 + K)) := by
    have hy' : ‖y.2‖ ≤ R+1 := by
      rw [mem_closedBall, Nat.cast_one, one_mul, dist_comm, dist_eq_norm] at hy
      exact (norm_le_norm_add_norm_sub ..).trans (add_le_add hx
        ((norm_snd_le _).trans (hy.trans ht.2.le)))
    have hK := g.K0
    have hC := S.C0
    refine (g.core.label_bound g.nonneg (by positivity) s k y).trans ?_
    rw [mul_assoc γ]
    gcongr
  have h := (he.diff hA g hg s k hx).interpolate one_pos one_pos isOpen_ball
    (by decide : 1 < 2) ht.1 (closedBall_subset_ball (by simpa using ht.2)) hval
  rw [norm_iteratedFDeriv_one, fderiv_sub ((he.label_cd hA g hg s k x).differentiableAt one_ne_zero)
    differentiableAt_fst, fderiv_fst] at h
  simp only [one_pow, div_one, pow_one, Nat.cast_one, one_mul] at h
  rw [sq, mul_assoc t, mul_div_cancel_left₀ _ ht.1.ne'] at h
  rarith [h]

end Estimate

/-! ## Assembly -/
lemma tested_family {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {l : Filter ι}
    {f : ι → E → F} {f₀ : E → F} {D : ℝ}
    (h : Tested D f₀) (hf : ∀ᶠ i in l, Tested D (f i))
    (t : ∀ y, Tendsto (fun i => f i y) l (𝓝 (f₀ y))) (x) :
    TendsCAt 2 l f f₀ x := by
  rcases l.eq_or_neBot with rfl|hne
  · exact ⟨(h.cd.of_le (by decide)).contDiffAt, by simp, by simp⟩
  exact Tested.tends hf t x

lemma converges {ι : Type} {l : Filter ι} {O : ι → Ops}
    (h : Ops.Varies l O o K S γ) (hg : o.High M) (hi : ∀ᶠ j in l, (O j).High M) :
    Ops.Converges l O o := by
  obtain ⟨A,hA,he⟩ := estimate_exists S M (le_refl 4)
  refine ⟨fun k i => tested_family (he.center h.good hg k i)
      ((h.ev.and hi).mono fun _ hj => he.center hj.1 hj.2 k i)
      (fun _ => h.center k i tendsto_const_nhds),
    fun hm => tested_family (he.half h.good hg hm)
      ((h.ev.and hi).mono fun _ hj => he.half hj.1 hj.2 hm)
      (fun _ => h.half hm tendsto_const_nhds),
    fun s k p => ?_⟩
  rcases l.eq_or_neBot with rfl|hne
  · exact ⟨he.label_cd hA h.good hg s k p, by simp, by simp⟩
  exact tendsCOn_of_axBound one_pos one_pos isOpen_ball ((h.ev.and hi).mono fun _ hj =>
    he.label hA hj.1 hj.2 s k p) (fun _ _ => h.label s k tendsto_const_nhds)
    (by decide : 1 < 2) p (mem_ball_self one_pos)

lemma small_t (D : ℝ) {η : ℝ} (hη : 0 < η) : ∃ t ∈ Ioo 0 1, D*t ≤ η := by
  have h : Tendsto (fun t => D*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.const_mul D
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and
    (h.eventually (ge_mem_nhds hη))).exists

lemma makeLaw (hK : 1 ≤ K) (hL : 8*K ≤ S.L) : Law K S.δ (4*S.C) S.σ where
  core h := (h.good hK hL).core
  reg M := by
    obtain ⟨A,hA,he⟩ := estimate_exists S M (le_refl 4)
    refine ⟨Estimate.base A * 4, fun h hg => ?_⟩
    have g := h.good hK hL
    have hn {k i} (hi : |i-k| ≤ 2) :
        Estimate.base A * w (rate S 4) k i ≤ Estimate.base A * 4 :=
      mul_le_mul_of_nonneg_left (Scale.w_two (rate_mem le_rfl) hi)
        (zero_le_one.trans (Estimate.one_base hA))
    exact ⟨fun k i => (he.center g hg k i).cd, fun hi => (he.half g hg hi).cd,
      fun s k => contDiff_iff_contDiffAt.mpr (he.label_cd hA g hg s k),
      fun hi t _ hj => ((he.center g hg _ _).jet t hj).trans (hn hi),
      fun hm hi p _ hj => ((he.half g hg hm).jet p hj).trans (hn hi)⟩
  label M R {η} hη := by
    obtain ⟨A,hA,he⟩ := estimate_exists S M (le_refl 4)
    obtain ⟨t, ht, hb⟩ := small_t (4 * S.C * (R + 1 + K) +
      max 0 (Estimate.bill S K A R)) hη
    exact ⟨t^2, pow_pos ht.1 _, fun h hg hγ s k _ hx =>
      (he.label_small hA (h.good hK hL) hg s k hx ht hγ).trans hb⟩
  converges h hg hi hF hG :=
    converges ⟨h.good hK hL, hi.mono (fun _ hj => hj.1.good hK hL), hF, hG⟩ hg
      (hi.mono fun _ hj => hj.2)

public theorem makeAPI : API where
  law {K} hK := by
    let S : Scale := ⟨8*K, Real.log 2, by rarith [hK],
      Real.log_pos (by norm_num), (Real.exp_log (by norm_num)).le⟩
    exact ⟨S.δ, S.δ0, 4*S.C, by rarith [S.C1], S.σ, S.pos, makeLaw hK le_rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Recur.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur
