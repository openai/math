module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Newton
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Metric Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

/-! ### Forward differences -/
section
open fwdDiff

variable {E : Type} [NormedAddCommGroup E]

/-- Forward difference of the displacement after a variable number of iterates
(relative to a fixed origin x). Definitional difference is in the number of iterates;
equivalently, iterated differences by composition in the spatial variable. -/
private def diffIter (f : E → E) (x : E) (j : ℕ) (y : E) : E :=
  Δ_[1]^[j] (fun n => f^[n] y - x) 0

private theorem diffIter_succ (f : E → E) (x : E) (j : ℕ) :
    diffIter f x (j+1) = fun y => diffIter f x j (f y) - diffIter f x j y := by
  funext y
  unfold diffIter
  rw [Function.iterate_succ_apply']
  exact congrArg (· - _) (fwdDiff_iter_comp_add 1 (fun n => f^[n] y - x) 1 j 0).symm

variable [NormedSpace ℝ E]

private theorem diffIter_formula (f : E → E) (x : E) (j : ℕ) :
    diffIter f x j x = ∑ i ∈ Finset.range (j+1),
      (((-1 : ℤ)^(j-i) * j.choose i : ℤ) : ℝ) • (f^[i] x - x) := by
  unfold diffIter
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [Int.cast_smul_eq_zsmul, smul_eq_mul, mul_one, zero_add]

private theorem iterate_formula (f : E → E) (x : E) (k : ℕ) :
    f^[k] x - x = ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) • diffIter f x j x := by
  simp only [Nat.cast_smul_eq_nsmul, diffIter, ← shift_eq_sum_fwdDiff_iter,
    smul_eq_mul, mul_one, zero_add]

variable {x : E} {f : E → E} {r d : ℝ}

/-- Use a radius loss h at every difference. -/
private theorem diffIter_bound {h q : ℝ} (hr : 0 < r)
    (hf : ABound r (fun y => f y - y) x d)
    (hd : d < h) (hn : 0 ≤ q) (hq : d ≤ (h - d) * q)
    (j : ℕ) :
    ABound (r - j*h) (diffIter f x j) x (q^j * r) := by
  have hd0 := hf.nonneg hr
  have hh := hd0.trans hd.le
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul]
    exact ABound.sub_center
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, diffIter_succ]
    set s := r - (j : ℝ) * h
    have hf' := hf.shrink (show s - h ≤ r by unfold s; est [hh])
    have hi : ABound (s-h) (fun y => y - x) x (s-h) := ABound.sub_center
    have hg := ih.comp_sub (f := f) (f' := id)
      ((hf'.add hi).congr fun y _ => (sub_add_sub_cancel _ y x).symm)
      (hi.mono (le_add_of_nonneg_left hd0)) hf' (by est [hd])
    refine hg.mono ?_
    rw [pow_succ]
    est [hd, hq, hr, pow_nonneg hn j]

/-- Estimate a single binomial coefficient by the binomial theorem
at p such that k·p = j. -/
private theorem binom_le {j k : ℕ} {p : ℝ} (hn : 0 ≤ p)
    (hp : k * p = j) (hjk : j ≤ k) :
    k.choose j * (p/8)^j ≤ (1/2 : ℝ)^j := by
  have h : p ^ j * k.choose j ≤ (p + 1)^k := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun i _ =>
      mul_nonneg (pow_nonneg hn i) (Nat.cast_nonneg (k.choose i)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  have h' := h.trans (pow_le_pow_left₀ (add_nonneg hn zero_le_one)
    (Real.add_one_le_exp _) _)
  rw [← Real.exp_nat_mul, hp, ← mul_one (j : ℝ), Real.exp_nat_mul] at h'
  rw [div_pow p, ← mul_div_assoc, mul_comm _ (p ^ j),
    div_le_iff₀ (pow_pos (by est) _), ← mul_pow]
  exact h'.trans (pow_le_pow_left₀ (Real.exp_pos _).le
    (by est [Real.exp_one_lt_three]) _)

private theorem term_le {j k : ℕ} (hr : 0 < r)
    (hf : ABound r (fun y => f y - y) x d)
    (hd : k*d ≤ r/64)
    (hj : 0 < j) (hjk : j ≤ k) :
    ‖(k.choose j : ℝ) • diffIter f x j x‖ ≤ (1/2)^j * r := by
  have hj' := (Nat.cast_pos (α := ℝ)).mpr hj
  have hjk' := (Nat.cast_le (α := ℝ)).mpr hjk
  have hk := hj'.trans_le hjk'
  let p : ℝ := j / (k : ℝ)
  let h : ℝ := r / 2 / j
  have hp0 : 0 ≤ p := div_nonneg hj'.le hk.le
  have hp : k * p = j := mul_div_cancel₀ _ hk.ne'
  have hh : j * h = r / 2 := mul_div_cancel₀ _ hj'.ne'
  have dn := hf.nonneg hr
  have hb := diffIter_bound (h := h) (q := p/8) hr hf
    (by est [dn, hr, hh, hjk', hj', hd])
    (by est [hp0]) (by est [dn, hh, hjk', hk, hp, hd, hp0]) j
  rw [norm_smul, Real.norm_natCast]
  have hb' := hb.norm_le (by est [hh, hr])
  apply (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (binom_le hp0 hp hjk) hr.le

/-- Truncation through order J. -/
private def iterApprox (f : E → E) (x : E) (k J : ℕ) : E :=
  x + ∑ j ∈ Finset.range (min J k + 1), (k.choose j : ℝ) • diffIter f x j x

private theorem dist_approx {k : ℕ} (J : ℕ) (hr : 0 < r)
    (hf : ABound r (fun y => f y - y) x d)
    (hd : k*d ≤ r/64) :
    dist (f^[k] x) (iterApprox f x k J) ≤ r * (1/2)^J := by
  rw [dist_eq_norm, iterApprox, ← sub_sub, iterate_formula f]
  rcases le_total k J with h | h
  · rw [min_eq_right h, sub_self, norm_zero]
    exact mul_nonneg hr.le (pow_nonneg (by est) _)
  rw [min_eq_left h, ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ h)]
  apply (norm_sum_le_of_le _ (fun j hj => term_le hr hf hd
    ((Nat.succ_pos J).trans_le (Finset.mem_Ico.mp hj).1)
    (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2))).trans
  rw [← Finset.sum_mul, geom_sum_Ico' (by est) (Nat.succ_le_succ h), pow_succ _ J]
  est [hr, pow_nonneg (show 0 ≤ (1/2:ℝ) by est) (k+1)]

end

/-! ### Solving for an entire polynomial-length trajectory -/

private def slot (n j : ℕ) : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (min_le_right ..)⟩

section
variable {E : Type} [NormedAddCommGroup E]

/-- Prefix-sum system for `z (j+1) = g j (z j)`, retaining even the known initial
value x in the vector of unknowns. -/
private def traj (n : ℕ) (x : E) (g : ℕ → E → E)
    (y : Fin (n+1) → E) (i : Fin (n+1)) : E :=
  x + ∑ j ∈ Finset.range i.val, (g j (y (slot n j)) - y (slot n j))

private theorem traj_spec [NormedSpace ℝ E]
    {n : ℕ} {z : ℕ → E} {g : ℕ → E → E} {r : ℝ} {d : ℕ → ℝ}
    (hr : 0 < r)
    (hz : ∀ j < n, z (j+1) = g j (z j))
    (hg : ∀ j < n, ABound r (fun y => g j y - y) (z 0) (d j))
    (hd : ∑ j ∈ Finset.range n, d j ≤ r/8) :
    let x : Fin (n+1) → E := fun _ => z 0
    let y : Fin (n+1) → E := fun i => z i.val
    let t := traj n (z 0) g
    ABound r (fun w => t w - x) x (r/4) ∧ y ∈ ball x r ∧ y = t y := by
  intro x y t
  have part (i) (hi : i ≤ n) : ∑ j ∈ Finset.range i, d j ≤ r/4 := by
    refine le_trans ?_ (hd.trans (by est [hr]))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j hj _ =>
      (hg j (Finset.mem_range.mp hj)).nonneg hr
  have small := show r/4 < r by est [hr]
  refine ⟨?_, ?_, ?_⟩
  · apply ABound.pi (by est [hr])
    intro i
    simp only [Pi.sub_apply, t, traj, x, add_sub_cancel_left]
    refine (ABound.sum ?_).mono (part _ (Nat.le_of_lt_succ i.isLt))
    intro j hj
    have hj' := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
    exact (hg j hj').comp (x := x) (f := fun w => w (slot n j))
      (ABound.sub_center.apply _) hr
  · have near (j) (hj : j ≤ n) : dist (z j) (z 0) ≤ ∑ i ∈ Finset.range j, d i := by
      induction j with
      | zero => rw [dist_self, Finset.sum_range_zero]
      | succ j ih =>
        have ih' := ih (le_of_lt hj)
        rw [Finset.sum_range_succ, add_comm _ (d j)]
        refine (dist_triangle _ (z j) _).trans (add_le_add ?_ ih')
        rw [dist_eq_norm, hz j hj]
        exact (hg j hj).bound _ ((ih'.trans (part _ (le_of_lt hj))).trans_lt small)
    exact (dist_pi_lt_iff hr).mpr fun i =>
      let h := Nat.le_of_lt_succ i.isLt
      ((near _ h).trans (part _ h)).trans_lt small
  · funext i
    unfold t traj y
    rw [← sub_eq_iff_eq_add', ← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
    rw [hz j hj', show (slot n j).val = j from min_eq_left hj'.le]

end

universe u
variable {α : Type u} {C : Ctx α}

section
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {r : α → ℝ}

/-- Packing a vector of partial sums. -/
private theorem prefix_vector {n : α → ℕ} {x : ∀ a, E a} {f : ∀ a, ℕ → E a}
    (hE : GoodDim .nc C E)
    (hn : Runs .nc C n) (hp : C.Poly n)
    (hx : RunsV .nc C x) (hf : EachV .nc C n f) :
    RunsV .nc C (fun a (i : Fin (n a + 1)) => x a + ∑ j ∈ Finset.range i.val, f a j) := by
  refine .piFin hn.succ hp.succ ?_ hE
  intro β D p e i hi
  have hi' (b) : (i b).val ≤ n (p b) := Nat.le_of_lt_succ (i b).isLt
  refine (hx.lift e).add (.sum_range hi ((e.poly hp).mono (.of_forall hi')) ?_
    (hE.lift e)) (hE.lift e)
  intro γ G q u j hj hj'
  exact hf (e.trans u) hj (hj'.mono fun _ h => h.trans_le (hi' _))

/-- A polynomial-length recurrence with small total displacement bounds. Newton
solves simultaneously for the vector of all iterates. -/
theorem RunsV.recurrence_analytic
    {n : α → ℕ} {z : ∀ a, ℕ → E a} {g : ∀ a, ℕ → E a → E a}
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hn : Runs .nc C n) (hp : C.Poly n)
    (hz : RunsV .nc C (fun a => z a 0))
    (hg : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i : β → ℕ⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
        ∀ ⦃y⦄, RunsV .nc D y → (∀ᶠ b in D.l, y b ∈ ball (z (p b) 0) (r (p b))) →
          RunsV .nc D (fun b => g (p b) (i b) (y b)))
    (d : α → ℕ → ℝ)
    (h : ∀ᶠ a in C.l,
      (∀ i < n a, z a (i + 1) = g a i (z a i)) ∧
      (∀ i < n a, ABound (r a) (fun y => g a i y - y) (z a 0) (d a i)) ∧
      (∑ i ∈ Finset.range (n a), d a i) ≤ r a / 8) :
    RunsV .nc C (fun a => z a (n a)) := by
  have hx : RunsV .nc C (fun a (_ : Fin (n a + 1)) => z a 0) :=
    .piFin hn.succ hp.succ (fun _ _ _ e _ _ => hz.lift e) hE
  have hy : RunsV .nc C (fun a (i : Fin (n a + 1)) => z a i.val) := by
    refine .fixed_analytic (hE.piFin hn.succ hp.succ) hr hm hx
      (f := fun a => traj (n a) (z a 0) (g a)) ?_ ?_
    · intro β D p e y hy hb
      refine prefix_vector (hE.lift e) (hn.lift e) (e.poly hp) (hz.lift e)
        (f := fun b j =>
          let t := y b (slot (n (p b)) j)
          g (p b) j t - t) ?_
      intro γ G q u j hj hj'
      have v := e.trans u
      have hu := hE.lift v
      have ht := (hy.lift u).applyFin (hn.succ.lift v) (v.poly hp.succ)
        (fun c => slot _ (j c)) (hj.minNat (hn.lift v)) hu
      refine (hg v hj hj' ht ?_).sub ht hu
      exact (u.tendsto.eventually hb).mono fun c hc =>
        lt_of_le_of_lt (dist_le_pi_dist _ _ _) hc
    · exact (hr.pos.and h).mono fun _ ha =>
        traj_spec ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  exact hy.applyFin hn.succ hp.succ (fun _ => Fin.last _) hn hE

/-! ### The long iterate -/

variable {f : ∀ a, E a → E a} {x : ∀ a, E a} {k : α → ℕ}

private theorem coeffNC {i j : α → ℕ}
    (hj : Runs .nc C j) (hi : Runs .nc C i) (hp : C.Poly j) (hip : C.Poly i) :
    Runs .nc C (fun a => (-1:ℤ)^(j a - i a) * (j a).choose (i a)) := by
  have : C.Poly (fun a => j a - i a) := hp.mono (Eventually.of_forall fun _ => Nat.sub_le ..)
  nc

private theorem iterApprox_runs {J : α → ℕ}
    (hE : GoodDim .nc C E)
    (hk : Runs .nc C k) (hJ : Runs .nc C J) (hp : C.Poly J)
    (hx : RunsV .nc C x)
    (he : EachV .nc C (fun a => min (J a) (k a) + 1)
      (fun a i => (f a)^[i] (x a))) :
    RunsV .nc C (fun a => iterApprox (f a) (x a) (k a) (J a)) := by
  have hm : C.Poly (fun a => min (J a) (k a)) :=
    hp.mono (.of_forall fun _ => min_le_left ..)
  simp only [iterApprox, diffIter_formula]
  refine hx.add (.sum_range (hJ.minNat hk).succ hm.succ ?_ hE) hE
  intro β D p e j hj hj'
  have hd := hE.lift e
  have hjp : D.Poly j := (e.poly hm).mono (hj'.mono fun _ => Nat.le_of_lt_succ)
  refine .smul (.real_natCast (Runs.choose (hk.lift e) hj hjp))
    (.sum_range hj.succ hjp.succ ?_ hd) hd
  intro γ G q u i hi hi'
  have v := e.trans u
  have hip := (u.poly hjp).mono (hi'.mono fun _ => Nat.le_of_lt_succ)
  exact .smul (.real_intCast (coeffNC (hj.lift u) hi (u.poly hjp) hip))
    ((he v hi ((hi'.and (u.tendsto.eventually hj')).mono fun _ h =>
      (Nat.le_of_lt_succ h.1).trans_lt h.2)).sub (hx.lift v) (hE.lift v))
    (hE.lift v)

/-- Small analytic displacement, long iterate with count given in binary. -/
theorem RunsV.iterate_analytic
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hk : Runs .nc C k)
    (hx : RunsV .nc C x)
    (hf : RunsVOn .nc C f (fun a => ball (x a) (r a)))
    (d : α → ℝ)
    (h : ∀ᶠ a in C.l,
      ABound (r a) (fun y => f a y - y) (x a) (d a) ∧
      k a * d a ≤ r a / 64) :
    RunsV .nc C (fun a => (f a)^[k a] (x a)) := by
  apply RunsV.of_approx
  intro b
  obtain ⟨m, hm'⟩ := hm.guard b
  let J a := (C.n a + 2)^m
  refine ⟨fun a => iterApprox (f a) (x a) (k a) (J a),
    iterApprox_runs hE hk (.base m) (.base m) hx ?_, ?_⟩
  · -- Polynomial-length prefixes suffice
    intro β D p e i hi hi'
    have hp : D.Poly i := (e.poly (.base m)).mono (hi'.mono fun _ he =>
      (Nat.le_of_lt_succ he).trans (min_le_left ..))
    refine RunsV.recurrence_analytic
      (z := fun s j => (f (p s))^[j] (x (p s))) (g := fun s _ => f (p s))
      (hE.lift e) (hr.lift e) (hm.lift e) hi hp (hx.lift e)
      (fun _ _ _ e' _ _ _ => hf (e.trans e')) (fun s _ => d (p s)) ?_
    filter_upwards [hi', e.tendsto.eventually h, e.tendsto.eventually hr.pos]
      with s hi'' hs hpos
    refine ⟨fun j _ => Function.iterate_succ_apply' .., fun _ _ => hs.1, ?_⟩
    have le := (Nat.le_of_lt_succ hi'').trans (min_le_right ..)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (hs.1.nonneg hpos)).trans
      (hs.2.trans (by est [hpos]))
  · filter_upwards [hr.pos, h, hm'] with a hpos ha he
    apply (dist_approx (J a) hpos ha.1 ha.2).trans
    rw [one_div, inv_pow]
    exact he

private theorem split_cost {d r : ℝ} {m n u : ℕ} (hr : 0 ≤ r)
    (hn : 1 < n → (n : ℝ) * d ≤ ((m+1 : ℕ) + 2 : ℝ) * r / 128)
    (hu : u ≤ n - n / 2) (hu' : 1 < u) :
    (u : ℝ) * d ≤ (m + 2 : ℝ) * r / 128 := by
  have hn' : 1 < n := by omega
  have ratio : 3 * (u : ℝ) ≤ 2 * n := by
    exact_mod_cast show 3 * u ≤ 2 * n from by omega
  rw [Nat.cast_add, Nat.cast_one] at hn
  rcases le_total d 0 with hd | hd
  · est [hd, hr]
  · est [hn hn', ratio, hd, hr]

/-- As long as the path follows good patches, can take fixed multiples of the
small-displacement count. -/
theorem RunsV.iterate_analytic_path
    (hE : GoodDim .nc C E)
    (hr : Guarded C r) (hm : Moderate C r)
    (hk : Runs .nc C k)
    (hx : RunsV .nc C x)
    (hf : RunsVOn .nc C f (fun a =>
      {y | ∃ i < k a, y ∈ ball ((f a)^[i] (x a)) (r a)}))
    (d : α → ℝ) (K : ℝ)
    (h : ∀ᶠ a in C.l,
      (∀ i < k a, ABound (r a) (fun y => f a y - y) ((f a)^[i] (x a)) (d a)) ∧
      k a * d a ≤ K * r a) :
    RunsV .nc C (fun a => (f a)^[k a] (x a)) := by
  let z (j : α → ℕ) (a : α) := (f a)^[j a] (x a)
  -- Split into a bounded number of segments. Charge by step count × step bound,
  -- exempting lengths 0,1 (handled directly). The induction budget lets us bisect
  -- even with integer lengths.
  suffices go : ∀ (m : ℕ) (j n : α → ℕ), Runs .nc C n → RunsV .nc C (z j) →
      (∀ᶠ a in C.l, j a + n a ≤ k a ∧
        (1 < n a → n a * d a ≤ (m + 2 : ℝ) * r a / 128)) →
      RunsV .nc C (z fun a => j a + n a) by
    obtain ⟨m, hm'⟩ := exists_nat_gt (128 * K)
    simpa only [zero_add] using go m (fun _ => 0) k hk hx ((hr.pos.and h).mono fun _ ha =>
      ⟨(zero_add _).le, fun _ => ha.2.2.trans (by est [ha.1, hm'])⟩)
  intro m
  induction m with
  | zero =>
    intro j n hn hj he
    have shift (a) : (f a)^[n a] (z j a) = z (fun b => j b + n b) a := by
      dsimp only [z]
      rw [add_comm, Function.iterate_add_apply]
    apply RunsV.congr (u := fun a => (f a)^[n a] (z j a)) _ (.of_forall shift)
    apply RunsV.cases (hn.eq (.const 0))
    · refine (hj.on _).congr (C.mem_on.mono ?_)
      intro a (ha : n a = 0)
      rw [ha]
      rfl
    let D := C.on {a | ¬ n a = 0}
    have e : Ext C D (fun a => a) := .on ..
    have hne : ∀ᶠ a in D.l, n a ≠ 0 := C.mem_on
    have hj' : ∀ᶠ a in D.l, j a < k a :=
      (hne.and (e.tendsto.eventually he)).mono fun _ ha =>
        lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero ha.1)) ha.2.1
    have hg : RunsVOn .nc D f (fun a => ball (z j a) (r a)) :=
      (hf.lift e).mono (hj'.mono fun _ hlt _ hmem => ⟨_, hlt, hmem⟩)
    apply RunsV.cases ((hn.lift e).eq (.const 1))
    · have hy := hg.apply (hj.lift e)
        ((e.tendsto.eventually hr.pos).mono fun _ hp => mem_ball_self hp)
      refine (hy.on _).congr (D.mem_on.mono ?_)
      intro a (ha : n a = 1)
      rw [ha, Function.iterate_one]
    · have u := Ext.on D {a | ¬ n a = 1}
      have v := e.trans u
      refine RunsV.iterate_analytic (hE.lift v) (hr.lift v) (hm.lift v)
        (hn.lift v) (hj.lift v) (hg.lift u) d ?_
      filter_upwards [u.tendsto.eventually hne, u.tendsto.eventually hj',
        v.tendsto.eventually he, v.tendsto.eventually h, D.mem_on]
        with a hn' hj' he' ha hn1
      refine ⟨ha.1 _ hj', ?_⟩
      have hn1' : n a ≠ 1 := hn1
      rw [Nat.cast_zero] at he'
      exact (he'.2 (by omega)).trans (by est)
  | succ m ih =>
    intro j n hn hj he
    have h1 := ih j _ hn.div_two hj ((hr.pos.and he).mono fun a ⟨hr', hle, hc⟩ =>
      ⟨by omega, split_cost hr'.le hc (by omega)⟩)
    have h2 := ih _ _ (hn.sub hn.div_two) h1 ((hr.pos.and he).mono fun a ⟨hr', hle, hc⟩ =>
      ⟨by omega, split_cost hr'.le hc le_rfl⟩)
    simpa only [add_assoc, Nat.add_sub_of_le (Nat.div_le_self _ _)] using h2

end

/-! ### Fixed-space and fixed-radius versions -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable {r : ℝ}

theorem RunsR.recurrence_analytic
    {n : α → ℕ} {z : α → ℕ → E} {g : α → ℕ → E → E}
    (hr : 0 < r)
    (hn : Runs .nc C n) (hp : C.Poly n)
    (hz : RunsR .nc C (fun a => z a 0))
    (hg : ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p⦄, Ext C D p →
      ∀ ⦃i : β → ℕ⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
        ∀ ⦃y⦄, RunsR .nc D y → (∀ᶠ b in D.l, y b ∈ ball (z (p b) 0) r) →
          RunsR .nc D (fun b => g (p b) (i b) (y b)))
    (d : α → ℕ → ℝ)
    (h : ∀ᶠ a in C.l,
      (∀ i < n a, z a (i + 1) = g a i (z a i)) ∧
      (∀ i < n a, ABound r (fun y => g a i y - y) (z a 0) (d a i)) ∧
      (∑ i ∈ Finset.range (n a), d a i) ≤ r / 8) :
    RunsR .nc C (fun a => z a (n a)) :=
  RunsV.recurrence_analytic (.const _) (.const hr) (.const _) hn hp hz hg d h

variable {f : α → E → E} {x : α → E} {k : α → ℕ}

theorem RunsR.iterate_analytic
    (hr : 0 < r)
    (hk : Runs .nc C k)
    (hx : RunsR .nc C x)
    (hf : RunsROn .nc C f (fun a => ball (x a) r))
    (d : α → ℝ)
    (h : ∀ᶠ a in C.l,
      ABound r (fun y => f a y - y) (x a) (d a) ∧
      k a * d a ≤ r / 64) :
    RunsR .nc C (fun a => (f a)^[k a] (x a)) :=
  RunsV.iterate_analytic (.const _) (.const hr) (.const _) hk hx hf d h

theorem RunsR.iterate_analytic_path
    (hr : 0 < r)
    (hk : Runs .nc C k)
    (hx : RunsR .nc C x)
    (hf : RunsROn .nc C f (fun a =>
      {y | ∃ i < k a, y ∈ ball ((f a)^[i] (x a)) r}))
    (d : α → ℝ) (K : ℝ)
    (h : ∀ᶠ a in C.l,
      (∀ i < k a, ABound r (fun y => f a y - y) ((f a)^[i] (x a)) (d a)) ∧
      k a * d a ≤ K) :
    RunsR .nc C (fun a => (f a)^[k a] (x a)) :=
  RunsV.iterate_analytic_path (.const _) (.const hr) (.const _) hk hx hf d (K/r)
    (h.mono fun _ ha => ⟨ha.1, ha.2.trans_eq (div_mul_cancel₀ K hr.ne').symm⟩)

end OAI.MathematicalPhysics.NewtonianGravity.NC
