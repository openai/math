module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Density

/-! Joint substring tests. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


variable [Coherent B.R] {t} {H J : t.Screen} {s a u v e w : ℝ}

variable {N m y : ℝ}
open _root_.MeasureTheory

/-- Lower bound from high slots. -/
def Echo (H J : t.Screen) (N m y : ℝ) :=
  ∀ (n : ℕ) (d w : ℝ), 0 < d → N < n*d → n*d+m ≤ w →
    w*y ≤ ∑ i ∈ Finset.range n, d * rk (test H (i*d) w ⊓ test J (i*d+m) w)

def joint (H J : t.Screen) (m v s : ℝ) := rk (tailcode H s v ⊓ tailcode J (s+m) v)

lemma joint_fall (H J : t.Screen) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    Falling (joint H J m v) :=
  fun _ hs _ _ h => rk_mono (inf_le_inf (tail_anti H hv hs h)
    (tail_anti J hv (add_nonneg hs hm) (by linarith)))

lemma joint_step (H J : t.Screen) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (h : s+m ≤ u) (r : u+v=w) :
    rk (test H s w ⊓ test J (s+m) w) ≤
      rk (test H s u ⊓ test J (s+m) u) + joint H J m v s := by
  have hu : 0 ≤ u := by linarith
  rw [←weight (t.head u w)]
  apply add_le_add
  · exact rk_mono (le_inf ((Mor.push_mono _ inf_le_left).trans (head_test H (by linarith)))
      ((Mor.push_mono _ inf_le_right).trans (head_test J (by linarith))))

  · rw [joint, tail_eq H hs hv (show s+v ≤ w by linarith),
        tail_eq J (add_nonneg hs hm) hv (show s+m+v ≤ w by linarith), ←Mor.pull_inf,
        ←kept (t.lm hv (show v ≤ w by linarith)), Mor.push_pull,
        t.ranL hv hu (show v+u=w by linarith)]

lemma stretch {x y C : ℝ} (h : ∀ n : ℕ, n*x ≤ n*y + C) : x ≤ y := by
  by_contra! c
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (x-y))
  rw [div_lt_iff₀ (sub_pos.mpr c)] at hn
  linarith [h n]

lemma Echo.bulk (e : Echo H J N m y) (hm : 0 ≤ m) (hv : 0 ≤ v)
    {n : ℕ} {d : ℝ} (hd : 0 < d) (tall : N < n*d) :
    v*y ≤ ∑ i ∈ Finset.range n, d*joint H J m v (i*d) := by
  let u := n*d+m
  let R (w) := ∑ i ∈ Finset.range n, d * rk (test H (i*d) w ⊓ test J (i*d+m) w)
  let z := ∑ i ∈ Finset.range n, d*joint H J m v (i*d)
  have step (w) (hw : u ≤ w) : R (w+v) ≤ R w + z := by
    unfold R z
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have l : (i:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left (joint_step H J hm hv (by positivity) (_root_.trans ?_ hw) rfl) hd.le
    exact add_le_add (mul_le_mul_of_nonneg_right l hd.le) le_rfl
  change _ ≤ z
  apply stretch (C:= R u-u*y)
  intro k
  have p (j : ℕ) : u ≤ u+j*v := le_add_of_nonneg_right (by positivity)
  have s : R (u+k*v) ≤ R u+k*z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      linarith [step _ (p k)]
  linarith [show (u+k*v)*y ≤ R (u+k*v) from e n d _ hd tall (p k)]

lemma Echo.volume (e : Echo H J N m y) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hs : 0 < s) (h : N < s) :
    v*y ≤ ∫ x in 0..s, joint H J m v x := by
  apply dilute (K:=joint H J m v 0-joint H J m v s) hs.le
  intro n d _ hd p r
  apply (e.bulk hm hv (p hs) (show N < n*d by rwa [r])).trans
  simpa only [r,intervalIntegral.integral_same,sub_zero] using
    ((joint_fall H J hm hv).integral.mesh hd n).2
lemma Echo.bound (e : Echo H J N m y) (f : Law H) (hm : 0 ≤ m)
    (hs : 0 < s) (h : N < s) : y ≤ rk (H s) := by
  rw [←f.integral hs.le,←one_mul y]
  exact (e.volume hm zero_le_one hs h).trans (intervalIntegral.integral_mono_on hs.le
    ((joint_fall H J hm zero_le_one).integrable le_rfl hs.le)
    ((falling H).integrable le_rfl hs.le)
    (fun _ _ => rk_mono inf_le_left))

lemma Law.delay_area (f : Law J) (hm : 0 ≤ m) :
    Area (fun x => rate J (x+m)) (fun x => rk (J (x+m))) := by
  intro a b ha hab
  simpa using f.area (add_nonneg ha hm) (add_le_add_left hab m)

lemma delay_fall (J : t.Screen) (hm : 0 ≤ m) : Falling (fun x => rate J (x+m)) :=
  fun _ ha _ _ h => rk_mono (tail_anti J zero_le_one (add_nonneg ha hm) (add_le_add_left h m))


lemma Falling.scale {g} (hg : Falling g) (hv : 0 ≤ v) : Falling (fun x => v*g x) :=
  fun _ p _ q h => mul_le_mul_of_nonneg_left (hg p q h) hv

lemma Echo.tight (e : Echo H J N m y) (f : Law H) (g : Law J) (hm : 0 ≤ m)
    (hs : 0 < s) (hv : 0 ≤ v) (h : s ≤ w) (l : N < w)
    (b : rk (H w) ≤ y) (c : rk (J (w+m))-rk (J m) ≤ y) :
    tailcode H s v = tailcode J (s+m) v := by
  have wp := hs.trans_le h
  let X (a : Set.Ico 0 s) := tailcode H a v ⊓ tailcode J (a+m) v
  let x := ⨅ a, X a
  have anti : Antitone X := fun a _ k => inf_le_inf (tail_anti H hv a.2.1 k)
    (tail_anti J hv (add_nonneg a.2.1 hm) (add_le_add_left (show (a:ℝ) ≤ _ from k) m))
  have L : x ≤ tailcode H s v := f.limit_tail hv hs.le fun a ha r =>
    (iInf_le X ⟨a,ha,r⟩).trans inf_le_left
  have R : x ≤ tailcode J (s+m) v := by
    apply g.limit_tail hv (by linarith)
    intro a ha r
    let i : Set.Ico 0 s := ⟨max 0 (a-m), le_max_left .., max_lt hs (by linarith)⟩
    exact ((iInf_le X i).trans inf_le_right).trans (tail_anti J hv ha
      (sub_le_iff_le_add.mp (le_max_right ..)))
  have : Nonempty (Set.Ico 0 s) := ⟨⟨0,le_rfl,hs⟩⟩
  have := RankMetric.infConvergenceClass (t.T v).Cut
  have estimate (r) (hr : Falling r)
      (k : ∀ a, 0 ≤ a → joint H J m v a ≤ v*r a)
      (i : ∫ a in 0..w, r a ≤ y) :
      v*r s ≤ rk x := by
    apply ge_of_tendsto' ((continuous_rk.tendsto x).comp (tendsto_atTop_iInf anti))
    intro a
    exact interlace (g:=fun x => v*r x) (joint_fall H J hm hv) (hr.scale hv) k
      (le_trans (by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left i hv)
        (e.volume hm hv wp l)) a.2.1 a.2.2 h
  refine (eq_of_le_of_rk_ge L ?_).symm.trans (eq_of_le_of_rk_ge R ?_)
  · rw [f.size hs.le hv]
    exact estimate _ (falling H)
      (fun a p => (rk_mono inf_le_left).trans (f.size p hv).le) ((f.integral wp.le).trans_le b)
  · rw [g.size (add_nonneg hs.le hm) hv]
    apply estimate _ (delay_fall J hm)
      (fun a p => (rk_mono inf_le_right).trans (g.size (add_nonneg p hm) hv).le)
    rw [(g.delay_area hm).total (delay_fall J hm) wp.le]
    rw [zero_add]
    exact c

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
