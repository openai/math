module

public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Supermodular.Penalty
import OAI.NumberTheory.Langlands.RankedInterval
import Mathlib.Tactic.LinearCombination

/-!
# Dyadic averaging of monotone functions in BT lattices

In a complete BT metric lattice with CAT(0) we can average monotone
functions of a real argument, using dyadic midpoint averages.
The application here is turning an abstract price function on the lattice
into a point, via optimizing against rank with varying slope and averaging.
We also record convergence of monotone metric-bounded nets.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

namespace BTMetric
variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

theorem chain_sq {x y z : X} (h : x ≤ y) (g : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have := dist_sup_add_dist_inf x y z y
  rwa [sup_eq_right.mpr h, sup_eq_left.mpr g, inf_eq_left.mpr h, inf_eq_right.mpr g,
    dist_self, sq 0, zero_mul, add_zero, add_comm] at this

variable [CompleteSpace X] [Nonempty X]

open Set in
omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
private theorem chain_tendsto (f : ι → X) (i : ι)
    (chain : ∀ j k, i ≤ j → j ≤ k →
      dist (f i) (f j) ^ 2 + dist (f j) (f k) ^ 2 ≤ dist (f i) (f k) ^ 2)
    {o : X} {r : ℝ} (bd : ∀ j, i ≤ j → dist (f j) o ≤ r) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  refine Cauchy.le_nhds_lim (f := map f atTop) (Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩)
  let s := (fun j ↦ dist (f i) (f j) ^ 2) '' Ici i
  have b : BddAbove s :=
    ⟨(r+r)^2, by
      rintro _ ⟨j, hj, rfl⟩
      exact pow_le_pow_left₀ dist_nonneg ((dist_triangle ..).trans
        (add_le_add (bd i le_rfl) ((dist_comm ..).trans_le (bd _ hj)))) _⟩
  intro ε hε
  obtain ⟨_, ⟨j, hj, rfl⟩, hh⟩ := exists_lt_of_lt_csSup
    (s := s) (nonempty_Ici.image _)
    (sub_lt_self (sSup s) (sq_pos_of_pos (half_pos hε)))
  refine ⟨Metric.ball (f j) (ε/2), ?_, fun _ hx _ hy ↦ (dist_triangle _ (f j) _).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) ((dist_comm ..).trans_lt (Metric.mem_ball.mp hy))).trans_eq
      (add_halves ε))⟩
  refine (eventually_ge_atTop j).mono fun k hk ↦ ?_
  have h := (chain j k hj hk).trans (le_csSup b ⟨k, le_trans hj hk, rfl⟩)
  change dist (f k) (f j) < ε/2
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp
  linarith

theorem tendsto_of_mono (f : ι → X) (i : ι) (h : MonotoneOn f (Set.Ici i))
    {o : X} {r : ℝ} (bd : ∀ j, i ≤ j → dist (f j) o ≤ r) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) :=
  chain_tendsto f i (fun _ _ a b ↦
    chain_sq (h Set.self_mem_Ici a a) (h a (a.trans b) b)) bd

theorem tendsto_of_anti (f : ι → X) (i : ι) (h : AntitoneOn f (Set.Ici i))
    {o : X} {r : ℝ} (bd : ∀ j, i ≤ j → dist (f j) o ≤ r) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  refine chain_tendsto f i (fun j k a b ↦ ?_) bd
  rw [dist_comm (f i), dist_comm (f j) (f k), dist_comm (f i), add_comm]
  exact chain_sq (h a (a.trans b) b) (h Set.self_mem_Ici a a)

end BTMetric

namespace Rack

variable [CAT0 X]

-- Short proofs that avoid any apartment theory.
omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
private theorem mid_min (x y z : X) :
    2 * dist (interp x y (1/2)) z ^ 2 ≤
      dist x z ^ 2 - dist x (interp x y (1/2)) ^ 2 +
      dist y z ^ 2 - dist y (interp x y (1/2)) ^ 2 := by
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have b : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [dist_comm x (interp ..), dist_comm y (interp ..),
    dist_interp_left _ _ a b, dist_interp_right _ _ a b]
  linear_combination 2 * dist_interp_sq_le x y z a b

private theorem mid_order {x y u v : X} (h : x ≤ u) (g : y ≤ v) :
    interp x y (1/2) ≤ interp u v (1/2) := by
  let p := interp x y (1/2)
  let q := interp u v (1/2)
  have hx := BTMetric.dist_sup_add_dist_inf x u p q
  have hy := BTMetric.dist_sup_add_dist_inf y v p q
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h] at hx
  rw [sup_eq_right.mpr g, inf_eq_left.mpr g] at hy
  suffices 2 * dist p (p ⊓ q) ^ 2 ≤ 0 by
    have he : p = p ⊓ q := dist_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _)))
    exact he.trans_le inf_le_right
  linear_combination mid_min x y (p ⊓ q) + mid_min u v (p ⊔ q)
    + hx + hy + 2 * sq_nonneg (dist q (p ⊔ q))

private theorem mid_rank (x y : X) :
    rk (interp x y (1/2)) = (rk x + rk y) / 2 := by
  let p := interp x y (1/2)
  let d := rk p - (rk x + rk y)/2
  have h := mid_min x y (shift p (-d))
  simp only [BTMetric.dist_shift_right_sq] at h
  dsimp only [p] at h
  rw [dist_self] at h
  have : d ^ 2 ≤ 0 := by
    dsimp only [d,p] at h ⊢
    linear_combination h/4
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))

open Set

/-- Lower dyadic average. -/
def dyadic (f : ℝ → X) : ℕ → ℝ → ℝ → X
  | 0, a, _ => f a
  | n+1, a, b =>
    interp (dyadic f n a ((a+b)/2)) (dyadic f n ((a+b)/2) b) (1/2)

variable {f g : ℝ → X} {a b : ℝ}

private theorem dyadic_le (n : ℕ) (hab : a < b)
    (h : ∀ t ∈ Ico a b, f t ≤ g t) :
    dyadic f n a b ≤ dyadic g n a b := by
  induction n generalizing a b with
  | zero => exact h a ⟨le_rfl, hab⟩
  | succ n ih =>
    have l : a < (a+b)/2 := by linarith
    have r : (a+b)/2 < b := by linarith
    exact mid_order
      (ih l (fun t ht ↦ h t ⟨ht.1,ht.2.trans r⟩))
      (ih r (fun t ht ↦ h t ⟨l.le.trans ht.1,ht.2⟩))

omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
private theorem dyadic_const (n : ℕ) (a b : ℝ) (c : X) :
    dyadic (fun _ ↦ c) n a b = c := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [dyadic, ih, ih, interp_self]

private theorem dyadic_mono (n : ℕ) (hab : a ≤ b) (h : Monotone f) :
    dyadic f n a b ≤ dyadic f (n+1) a b := by
  induction n generalizing a b with
  | zero =>
    change f a ≤ interp (f a) (f ((a+b)/2)) (1/2)
    simpa only [interp_self] using mid_order (le_refl (f a)) (h (show a ≤ (a+b)/2 by linarith))
  | succ n ih =>
    exact mid_order (ih (a := a) (b := (a+b)/2) (by linarith))
      (ih (a := (a+b)/2) (b := b) (by linarith))

variable [CompleteSpace X] [Nonempty X]

def average (f : ℝ → X) : X :=
  limUnder atTop (fun n ↦ dyadic f n 0 1)

theorem tendsto_dyadic (h : Monotone f) :
    Tendsto (fun n ↦ dyadic f n 0 1) atTop (𝓝 (average f)) := by
  have m : Monotone (fun n ↦ dyadic f n 0 1) :=
    monotone_nat_of_le_succ (fun n ↦ dyadic_mono n zero_le_one h)
  refine BTMetric.tendsto_of_mono _ 0 (m.monotoneOn _)
    (o := f 0) (r := dist (f 0) (f 1)) (fun n _ ↦ ?_)
  refine BTMetric.dist_le_of_mem_Icc ⟨m (Nat.zero_le n), ?_⟩ ⟨le_rfl, h zero_le_one⟩
  rw [← dyadic_const n 0 1 (f 1)]
  exact dyadic_le n zero_lt_one fun _ ht ↦ h ht.2.le

theorem average_const (c : X) : average (fun _ ↦ c) = c :=
  tendsto_nhds_unique (tendsto_dyadic monotone_const)
    (by simpa only [dyadic_const] using tendsto_const_nhds)

theorem average_mono (hf : Monotone f) (hg : Monotone g)
    (h : ∀ t ∈ Ico 0 1, f t ≤ g t) : average f ≤ average g := by
  let := BTMetric.orderClosedTopology X
  exact le_of_tendsto_of_tendsto' (tendsto_dyadic hf) (tendsto_dyadic hg)
    (fun n ↦ dyadic_le n zero_lt_one h)

theorem average_congr (hf : Monotone f) (hg : Monotone g)
    (h : ∀ t ∈ Ico 0 1, f t = g t) : average f = average g :=
  le_antisymm (average_mono hf hg (fun t ht ↦ (h t ht).le))
    (average_mono hg hf (fun t ht ↦ (h t ht).ge))

/-- Fundamental theorem for dyadic averaging. -/
theorem rank_average (hf : Monotone f) (g : ℝ → ℝ)
    (h : ∀ a b, g a + (b-a) * rk (f a) ≤ g b) :
    rk (average f) = g 1 - g 0 := by
  have aux (n : ℕ) (a b : ℝ) :
      g b - g a - (b-a) * rk (dyadic f n a b) ∈
        Icc 0 ((1/2)^n * ((b-a) * (rk (f b) - rk (f a)))) := by
    induction n generalizing a b with
    | zero =>
      rw [dyadic, pow_zero, one_mul]
      constructor
      · linarith [h a b]
      · linear_combination h b a
    | succ n ih =>
      rw [dyadic, mid_rank, pow_succ]
      constructor
      · linear_combination (ih a ((a+b)/2)).1 + (ih ((a+b)/2) b).1
      · linear_combination (ih a ((a+b)/2)).2 + (ih ((a+b)/2) b).2
  have ht : Tendsto (fun n ↦ g 1 - g 0 - (1-0)*rk (dyadic f n 0 1)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const
        ((1-0) * (rk (f 1) - rk (f 0)))
    rw [zero_mul] at hp
    exact squeeze_zero (fun n ↦ (aux n 0 1).1) (fun n ↦ (aux n 0 1).2) hp
  simp only [sub_zero, one_mul] at ht
  exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub
    ((BTMetric.continuous_rk.tendsto _).comp (tendsto_dyadic hf))) ht)).symm

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [CAT0 Y]
    [CompleteSpace Y] [Nonempty Y] {g : ℝ → Y}
variable {Z : Type*} [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z] [BTMetric Z] [CAT0 Z]
    [CompleteSpace Z] [Nonempty Z]

theorem map_average₂ (p : X → Y → Z) (hp : Continuous (Function.uncurry p))
    (hm : ∀ x y u v, p (interp x u (1/2)) (interp y v (1/2)) =
      interp (p x y) (p u v) (1/2))
    {k : ℝ → Z}
    (hf : Monotone f) (hg : Monotone g) (hk : Monotone k)
    (h : ∀ t, p (f t) (g t) = k t) :
    p (average f) (average g) = average k := by
  have hd (n : ℕ) (a b : ℝ) :
      p (dyadic f n a b) (dyadic g n a b) = dyadic k n a b := by
    induction n generalizing a b with
    | zero => exact h a
    | succ n ih => simp only [dyadic, hm, ih]
  exact tendsto_nhds_unique (((hp.tendsto _).comp ((tendsto_dyadic hf).prodMk_nhds
    (tendsto_dyadic hg))).congr (fun n ↦ hd n 0 1)) (tendsto_dyadic hk)

theorem map_average (p : X → Y) (hp : Continuous p)
    (hm : ∀ x y, p (interp x y (1/2)) = interp (p x) (p y) (1/2))
    (hf : Monotone f) (hg : Monotone g)
    (h : ∀ t, p (f t) = g t) :
    p (average f) = average g :=
  map_average₂ (fun x _ ↦ p x) (hp.comp continuous_fst)
    (fun _ _ _ _ ↦ hm _ _) hf hf hg h

end Rack
end OAI.NumberTheory.Langlands

/-!
## Turning price into a point

Given a cost function with a suitable gap Lipschitz bound and
uncrossing inequality, we choose a point on each window by
optimizing against rank with varying slope and averaging.
-/

namespace OAI.NumberTheory.Langlands.Rack

open Langlands

variable {X : Type*} [Lattice X] [Ranked X]
open Set

def Uncross (p q : X → ℝ) : Prop :=
  ∀ x y, p (x ⊓ y) + q (x ⊔ y) ≤ p x + q y

structure Price (p : X → ℝ) : Prop where
  lip (x y) : p x - p y ≤ gap x y
  uncross : Uncross p p

def gain (p : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  t * rk x - p x

structure MaxGain (a b : X) (p : X → ℝ) (t : ℝ) (x : X) : Prop where
  mem : x ∈ Icc a b
  le (y) (hy : y ∈ Icc a b) : gain p t y ≤ gain p t x
  greatest (y) (hy : y ∈ Icc a b) : gain p t x ≤ gain p t y → y ≤ x

/-- Greatest maximizing point. -/
def best (a b : X) (p : X → ℝ) (t : ℝ) : X :=
  letI : Nonempty X := ⟨a⟩
  Classical.epsilon (MaxGain a b p t)

variable {a b c d : X} {p q : X → ℝ}

lemma Price.mono (hp : Price p) : Monotone p :=
  fun x y h ↦ sub_nonpos.mp ((hp.lip x y).trans (gap_nonpos.mpr h))

lemma Uncross.gain (h : Uncross p q) {s t : ℝ} (hst : s ≤ t) (x y : X) :
    gain p s x + gain q t y ≤ gain q t (x ⊔ y) + gain p s (x ⊓ y) := by
  have hr : rk y ≤ rk (x ⊔ y) := rk_mono le_sup_right
  unfold Rack.gain
  linear_combination h x y - s * rk_sup_add_rk_inf x y +
    mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hr)

private lemma ct (h : a ≤ b) (p : X → ℝ) (hl : ∀ x y, p x - p y ≤ rdist x y) :
    Continuous (fun x : RankIcc h ↦ p x) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun x y ↦ ?_)).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  change _ ≤ rdist x y ∧ _ ≤ rdist x y
  rw [RankIcc.rdist_eq_val]
  exact ⟨hl .., (hl ..).trans_eq (rdist_comm ..)⟩

lemma Price.best_spec [RankCC X] (hp : Price p) (h : a ≤ b) (t : ℝ) :
    MaxGain a b p t (best a b p t) := by
  let f (x : RankIcc h) : EReal := gain p t x
  have hs : Supermodular f := by
    intro x y
    dsimp only [f, RankIcc.val_sup, RankIcc.val_inf]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hp.uncross.gain le_rfl x y
  have hu : Continuous f := by
    unfold f gain
    exact EReal.continuous_coe_iff.mpr
      ((continuous_const.mul (ct h _ (fun x y ↦ (le_abs_self _).trans
      (abs_rk_sub_le_rdist x y)))).sub
      (ct h _ (fun x y ↦ (hp.lip x y).trans (gap_le_rdist ..))))
  have hb : ∃ C : ℝ, ∀ x, f x ≤ C := by
    refine ⟨max (t * rk a) (t * rk b) - p a, fun x ↦
      EReal.coe_le_coe_iff.mpr (sub_le_sub ?_ (hp.mono x.lower))⟩
    rcases le_total 0 t with ht | ht
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (rk_mono x.upper) ht)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (rk_mono x.lower) ht)
  obtain ⟨x, hx, hgreat⟩ := (hs.opt hu.upperSemicontinuous hb).1
  change f x = _ at hx
  have l (y : RankIcc h) : f y ≤ f x := hx ▸ le_iSup f y
  let : Nonempty X := ⟨a⟩
  refine Classical.epsilon_spec (p := MaxGain a b p t) ⟨x, ⟨⟨x.lower,x.upper⟩, ?_, ?_⟩⟩
  · exact fun y hy ↦ EReal.coe_le_coe_iff.mp (l ⟨y,hy.1,hy.2⟩)
  intro y hy hl
  let z : RankIcc h := ⟨y,hy.1,hy.2⟩
  have e : f z = ⨆ x, f x :=
    (le_antisymm (l z) (EReal.coe_le_coe_iff.mpr hl)).trans hx
  exact @hgreat z e

variable [RankCC X]

lemma Uncross.best_le (h : Uncross p q) (hp : Price p) (hq : Price q)
    (ab : a ≤ b) (cd : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) {s t : ℝ} (st : s ≤ t) :
    best a b p s ≤ best c d q t := by
  let x := best a b p s
  let y := best c d q t
  have hx := hp.best_spec ab s
  have hy := hq.best_spec cd t
  have hi := hx.le (x ⊓ y)
    ⟨le_inf hx.mem.1 (ac.trans hy.mem.1), inf_le_left.trans hx.mem.2⟩
  refine le_trans le_sup_left <| hy.greatest (x ⊔ y)
    ⟨hy.mem.1.trans le_sup_right, sup_le (hx.mem.2.trans bd) hy.mem.2⟩ ?_
  linear_combination h.gain st x y + hi

lemma Price.best_mono (hp : Price p) (ab : a ≤ b) :
    Monotone (best a b p) :=
  fun _ _ ↦ hp.uncross.best_le hp hp ab ab le_rfl le_rfl

variable [BT X] [MetricSpace X] [BTMetric X] [CAT0 X] [Nonempty X] [CompleteSpace X]

/-- Average greatest optimizer. -/
def shelf (a b : X) (p : X → ℝ) : X :=
  average (best a b p)

lemma Uncross.shelf_le (h : Uncross p q) (hp : Price p) (hq : Price q)
    (ab : a ≤ b) (cd : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) :
    shelf a b p ≤ shelf c d q :=
  average_mono (hp.best_mono ab) (hq.best_mono cd) (fun _ _ ↦
    h.best_le hp hq ab cd ac bd le_rfl)

lemma Price.rank_shelf (hp : Price p) (h : a ≤ b) :
    rk (shelf a b p) = rk b - p b + p a := by
  let g t := gain p t (best a b p t)
  have sub (s t : ℝ) : g s + (t-s) * rk (best a b p s) ≤ g t := by
    convert (hp.best_spec h t).le _ (hp.best_spec h s).mem using 1
    unfold g gain
    ring
  have z : g 0 = gain p 0 a := by
    have hz := hp.best_spec h 0
    refine le_antisymm ?_ (hz.le a ⟨le_rfl,h⟩)
    unfold g gain
    linear_combination hp.mono hz.mem.1
  have o : g 1 = gain p 1 b := by
    have ho := hp.best_spec h 1
    refine le_antisymm ?_ (ho.le b ⟨h,le_rfl⟩)
    have l := hp.lip b (best a b p 1)
    rw [gap, inf_eq_right.mpr ho.mem.2] at l
    unfold g gain
    linear_combination l
  rw [shelf, rank_average (hp.best_mono h) g sub, z, o]
  unfold gain
  ring

lemma Price.shelf_mem (hp : Price p) (h : a ≤ b) :
    shelf a b p ∈ Icc a b :=
  ⟨(average_const a).symm.trans_le (average_mono monotone_const (hp.best_mono h)
    (fun t _ ↦ (hp.best_spec h t).mem.1)),
    (average_mono (hp.best_mono h) monotone_const
      (fun t _ ↦ (hp.best_spec h t).mem.2)).trans_eq (average_const b)⟩

lemma Price.shelf_gap (hp : Price p) (h : a ≤ b) (e : ∀ x, p x = gap x c) :
    shelf a b p = (c ⊓ b) ⊔ a := by
  symm
  apply eq_of_le_of_rk_ge
  · refine (average_const _).symm.trans_le (average_mono monotone_const (hp.best_mono h)
      (fun t ht ↦ ?_))
    let x := best a b p t
    have hx := hp.best_spec h t
    refine sup_le (le_sup_right.trans (hx.greatest (x ⊔ (c ⊓ b))
      ⟨hx.mem.1.trans le_sup_left, sup_le hx.mem.2 inf_le_right⟩ ?_)) hx.mem.1
    unfold gain
    rw [e, e, BT.gap_sup_of_le _ inf_le_left]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (rk_mono le_sup_left) ht.1) le_rfl
  · rw [hp.rank_shelf h, e, e, gap, gap, inf_comm b, inf_comm a]
    have r := rk_sup_add_rk_inf (c ⊓ b) a
    rw [inf_assoc, inf_eq_right.mpr h] at r
    exact le_of_eq (by linarith)

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [CAT0 Y]
  [Nonempty Y] [CompleteSpace Y] [RankCC Y]

lemma map_shelf (hp : Price p) {r : Y → ℝ} (hr : Price r)
    (h : a ≤ b)
    (f : X → Y) (surj : Function.Surjective f) (met : Isometry f)
    (ord : ∀ x y, f x ≤ f y ↔ x ≤ y)
    {k : ℝ} (rkf : ∀ x, rk (f x) = rk x + k)
    (e : ∀ x, r (f x) = p x) :
    f (shelf a b p) = shelf (f a) (f b) r := by
  have h' := (ord _ _).mpr h
  have hm (x : X) : f x ∈ Icc (f a) (f b) ↔ x ∈ Icc a b := by rw [mem_Icc, ord, ord]; rfl
  refine map_average f met.continuous (fun _ _ ↦ met.interp ..)
    (hp.best_mono h) (hr.best_mono h') (fun t ↦ ?_)
  obtain ⟨y, hy⟩ := surj (best (f a) (f b) r t)
  let x := best a b p t
  have vy := hr.best_spec h' t
  rw [← hy] at vy
  have vx := hp.best_spec h t
  rw [← hy]
  have mx := (hm x).mpr vx.mem
  have my := (hm y).mp vy.mem
  have eg (z : X) : gain r t (f z) = gain p t z + t*k := by
    rw [gain, rkf, e, gain]; ring
  refine le_antisymm (vy.greatest (f x) mx ?_) ((ord _ _).mpr (vx.greatest y my ?_))
  · simpa only [eg, add_le_add_iff_right] using vx.le y my
  · simpa only [eg, add_le_add_iff_right] using vy.le (f x) mx

end OAI.NumberTheory.Langlands.Rack
