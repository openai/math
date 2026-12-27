module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TidyDial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Acceleration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill

/-!
# Excursion parameters for the bridge

Here are the real parameters needed for one bridge: two axes, a
twist, endpoints and an inner jump list. The excursion will consume
these and output a square identity. We relate them to `Demand`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
open P2 P4 Log BSD.Bound P5 P5.Trial _root_.CategoryTheory CategoryTheory Real

lemma Refund.weight (r : Refund) : (r.n:ℝ) ≤ exp r.c :=
  (log_le_iff_le_exp (by exact_mod_cast r.pos)).mp r.log_le

def Recoup.peak (r : Recoup) (k : ℕ) : ℝ := max k (r.refund k).c

lemma Recoup.cover_bill (r : Recoup) (k : ℕ) : |r.bill k| ≤ exp (r.peak k) := by
  rw [bill, abs_of_nonneg (le_max_of_le_left (Nat.cast_nonneg _))]
  have a : (k:ℝ) ≤ r.peak k := le_max_left ..
  have b : (r.refund k).c ≤ r.peak k := le_max_right ..
  have h : r.peak k ≤ exp (r.peak k) := by linarith [add_one_le_exp (r.peak k)]
  exact max_le (a.trans h) (max_le ((r.refund k).weight.trans (exp_le_exp.mpr b)) (b.trans h))

namespace Drop

def peak (k : ℕ) : ℝ := max (max k (loss k)) (1 + 3 * loss k * k)

lemma cover_bill (k : ℕ) : |bill k| ≤ exp (peak k) := by
  rw [bill, abs_of_nonneg (le_max_of_le_left (le_max_of_le_left (Nat.cast_nonneg _)))]
  have b : (refund k).c ≤ peak k :=
    (show _ ≤ loss k by unfold loss; linarith [(refund k).one_le]).trans
      (le_max_of_le_left (le_max_right ..))
  refine max_le ((le_max_left ..).trans
    (by linarith [add_one_le_exp (peak k)] : peak k ≤ exp _))
    (max_le ((refund k).weight.trans (exp_le_exp.mpr b)) ?_)
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  have nn : 0 ≤ loss k := zero_le_one.trans (one_le_loss _)
  have lg : 0 < log 2 := log_pos (by norm_num)
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le lg.le).trans
    (le_max_of_le_right ?_)
  rw [add_mul, div_mul_cancel₀ _ lg.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Drop

def Backdrop.raise (b f : Backdrop) (a : ℝ) : Backdrop where
  vals := b.vals + a • f.vals
  finite := by simp [b.finite, f.finite]

lemma Backdrop.pole_raise (b f : Backdrop) (a : ℝ) :
    (b.raise f a).pole = b.pole + a • f.pole := by
  simp [pole, raise]

/-- Constants of the bridge excursion. -/
structure Config where
  f : Backdrop
  K : ℝ
  β : ℝ
  c : ℝ
  extra : 0 ≤ f.pole
  one_le : 1 ≤ K
  one_le_β : 1 ≤ β
  one_le_c : 1 ≤ c

def Config.recoup (r : Config) : Recoup :=
  ⟨r.f.pole,r.K,by intro t; simp [Backdrop.pole], r.extra,r.one_le⟩

def G : ℝ := 128 * Drop.loss 2

lemma G_nonneg : 0 ≤ G := by unfold G; linarith [Drop.one_le_loss 2]

/-- A route for an excursion. -/
structure Route (β : ℝ) where
  x : ℝ
  y : ℝ
  b : Backdrop
  a : ℝ
  p : ℝ
  t : ℝ
  z : ℝ
  pair : x ≠ y
  pos : 0 < a
  width : b.mass - p = a
  short : b.mass + β * a ≤ t
  long : t ≤ z
  n : ℕ
  list : ℕ → Drop
  total : 32 * ∑ j ∈ Finset.range n, (list j).amt ≤ G * a
  sparse : ∀ s ⊆ Finset.range n, s.Nonempty →
    ∃ j ∈ s, ∑ k ∈ s, (list k).amt ≤ 4 * (list j).amt

variable {R : Realization} [R.World] {P : Primary}
  {β : ℝ} {I : Type}

def Route.box (q : Route β) :=
  |q.p| + |q.z| + q.b.size + q.a + q.a⁻¹

def Route.weight (q : Route β) :=
  ∏ j ∈ Finset.range q.n, Drop.factor (q.list j).k

/-- Regime in which prices of excursions are needed. -/
structure Route.Speed (u : I → ℝ) (q : I → Route β) : Prop where
  background : ExpLin u (fun i => (q i).b.size)
  start : ExpLin u (fun i => (q i).p)
  short : ExpLin u (fun i => (q i).t)
  long : ExpLin u (fun i => (q i).z)
  cutoff : ExpLin u (fun i => (q i).a)
  inv : ExpLin u (fun i => (q i).a⁻¹)
  count : Lin u (fun i => (q i).n)

  list :
    let J := Σ i, Fin (q i).n
    let d (ij : J) := (q ij.1).list ij.2
    ExpLin (u ∘ Sigma.fst) (fun ij => (d ij).a⁻¹)

/-! ### From demands to routes -/

abbrev gear (k : ℕ) := 2 ^ (k+1)

def asDrop (s : Step) : Drop where
  k := gear s.k
  a := if 0 < s.a then s.a else 1
  k_ge := le_self_pow₀ (by decide) (by omega)
  a_pos := by split <;> simp_all

lemma asDrop_a {s : Step} (h : 0 < s.a) : (asDrop s).a = s.a := ite_eq_left h

lemma asDrop_ratio {s : Step} (h : 0 < s.a) : (asDrop s).a / (asDrop s).k = s.next := by
  rw [asDrop_a h]
  simp [Step.next, ratio, asDrop, gear]

lemma gear_growth : ExpLin Nat.cast (fun k => gear k) := by
  refine (((Lin.refl Nat.cast).add (.const _ 1)).mul_const (log 2)).exp.congr fun k => ?_
  rw [← Nat.cast_add_one, exp_nat_mul, exp_log (by norm_num)]
  simp [gear]

lemma Refund.Frugal.arch {r : ℕ → Refund} (h : Refund.Frugal r) :
    ExpLin Nat.cast (fun k => (r (gear k)).c) := by
  obtain ⟨C,hC,f⟩ := h
  refine ((ExpLin.const _ C).mul (gear_growth.pow 3)).of_le' fun k => ?_
  have hk : 1 ≤ gear k := one_le_pow₀ (by decide)
  rw [abs_of_nonneg (zero_le_one.trans (r _).one_le)]
  exact (f _ hk).trans (mul_le_mul_of_nonneg_left (Refund.between hk).2 (zero_le_one.trans hC))

lemma Refund.Frugal.logs {r : ℕ → Refund} (h : Refund.Frugal r) :
    ExpLin Nat.cast (fun k => log (r (gear k)).n) :=
  h.arch.of_le' fun k => by
    rw [abs_of_nonneg (log_nonneg (by exact_mod_cast (r _).pos))]
    exact (r _).log_le

lemma Drop.grows : ExpLin Nat.cast (fun k => loss (gear k)) :=
  (ExpLin.const _ _).mul frugal.arch

namespace Config
variable (r : Config)

/-- Static threshold for fitting the larger y scene. -/
def toll := 7 * r.c

def motor : Motor where
  D k := Drop.loss (gear k)
  H k := (r.recoup.refund (gear k)).c
  m k := Drop.factor (gear k)
  d k := (r.recoup.refund (gear k)).n
  threshold k := max r.toll (max (Drop.peak (gear k)) (r.recoup.peak (gear k)))
  β := r.β
  c := r.c
  one_le_D _ := Drop.one_le_loss _
  one_le_H _ := (r.recoup.refund _).one_le
  m_pos _ := Drop.factor_pos _
  d_pos _ := (r.recoup.refund _).pos
  one_le_β := r.one_le_β
  one_le_c := r.one_le_c
  grows_D := Drop.grows
  grows_H := r.recoup.frugal.arch
  grows_m := by
    simp only [Drop.factor,Nat.cast_pow,log_pow]
    exact (ExpLin.const _ _).mul Drop.frugal.logs
  grows_d := r.recoup.frugal.logs
  grows_threshold :=
    (ExpLin.const _ _).max (((gear_growth.max Drop.grows).max
      ((ExpLin.const _ 1).add (((ExpLin.const _ _).mul Drop.grows).mul gear_growth))).max
      (gear_growth.max r.recoup.frugal.arch))

lemma shift {s : Step} (h : 0 < s.a) : r.motor.shift s = 32 * (asDrop s).amt := by
  rw [Motor.shift, Drop.amt, asDrop_a h, mul_assoc]
  rfl

structure Job (R : Realization) [R.World] (P : Primary) where
  e : Demand (R.kit P)
  ready : e.Ready r.motor

variable {r}

namespace Job
variable (j : r.Job R P)

def thin : Thin := ⟨j.e.δ,j.ready.δ_pos,j.ready.δ_lt.le⟩

abbrev h := r.motor.h j.e.step

lemma pos : 0 < j.e.step.a := j.ready.step.pos

abbrev step : Drop where
  k := gear j.e.step.k
  a := j.e.step.a
  k_ge := le_self_pow₀ (by decide) (by omega)
  a_pos := j.pos

lemma ratio : j.step.a / j.step.k = j.e.step.next := by
  simp [gear, Step.next, Trial.ratio]

lemma h_pos : 0 < j.h := mul_pos (zero_lt_one.trans_le (r.motor.one_le_H _)) j.pos

lemma list_sum {s : Finset ℕ} (h : s ⊆ Finset.range j.e.n) :
    32 * (∑ i ∈ s, (asDrop (j.e.list i)).amt) = ∑ i ∈ s, r.motor.shift (j.e.list i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    (r.shift (j.ready.list _ (Finset.mem_range.mp (h hi))).pos).symm

def route : Route r.β where
  x := j.e.x
  y := j.e.y
  b := j.e.b
  a := j.e.step.a
  p := j.e.p
  t := j.e.t
  z := j.e.z + j.h
  pair := j.ready.pair
  pos := j.pos
  width := j.ready.width
  short := j.ready.β_le
  long := j.ready.le.trans (le_add_of_nonneg_right j.h_pos.le)
  n := j.e.n
  list i := asDrop (j.e.list i)
  total := by rw [j.list_sum le_rfl]; exact j.ready.total
  sparse := by
    intro s hs ne
    obtain ⟨i,hi,le⟩ := j.ready.sparse s hs ne
    rw [← j.list_sum hs, r.shift (j.ready.list _ (Finset.mem_range.mp (hs hi))).pos] at le
    exact ⟨i,hi,by linarith⟩

abbrev v := j.e.v / 4

lemma h_bound : j.h ≤ j.e.z - j.e.p := by
  have l := j.ready.shift_le
  change _ ≤ _ - j.h at l
  linarith [j.ready.le, j.ready.width, j.pos]

lemma start_le : j.e.p ≤ (R.kit P).mass j.e.b := by linarith [j.ready.width, j.pos]

lemma short_le : j.e.p ≤ j.e.t := by
  linarith [j.start_le, j.ready.β_le,
    mul_pos (zero_lt_one.trans_le r.motor.one_le_β) j.pos]

lemma h_le : j.h ≤ 2 * exp j.v := by
  have l := (abs_le.mp j.ready.left).1
  have u := (abs_le.mp j.ready.right).2
  unfold v; linarith [j.h_bound]

lemma box : r.c * j.route.box ≤ exp (j.e.v / 2) := by
  have z : |j.e.z + j.h| ≤ exp j.v + 2 * exp j.v :=
    (abs_add_le ..).trans (add_le_add j.ready.right ((abs_of_pos j.h_pos).le.trans j.h_le))
  have k : j.route.box ≤ 7 * exp j.v :=
    (add_le_add (add_le_add (add_le_add (add_le_add j.ready.left z) j.ready.bg)
      j.ready.step.upper) j.ready.step.lower).trans (by unfold v; linarith)
  refine (mul_le_mul_of_nonneg_left k (zero_le_one.trans r.one_le_c)).trans ?_
  rw [← mul_assoc, mul_comm r.c, show j.e.v / 2 = j.v + j.v by unfold v; ring, exp_add]
  have p : r.toll ≤ j.v := (le_max_left ..).trans j.ready.step.threshold
  exact mul_le_mul_of_nonneg_right (p.trans (by linarith [add_one_le_exp j.v])) (exp_pos _).le

end Job

variable (j : I → r.Job R P)

/-- We work at size `u` to export prices at the final v. -/
abbrev u := fun i => (j i).e.v

lemma lin : Lin (u j) (fun i => (j i).v) :=
  (Lin.refl _).div_const _

lemma ex : ExpLin (u j) (fun i => exp (j i).v) :=
  (lin j).exp

lemma z : ExpLin (u j) (fun i => (j i).e.z) :=
  (ex j).of_le' fun i => (j i).ready.right

lemma h : ExpLin (u j) (fun i => (j i).h) :=
  ((ExpLin.const _ 2).mul (ex j)).of_le' fun i => by
    rw [abs_of_pos (j i).h_pos]; exact (j i).h_le

lemma speed : Route.Speed (u j) (fun i => (j i).route) where
  background := (ex j).of_le' fun i => by
    rw [Backdrop.size, abs_of_nonneg (j i).route.b.pole.cost_nonneg]
    exact (j i).ready.bg
  start := (ex j).of_le' fun i => (j i).ready.left
  short := (ex j).of_le' fun i => abs_le.mpr
    ⟨(abs_le.mp (j i).ready.left).1.trans (j i).short_le,
      (j i).ready.le.trans (abs_le.mp (j i).ready.right).2⟩
  long := (z j).add (h j)
  cutoff := (ex j).of_le' fun i => by rw [abs_of_pos (j i).route.pos]; exact (j i).ready.step.upper
  inv := (ex j).of_le' fun i => by
    rw [abs_of_pos (inv_pos.mpr (j i).route.pos)]; exact (j i).ready.step.lower
  count := (lin j).of_le' fun i => by rw [abs_of_nonneg (by positivity)]; exact (j i).ready.count
  list := (ex j).comp Sigma.fst |>.of_le' fun ij => by
    let e := j ij.1
    let s := e.e.list ij.2
    have hs : r.motor.Fits e.v s := e.ready.list _ ij.2.isLt
    change |(asDrop s).a⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr (Drop.a_pos _)), asDrop_a hs.pos]; exact hs.lower

lemma drop_budget {v : I → ℝ} (s : I → Step) (hs : ∀ i, r.motor.Fits (v i) (s i)) :
    Drop.Budgeted (.quick v) (fun i => asDrop (s i)) := by
  refine ⟨Budget.quick_sm.mpr ((Lin.refl v).exp.of_le' fun i => ?_),
    Budget.quick_sm.mpr ((Lin.refl v).exp.of_le' fun i => ?_)⟩
  · exact (Drop.cover_bill _).trans (exp_le_exp.mpr (le_trans
      (le_trans (le_max_left ..) (le_max_right ..)) (hs i).threshold))
  · rw [abs_of_pos (Drop.a_pos _), asDrop_a (hs i).pos]; exact (hs i).upper

lemma recoup_budget : r.recoup.Budgeted (.quick (u j)) (fun i => (j i).step) := by
  refine ⟨Budget.quick_sm.mpr ((ex j).of_le' fun i => ?_),
    Budget.quick_sm.mpr (speed j).cutoff⟩
  refine (r.recoup.cover_bill _).trans (exp_le_exp.mpr ?_)
  exact le_trans (le_trans (le_max_right ..) (le_max_right ..)) (j i).ready.step.threshold

lemma thin : ExpLin (u j) (fun i => (j i).thin.δ⁻¹) :=
  (ex j).of_le' fun i => by
    rw [abs_of_pos (inv_pos.mpr (j i).thin.pos)]; exact (j i).ready.delta

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
