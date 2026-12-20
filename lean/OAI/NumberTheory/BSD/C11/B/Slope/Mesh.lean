module
import OAI.NumberTheory.BSD.Prob.Degree.Opt
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Slope

open HeckeWeil.AR ShaFiniteness MeasureTheory Filter
open scoped Topology

structure Mesh where
  h : ℝ
  pos : 0 < h
  n : ℕ

namespace Mesh

variable (m : Mesh)

/-- Knots: 0 and half-integer multiples of h. -/
def knot (k : ℕ) : ℝ := max 0 (m.h * (k - 1/2 : ℝ))

def left (i : Fin m.n) := m.knot i.val
def right (i : Fin m.n) := m.knot (i.val+1)
def width (i : Fin m.n) := m.right i - m.left i
def radius := m.knot m.n

lemma knot_zero : m.knot 0 = 0 := by
  unfold knot
  exact max_eq_left (by push_cast; linarith [m.pos])

lemma knot_mono : Monotone m.knot :=
  fun _ _ h => max_le_max le_rfl (mul_le_mul_of_nonneg_left (by gcongr) m.pos.le)

lemma knot_succ (k : ℕ) : m.knot (k+1) = m.h * (k + 1/2 : ℝ) := by
  unfold knot
  push_cast
  rw [show (k:ℝ)+1-1/2 = k+1/2 by ring, max_eq_right]
  have := m.pos
  positivity

lemma radius_nonneg : 0 ≤ m.radius := le_max_left _ _

lemma left_nonneg (i : Fin m.n) : 0 ≤ m.left i := le_max_left _ _

lemma right_le (i : Fin m.n) : m.right i ≤ m.radius := m.knot_mono i.isLt

lemma left_lt (i : Fin m.n) : m.left i < m.right i := by
  have := m.pos
  rw [right, knot_succ, left, knot]
  exact max_lt (by positivity) (mul_lt_mul_of_pos_left (by linarith) m.pos)

lemma width_pos (i : Fin m.n) : 0 < m.width i := sub_pos.mpr (m.left_lt i)

lemma width_le (i : Fin m.n) : m.width i ≤ m.h := by
  rw [width, right, knot_succ, left, knot]
  refine (sub_le_sub_left (le_max_right _ _) _).trans ?_
  exact le_of_eq (by ring)

lemma tele_aux (n : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin n, (f i.val - f (i.val + 1)) = f 0 - f n := by
  rw [← Finset.sum_range (fun i => f i - f (i+1))]
  exact Finset.sum_range_sub' f n

lemma tele (f : ℝ → ℝ) :
    ∑ i, (f (m.left i) - f (m.right i)) = f 0 - f m.radius := by
  simpa only [left, right, radius, knot_zero] using tele_aux m.n (fun k => f (m.knot k))

/-! Index set includes a tail cell `none`. Scores are integer multiples. -/

def near : Option (Fin m.n) → ℝ
  | some i => m.left i
  | none => m.radius

def far (N : ℝ) : Option (Fin m.n) → ℝ
  | some i => m.right i
  | none => N

def score : Option (Fin m.n) → ℝ
  | some i => m.h * i.val
  | none => m.h * m.n

lemma center (i : Fin m.n) : m.score (some i) = m.right i - m.h/2 := by
  rw [score, right, knot_succ]; ring

lemma near_nonneg : ∀ i, 0 ≤ m.near i
  | some i => m.left_nonneg i
  | none => m.radius_nonneg

lemma near_lt {N : ℝ} (h : m.radius < N) : ∀ i, m.near i < m.far N i
  | some i => m.left_lt i
  | none => h

lemma far_le {N : ℝ} (h : m.radius < N) : ∀ i, m.far N i ≤ N
  | some i => (m.right_le i).trans h.le
  | none => le_rfl

lemma stokes (N : ℝ) (g : ℝ → ℝ → ℝ) :
    ∑ i, (g (m.score i) (m.near i) - g (m.score i) (m.far N i)) =
      g 0 0 - g (m.score none) N + ∑ i : Fin m.n,
        (g (m.right i + m.h/2) (m.right i) - g (m.right i - m.h/2) (m.right i)) := by
  have nxt (i : Fin m.n) : m.right i + m.h/2 = m.h * ((i.val+1 : ℕ):ℝ) := by
    rw [right, knot_succ]; push_cast; ring
  simp_rw [Fintype.sum_option, ← m.center, nxt]
  have t := tele_aux m.n (fun k => g (m.h * k) (m.knot k))
  simp only [far, near, left, right, radius, score, Finset.sum_sub_distrib,
    Nat.cast_zero, mul_zero, knot_zero] at t ⊢
  linarith only [t]

lemma tele_far (N : ℝ) (f : ℝ → ℝ) :
    ∑ i, (f (m.near i) - f (m.far N i)) = f 0 - f N := by
  simpa using m.stokes N (fun _ => f)

/-! Riemann sums. -/

def lower (f : ℝ → ℝ) := ∑ i, m.width i * f (m.right i)
def upper (f : ℝ → ℝ) := ∑ i, m.width i * f (m.left i)

variable {f : ℝ → ℝ}

lemma upper_le (hf : Antitone f) :
    m.upper f ≤ m.lower f + m.h * (f 0 - f m.radius) := by
  rw [← m.tele, lower, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr (m.width_le i))
    (sub_nonneg.mpr (hf (m.left_lt i).le))]

lemma lower_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ m.lower f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (m.width_pos i).le (hf _)

lemma riemann (hf : Antitone f) :
    m.lower f ≤ (∫ x in 0..m.radius, f x) ∧
    (∫ x in 0..m.radius, f x) ≤ m.upper f := by
  have e : (∫ x in 0..m.radius, f x) =
      ∑ i, (∫ x in m.left i..m.right i, f x) := by
    have t := m.tele (fun y => ∫ x in y..m.radius, f x)
    rw [intervalIntegral.integral_same, sub_zero] at t
    refine t.symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
    exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
      hf.intervalIntegrable hf.intervalIntegrable).symm
  have e' (i : Fin m.n) (c : ℝ) : m.width i * c = ∫ _ in m.left i..m.right i, c := by
    simp [width]
  rw [e]
  constructor
  · refine Finset.sum_le_sum (fun i _ => ?_)
    rw [e' i]
    exact intervalIntegral.integral_mono_on (m.left_lt i).le intervalIntegrable_const
      hf.intervalIntegrable (fun _ h => hf h.2)
  · refine Finset.sum_le_sum (fun i _ => ?_)
    rw [e' i]
    exact intervalIntegral.integral_mono_on (m.left_lt i).le hf.intervalIntegrable
      intervalIntegrable_const (fun _ h => hf h.1)

/-! For the limit fix the radius and send the mesh-size to zero. -/

def fine {R : ℝ} (hR : 0 < R) (j : ℕ) : Mesh := ⟨R / (j + 1/2), by positivity, j+1⟩

@[simp] lemma radius_fine {R : ℝ} (hR : 0 < R) (j : ℕ) : (fine hR j).radius = R := by
  change (fine hR j).knot (j+1) = _
  rw [knot_succ]
  exact div_mul_cancel₀ _ (by positivity)

lemma tendsto_fine {R : ℝ} (hR : 0 < R) : Tendsto (fun j => (fine hR j).h) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma tendsto_lower (hf : Antitone f) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => (fine hR j).lower f) atTop (𝓝 (∫ x in 0..R, f x)) := by
  let a := ∫ x in 0..R, f x
  have L := (tendsto_fine hR).mul_const (f 0 - f R) |>.const_sub a
  rw [zero_mul, sub_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le L tendsto_const_nhds ?_ ?_
  · intro j
    rw [sub_le_iff_le_add]
    simpa using ((fine hR j).riemann hf).2.trans ((fine hR j).upper_le hf)
  · intro j
    simpa using ((fine hR j).riemann hf).1

lemma tendsto_upper (hf : Antitone f) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => (fine hR j).upper f) atTop (𝓝 (∫ x in 0..R, f x)) := by
  have L := (tendsto_lower hf hR).add ((tendsto_fine hR).mul_const (f 0 - f R))
  rw [zero_mul, add_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L ?_ ?_
  · intro j
    simpa using ((fine hR j).riemann hf).2
  · intro j
    simpa using (fine hR j).upper_le hf

variable {L : Type*} [RankLat L] (D : Degree L)

def area :=
  m.lower D.call + m.lower (fun t => D.put (-t))

def overlap (P : ℝ → L) (u : L) :=
  m.lower (fun t => len (P t ⊓ u)) - m.upper (fun t => len u - len (P (-t) ⊓ u)) -
    D.put (-m.radius)

private def areaSeg (R : ℝ) : ℝ :=
  (∫ t in 0..R, D.call t) + (∫ t in 0..R, D.put (-t))

private def overlapSeg (P : ℝ → L) (u : L) (R : ℝ) : ℝ :=
  (∫ t in 0..R, len (P t ⊓ u)) - (∫ t in 0..R, len u - len (P (-t) ⊓ u)) - D.put (-R)

private lemma tendsto_area {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => (fine hR j).area D) atTop (𝓝 (areaSeg D R)) :=
  (tendsto_lower D.antitone_call hR).add (tendsto_lower (fun _ _ h =>
    D.monotone_put (neg_le_neg h)) hR)

variable {P : ℝ → L}

private lemma anti₁ (hp : Antitone P) (u : L) : Antitone (fun t => len (P t ⊓ u)) :=
  fun _ _ h => len_mono (inf_le_inf_right _ (hp h))

private lemma anti₂ (hp : Antitone P) (u : L) :
    Antitone (fun t => len u - len (P (-t) ⊓ u)) :=
  fun _ _ h => sub_le_sub le_rfl (anti₁ hp u (neg_le_neg h))

private lemma tendsto_overlap (hp : Antitone P) (u : L) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j => (fine hR j).overlap D P u) atTop (𝓝 (overlapSeg D P u R)) := by
  simp only [overlap, radius_fine]
  exact ((tendsto_lower (anti₁ hp u) hR).sub (tendsto_upper (anti₂ hp u) hR)).sub_const _

private lemma missing_bound (hp : ∀ t, D.Opt t (P t)) (u : L) :
    m.lower (fun t => len u - len (P (-t) ⊓ u)) ≤ D.put 0 - D.put (-m.radius) := by
  have M (x : L) : len u - len (x ⊓ u) ≤ total L - len x := by
    rw [inf_comm, ← gap_eq, gap_eq_sup]; gcongr; exact len_le_total _
  have e := m.tele (fun t => D.put (-t))
  rw [neg_zero] at e
  rw [← e]
  refine Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (M _) (m.width_pos i).le).trans ?_
  have q := hp (-m.right i)
  rw [width, D.put_eq (-m.right i), ← q.eq]
  cash only [D.le_put q.reg (-m.left i)]

private lemma overlapSeg_ge (hp : ∀ t, D.Opt t (P t)) (u : L) {R : ℝ} (hR : 0 < R) :
    -D.put 0 ≤ overlapSeg D P u R := by
  have pos : 0 ≤ ∫ t in 0..R, len (P t ⊓ u) :=
    intervalIntegral.integral_nonneg hR.le (fun _ _ => len_nonneg _)
  have neg : (∫ t in 0..R, len u - len (P (-t) ⊓ u)) ≤ D.put 0 - D.put (-R) := by
    refine le_of_tendsto' (tendsto_lower (anti₂ (Degree.antitone_of_optBetween hp) u) hR)
      fun j => ?_
    simpa using (fine hR j).missing_bound D hp u
  rw [overlapSeg]
  linarith only [pos, neg]

private lemma fold {f g p : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ t, 0 < t → p t = f t) (hg : ∀ t, 0 < t → p (-t) = g t)
    (hl : IntervalIntegrable p volume (-R) 0) (hr : IntervalIntegrable p volume 0 R) :
    (∫ t in -R..R, p t) = (∫ t in 0..R, f t) + (∫ t in 0..R, g t) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, add_comm]
  have neg : (∫ t in -R..0, p t) = ∫ t in 0..R, p (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  rw [neg]
  congr 1
  · apply intervalIntegral.integral_congr_ae
    refine .of_forall (fun t ht => hf t ?_)
    rw [Set.uIoc_of_le hR] at ht
    exact ht.1
  · apply intervalIntegral.integral_congr_ae
    refine .of_forall (fun t ht => hg t ?_)
    rw [Set.uIoc_of_le hR] at ht
    exact ht.1

private lemma tendsto_overlapSeg (hput : Tendsto D.put atBot (𝓝 0)) (H : F L) (u : L) :
    Tendsto (overlapSeg D (cut H) u) atTop (𝓝 (pair H (indic u))) := by
  have i := @integrable_layer_pair (F L) inferInstance _ H (indic u)
  have t := (intervalIntegral_tendsto_integral i tendsto_neg_atTop_atBot tendsto_id).sub
    (hput.comp tendsto_neg_atTop_atBot)
  rw [integral_layer_pair, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [overlapSeg, id_eq, Function.comp_apply]
  congr 1
  rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
  refine fold hR (fun s hs => ?_) (fun s hs => ?_)
    (i.intervalIntegrable ..) (i.intervalIntegrable ..)
  · simp [layer, indic, pair_ind, hs.not_ge]
  · simp [layer, indic, pair_ind, hs.le]

private lemma areaSeg_int (R : ℝ) :
    areaSeg D R = ∫ t in 0..R, D.call t + D.put (-t) :=
  (intervalIntegral.integral_add (D.continuous_call.intervalIntegrable ..)
    ((D.continuous_put.comp continuous_neg).intervalIntegrable ..)).symm

private lemma finite_of_areaSeg {B : ℝ} (h : ∀ R : ℝ, 0 < R → areaSeg D R ≤ B) :
    D.Finite := by
  rw [Degree.finite_iff_area]
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B _ _ tendsto_id
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    refine le_trans (le_of_eq ?_) (h R hR)
    rw [areaSeg_int]
    exact intervalIntegral.integral_congr fun x _ => Real.norm_of_nonneg
      (add_nonneg (D.call_nonneg _) (D.put_nonneg _))
  · exact fun _ => (D.continuous_call.add (D.continuous_put.comp continuous_neg)).integrableOn_Ioc

private lemma tendsto_areaSeg (h : D.Finite) :
    Tendsto (areaSeg D) atTop (𝓝 D.energy) := by
  rw [h.energy_area]
  exact (intervalIntegral_tendsto_integral_Ioi 0 h.integrable_area tendsto_id).congr
    fun _ => (areaSeg_int ..).symm

/-- Pressure area / reward mesh bound implies finiteness and inequality on
the horizontal slope. A positive coefficient of area is essential.
We may localize to bounded strike segments first; overlap terms remain
bounded below without knowing second moments. -/
theorem pass {J : Type*} [Fintype J] {c B : ℝ} {b : J → ℝ} (u : J → L)
    (hc : 0 < c) (hb : ∀ j, 0 ≤ b j) (hd : D.Closed)
    (h : ∀ m : Mesh, ∀ P : ℝ → L, (∀ t, D.Opt t (P t)) →
      c * m.area D + ∑ j, b j * m.overlap D P (u j) ≤ B) :
    D.Finite ∧ c * D.energy + ∑ j, b j * pair D.probe (indic (u j)) ≤ B := by
  have seg {P : ℝ → L} (hp : ∀ t, D.Opt t (P t)) (R : ℝ) (hR : 0 < R) :
      c * areaSeg D R + ∑ j, b j * overlapSeg D P (u j) R ≤ B :=
    le_of_tendsto' (((tendsto_area D hR).const_mul c).add
      (tendsto_finsetSum _ (fun j _ =>
        (tendsto_overlap D (Degree.antitone_of_optBetween hp) (u j) hR).const_mul (b j))))
      (fun _ => h _ P hp)

  have finite : D.Finite := by
    choose P hp using hd.exists_opt
    refine finite_of_areaSeg D (B := (B - ∑ j, b j * (-D.put 0)) / c) (fun R hR => ?_)
    rw [le_div_iff₀ hc, mul_comm, le_sub_iff_add_le]
    exact (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (overlapSeg_ge D hp (u j) hR) (hb j))).trans (seg hp R hR)
  refine ⟨finite, le_of_tendsto (((tendsto_areaSeg D finite).const_mul c).add
    (tendsto_finsetSum _ (fun j _ =>
      (tendsto_overlapSeg D hd.tendsto_put D.probe (u j)).const_mul (b j)))) ?_⟩
  exact (eventually_gt_atTop 0).mono fun R hR => seg (hd.opt_cut finite) R hR

end Mesh
end OAI.NumberTheory.BSD.C11.Slope
