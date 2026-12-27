module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Restrict
public import Mathlib.Data.ZMod.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

namespace Clash

/-- Positive rational scale ≤ 1. -/
structure Scale where
  x : ℝ
  pos : 0 < x
  le : x ≤ 1
  rat : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = m / (n : ℝ)

namespace Scale

def mul (s t : Scale) : Scale where
  x := s.x * t.x
  pos := mul_pos s.pos t.pos
  le := (mul_le_of_le_one_left t.pos.le s.le).trans t.le
  rat := by
    obtain ⟨a,b,ha,hb,e⟩ := s.rat
    obtain ⟨c,d,hc,hd,f⟩ := t.rat
    refine ⟨a*c,b*d,mul_pos ha hc,mul_pos hb hd,?_⟩
    rw [e,f,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]

lemma mul_x (s t : Scale) : (s.mul t).x = s.x * t.x := rfl

lemma rational (s : Scale) : ∃ q : ℚ, s.x = q := by
  obtain ⟨m,n,-,-,e⟩ := s.rat
  exact ⟨m/n, by push_cast; exact e⟩

lemma between {x y : ℝ} (hx : 0 ≤ x) (hlt : x < y) (hy : y ≤ 1) :
    ∃ s : Scale, x < s.x ∧ s.x < y := by
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn hlt
  have pos := hx.trans_lt lo
  have rp : 0 < r := by exact_mod_cast pos
  have np := Rat.num_pos.mpr rp
  refine ⟨⟨_,pos,hi.le.trans hy, r.num.toNat,r.den,
    Int.pos_iff_toNat_pos.mp np,r.den_pos,?_⟩,lo,hi⟩
  rw [← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg np.le,r.cast_def]

variable {M : ℕ} [NeZero M]

def phase (u : ZMod M) : ℝ := u.val / (M : ℝ)

omit [NeZero M] in
lemma phase_nonneg (u : ZMod M) : 0 ≤ phase u := by unfold phase; positivity

private lemma posM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M

lemma phase_lt (u : ZMod M) : phase u < 1 := by
  rw [phase, div_lt_one posM]
  exact_mod_cast ZMod.val_lt u

lemma phase_add (u : ZMod M) (n : ℕ) :
    ∃ j : ℕ, phase u + n / (M : ℝ) = phase (u+(n : ZMod M)) + j := by
  use (u.val+n)/M
  rw [phase, phase, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, ← add_div,
    div_eq_iff posM.ne', add_mul, div_mul_cancel₀ _ posM.ne', mul_comm]
  exact_mod_cast (Nat.mod_add_div (u.val+n) M).symm

variable (s : Scale)

def lo (u : ZMod M) (i : ℕ) := s.x * (i + phase u)

omit [NeZero M] in
lemma lo_nonneg (u : ZMod M) (i) : 0 ≤ s.lo u i :=
  mul_nonneg s.pos.le (add_nonneg (by positivity) (phase_nonneg u))

omit [NeZero M] in
lemma lo_sep (u : ZMod M) {i j} (h : i < j) : s.lo u i + s.x ≤ s.lo u j := by
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  rw [lo, lo]
  linarith only [mul_le_mul_of_nonneg_left hij s.pos.le]

/-- Number of full cells after trimming m widths from each edge. -/
def count (m : ℕ) (u : ZMod M) := ⌊1 / s.x - phase u - 2*m⌋₊

omit [NeZero M] in
lemma lt_count (m : ℕ) (u : ZMod M) (i : ℕ) :
    i < s.count m u ↔ s.lo u (i+m) + s.x ≤ 1 - m*s.x := by
  rw [count, ← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero i)]
  rw [le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ s.pos,
    lo, le_sub_iff_add_le]
  push_cast; ring_nf

omit [NeZero M] in
lemma count_upper (m : ℕ) (u : ZMod M) : s.count m u * s.x ≤ 1 := by
  cases h : s.count m u with
  | zero => simp
  | succ i =>
    have e := (s.lt_count m u i).mp (by rw [h]; omega)
    rw [lo,Nat.cast_add] at e
    push_cast
    linarith only [e, mul_nonneg (phase_nonneg u) s.pos.le,
      mul_nonneg (Nat.cast_nonneg m) s.pos.le]

lemma count_lower (u : ZMod M) : 1 - 4 * s.x ≤ s.count 1 u * s.x := by
  have h := (s.lt_count 1 u (s.count 1 u)).not.mp (lt_irrefl _)
  rw [lo,Nat.cast_add,Nat.cast_one, not_le] at h
  linarith only [h,mul_le_mul_of_nonneg_left (phase_lt u).le s.pos.le]

/-- Approximate a shift from below by an integer number of phase steps. -/
lemma round {y : ℝ} (hy : 0 ≤ y) :
    ∃ n : ℕ, s.x * (n / (M : ℝ)) ≤ y ∧ y ≤ s.x * (n / (M : ℝ)) + s.x * (1/M) := by
  let z := y / s.x * M
  have hz : 0 ≤ z := mul_nonneg (div_nonneg hy s.pos.le) posM.le
  have e : s.x * (z / M) = y := by
    rw [show z = y / s.x * M from rfl, mul_div_cancel_right₀ _ posM.ne', mul_div_cancel₀ _ s.pos.ne']
  refine ⟨⌊z⌋₊, ?_, ?_⟩
  · rw [← e]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.floor_le hz) posM.le) s.pos.le
  · rw [← e, ← mul_add, ← add_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.lt_floor_add_one z).le posM.le) s.pos.le

lemma edge (a : Scale) (u : ZMod M) (n i : ℕ) :
    ∃ j : ℕ, (a.mul s).lo (u + (n : ZMod M)) j =
      a.x * s.lo u i + (a.mul s).x * (n / (M : ℝ)) := by
  obtain ⟨j,e⟩ := phase_add u n
  use i+j
  unfold lo
  rw [Nat.cast_add, eq_sub_iff_add_eq.mpr e.symm, mul_x]
  ring

omit [NeZero M] in
lemma count_nonneg (m : ℕ) (u : ZMod M) : 0 ≤ s.count m u * s.x :=
  mul_nonneg (by positivity) s.pos.le

variable {d : Type}

lemma loss (u : d → ZMod M) (b : Finset d) :
    1 - b.card * (4 * s.x) ≤ ∏ k ∈ b, ((s.count 1 (u k) : ℝ) * s.x) := by
  classical
  induction b using Finset.induction_on with
  | empty => simp
  | @insert k b hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (s.count_nonneg ..))
    linarith only [s.count_lower (u k), mul_le_mul_of_nonneg_right
      (s.count_upper 1 (u k)) (show 0 ≤ b.card * s.x from mul_nonneg (by positivity) s.pos.le)]

def cube (m : ℕ) (u : d → ZMod M) (i : ∀ k, Fin (s.count m (u k))) : RCell d where
  lo k := s.lo (u k) ((i k).val+m)
  side := s.x
  lo_nonneg _ := s.lo_nonneg ..
  end_le k := ((s.lt_count ..).mp (i k).isLt).trans
    (sub_le_self _ (mul_nonneg (by positivity) s.pos.le))
  side_pos := s.pos
  side_le := s.le
  rat := s.rat
  lo_rat k := by
    obtain ⟨q,e⟩ := s.rational
    refine ⟨q * ((i k).val + m + (u k).val / (M:ℚ)), ?_⟩
    push_cast
    rw [lo,e,Nat.cast_add]
    rfl

omit [NeZero M] in
lemma cube_apart (m : ℕ) (u : d → ZMod M) {i j} (e : i ≠ j) :
    (s.cube m u i).Apart (s.cube m u j) := by
  obtain ⟨k,h⟩ : ∃ k, (i k).val ≠ (j k).val := by
    by_contra! h
    exact e (funext fun k => Fin.ext (h k))
  exact ⟨k, (lt_or_gt_of_ne h).imp
    (fun h => s.lo_sep (u k) (Nat.add_lt_add_right h m))
    (fun h => s.lo_sep (u k) (Nat.add_lt_add_right h m))⟩

variable [Fintype d]
open scoped Classical

def index (m : ℕ) (u : d → ZMod M) :=
  Fintype.equivFin (∀ k, Fin (s.count m (u k)))

omit [NeZero M] in
lemma cube_vol (m : ℕ) (u : d → ZMod M) :
    ∑ i, (s.cube m u ((s.index m u).symm i)).vol =
      ∏ k, ((s.count m (u k) : ℝ) * s.x) := by
  simp [Cell.vol,cube,Finset.prod_mul_distrib,Fintype.card_pi]

def grid (m : ℕ) (u : d → ZMod M) : Tiling d where
  n := Fintype.card (∀ k, Fin (s.count m (u k)))
  q i := s.cube m u ((s.index m u).symm i)
  apart := fun {_ _} h => s.cube_apart _ _ ((s.index m u).symm.injective.ne h)
  bound := by
    rw [s.cube_vol]
    exact Finset.prod_le_one₀ (fun _ _ => s.count_nonneg ..) (fun _ _ => s.count_upper ..)

lemma volume (u : d → ZMod M) :
    1 - Fintype.card d * (4 * s.x) ≤ (s.grid 1 u).vol :=
  (s.loss u Finset.univ).trans_eq (s.cube_vol 1 u).symm

omit [NeZero M] in
lemma hit (u : d → ZMod M) (j : d → ℕ) (h : ∀ k, s.lo (u k) (j k) + s.x ≤ 1) :
    ∃ i, ∀ k, ((s.grid 0 u).q i).lo k = s.lo (u k) (j k) := by
  have hj (k) : j k < s.count 0 (u k) := by simpa [lt_count] using h k
  exact ⟨s.index 0 u (fun k => ⟨j k, hj k⟩), by simp [grid,cube]⟩

def Near (a : Scale) (δ θ : ℝ) : Prop :=
  |a.x - θ| ≤ δ/4 * θ

lemma translate {a : Scale} {θ δ η : ℝ} (hp : 0 < θ) (ha : a.Near δ θ)
    (mesh : 1 / (M : ℝ) < δ/4) (small : δ ≤ s.x) (he : δ ≤ η)
    (z : d → ℝ) (hz : ∀ k, 0 ≤ z k ∧ θ + z k ≤ 1) :
    ∃ v : d → ZMod M, ∀ u i, ∃ j,
      ((s.grid 1 u).q i).Nearby (((a.mul s).grid 0 (u + v)).q j) η θ z := by
  choose n hn hn' using (fun k => (a.mul s).round (M := M) (hz k).1)
  let y := fun k => (a.mul s).x * (n k / (M : ℝ))
  have meshPos : 0 < δ/4 := lt_trans (by have := posM (M := M); positivity) mesh
  have hi : a.x ≤ 2*θ := by
    linarith only [hp, (abs_le.mp ha).2, mul_le_mul_of_nonneg_right (small.trans s.le) hp.le]
  have error (k) : z k - y k ≤ (2*θ) * (δ/4) := by
    refine (sub_le_iff_le_add'.mpr (hn' k)).trans ?_
    exact mul_le_mul ((mul_le_of_le_one_right a.pos.le s.le).trans hi)
      mesh.le (div_nonneg zero_le_one posM.le) (by positivity)
  have close (k) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      |a.x * x + y k - (θ * x + z k)| < δ * θ := by
    have slope := (mul_le_of_le_one_right (abs_nonneg (a.x-θ)) hx').trans ha
    rw [← abs_of_nonneg hx, ← abs_mul] at slope
    have b := abs_le.mp slope
    have u : y k ≤ z k := hn k
    rw [abs_lt]
    constructor <;> linarith only [b.1,b.2,u,error k, mul_pos meshPos hp]
  let v := fun k => (n k : ZMod M)
  refine ⟨v, fun u i => ?_⟩
  let q := (s.grid 1 u).q i
  let f := (s.index 1 u).symm i
  have margin (k) : q.hi k ≤ 1 - s.x := by
    change s.lo (u k) ((f k).val + 1) + s.x ≤ _
    simpa only [Nat.cast_one,one_mul] using (s.lt_count ..).mp (f k).isLt
  choose j hj using (fun k => s.edge a (u k) (n k) ((f k).val+1))
  change ∀ k, (a.mul s).lo ((u+v) k) (j k) = a.x * q.lo k + y k at hj
  have hj' (k) : (a.mul s).lo ((u+v) k) (j k) + (a.mul s).x =
      a.x * q.hi k + y k := by
    rw [hj, mul_x, Cell.hi, show q.side = s.x from rfl]
    ring
  have top (k) := close k _ ((q.lo_nonneg k).trans (q.lo_lt k).le) (q.hi_le k)
  have inside (k) : (a.mul s).lo ((u+v) k) (j k) + (a.mul s).x ≤ 1 := by
    rw [hj']
    linarith only [(abs_lt.mp (top k)).2,
      mul_le_mul_of_nonneg_left (margin k) hp.le,
      (hz k).2, mul_le_mul_of_nonneg_right small hp.le]
  obtain ⟨b,e⟩ := (a.mul s).hit (u+v) j inside
  refine ⟨b,fun k => ?_⟩
  rw [Cell.hi, e]
  exact ⟨(hj k ▸ close k _ (q.lo_nonneg k) ((q.lo_lt k).le.trans (q.hi_le k))).trans_le
    (by gcongr), (hj' k ▸ top k).trans_le (by gcongr)⟩

open Real

private lemma near_of_log {δ θ : ℝ} (hd : 0 < δ) (hp : 0 < θ)
    (h : |log s.x-log θ| ≤ log (1+δ/4)) : s.Near δ θ := by
  have upper (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (k : log x - log y ≤ log (1+δ/4)) : x - y ≤ δ/4 * y := by
    rw [sub_le_iff_le_add, ← log_mul (by positivity) hy.ne',
      log_le_log_iff hx (by positivity)] at k
    linarith only [k]
  refine abs_le.mpr ⟨?_, upper _ _ s.pos hp (abs_le.mp h).2⟩
  rw [neg_le, neg_sub]
  rcases le_total s.x θ with e | e
  · refine (upper _ _ hp s.pos ?_).trans (mul_le_mul_of_nonneg_left e (by positivity))
    rw [← neg_sub, neg_le]
    exact (abs_le.mp h).1
  · exact (sub_nonpos.mpr e).trans (by positivity)

private lemma slice (h : ℝ) (hp : 0 < h) (x : ℝ) (n : ℕ) (hn : 0 < n)
    (lo : 0 ≤ x) (hi : x ≤ n*h) :
    ∃ j : Fin n, j.val*h ≤ x ∧ x ≤ (j.val+1:ℝ)*h := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases le_or_gt (n*h) x with k|k
    · exact ⟨Fin.last n, k, by simpa using hi⟩
    · have pos := Nat.cast_pos.mp (pos_of_mul_pos_left (lo.trans_lt k) hp.le)
      obtain ⟨j,e⟩ := ih pos k.le
      exact ⟨j.castSucc,e⟩

lemma representatives {δ : ℝ} (hd : 0 < δ) :
    ∃ (k : ℕ) (r : Window → Fin k → Scale),
      ∀ w θ, 0 < θ → w.has θ → ∃ j, (r w j).Near δ θ := by
  obtain ⟨n,step⟩ := exists_nat_one_div_lt (log_pos
    (show (1:ℝ)<1+δ/4 from lt_add_of_pos_right _ (by positivity)))
  let h : ℝ := 1 / (n+1)
  have pos : 0 < h := by unfold h; positivity
  have get (w : Window) (j : Fin (n+1)) : ∃ s : Scale,
      w.top - (j.val+1:ℝ)*h ≤ log s.x ∧ log s.x ≤ w.top-j.val*h := by
    obtain ⟨s,l,u⟩ := between (exp_pos (w.top - (j.val+1:ℝ)*h)).le
      (y := exp (w.top-j.val*h)) (exp_lt_exp.mpr (by linarith only [pos]))
      (exp_le_one_iff.mpr ((sub_le_self _ (by positivity)).trans w.nonpos))
    exact ⟨s, (le_log_iff_exp_le s.pos).mpr l.le, (log_le_iff_le_exp s.pos).mpr u.le⟩
  choose r hr using get
  refine ⟨_,r,?_⟩
  rintro w θ hp ⟨lo,hi⟩
  have fit : w.top-log θ ≤ ((n+1 : ℕ):ℝ)*h := by
    rw [Nat.cast_add,Nat.cast_one, mul_one_div_cancel (by positivity)]
    linarith only [lo]
  obtain ⟨j,l,u⟩ := slice h pos _ (n+1) (by omega) (sub_nonneg.mpr hi) fit
  obtain ⟨b,c⟩ := hr w j
  refine ⟨j, near_of_log _ hd hp (le_trans ?_ step.le)⟩
  change _ ≤ h
  exact abs_le.mpr ⟨by linarith only [l,b], by linarith only [u,c]⟩

end Scale
end Clash

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
