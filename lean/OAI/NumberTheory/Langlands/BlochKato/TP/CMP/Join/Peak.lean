module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Safe

/-!
# Uniform test geometry for pressure

One root with a very small pad, leaf pads given by softening the critical
window, and non-root faces filled in by large plateaus. All bounds and
horizon costs are uniform as the perturbation tends to zero.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

open Real

structure Peak (d : ℕ) where
  w : Win
  mass : w.mass = 1
  U : ℝ
  L : ℝ
  T : ℝ
  u : 1 ≤ U
  t : 1 ≤ T
  slope : 0 ≤ L
  bounds : w.Bounds U T
  lip (x y : ℝ) : |w x - w y| ≤ L * |x-y|

variable {d : ℕ}

namespace Peak
variable (C : Peak d)

theorem up : 0 < C.U := lt_of_lt_of_le zero_lt_one C.u
theorem tp : 0 < C.T := lt_of_lt_of_le zero_lt_one C.t

def cost : ℝ := exp 1 * (C.L + exp C.U)
def factor : ℝ := 8 * C.U * C.cost

theorem cost_pos : 0 < C.cost :=
  mul_pos (exp_pos _) (add_pos_of_nonneg_of_pos C.slope (exp_pos _))

theorem factor_pos : 0 < C.factor :=
  mul_pos (mul_pos (by norm_num) C.up) C.cost_pos

def hall : Hall := ⟨C.U,C.up,C.T,C.tp⟩

def cap := max (4*C.hall.rad (d+1)) (C.hall.roof (d+1))

theorem range {n} (l : n ≤ d+1) : 4*C.hall.rad n ≤ C.cap :=
  (mul_le_mul_of_nonneg_left (C.hall.grows l) (by norm_num)).trans (le_max_left ..)

theorem range_zero : C.U ≤ C.cap := by
  have base : C.hall.rad 0 = C.U := by simp [Hall.rad,hall]
  linarith [C.range (Nat.zero_le (d+1)),C.up]

theorem high {n} (l : n ≤ d+1) : C.hall.roof n ≤ C.cap :=
  (C.hall.rises l).trans (le_max_right ..)

theorem high_zero : C.T ≤ C.cap := C.high (Nat.zero_le (d+1))

theorem pos : 0 < C.cap := C.up.trans_le C.range_zero

theorem cap_w : C.w.Bounds C.cap C.cap :=
  C.bounds.mono C.range_zero C.high_zero

theorem cap_win {n} (l : n ≤ d+1) : (C.hall.win n).Bounds C.cap C.cap :=
  (C.hall.bounds n).mono (by linarith [C.range l,C.hall.rad_pos n]) (C.high l)

theorem short {w : Win} (g : w.Bounds C.cap C.cap) {h} (high : 2*C.cap < h) :
    w.Short h :=
  ⟨-C.cap,C.cap,by linarith,fun x hx ↦ abs_le.mp (g.range x hx)⟩

theorem boxes {s : Finset ℕ} {r : ℕ} {x : Box}
    (hr : r ∈ s) (many : 1 < s.card) (g : x ∈ (Fan.star s r hr C.w).mask) :
    C.hall.Fits 0 x s := by
  have a := (Fan.star_bounds hr C.bounds).box C.up.le many g
  have base : C.hall.rad 0 = C.U := by simp [Hall.rad,hall]
  apply a.mono Subset.rfl
  · rw [base]; linarith [C.up]
  · unfold Hall.reach; rw [base]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [C.up])) C.tp.le

end Peak

structure Trial (C : Peak d) (b : ℕ → ℝ) where
  e : ℝ
  γ : ℝ
  pos : 0 < e
  small : e < 1
  gap : C.factor * e / 2 < γ
  r : ℕ
  J : Finset ℕ
  ne : r ∉ J
  size : J.card = d
  root : b r = e^2
  leaf (i : ℕ) (hi : i ∈ J) : b i = 1-γ

variable {C : Peak d} {b : ℕ → ℝ}

namespace Trial

variable (W : Trial C b)

theorem gamma_pos : 0 < W.γ :=
  (div_pos (mul_pos C.factor_pos W.pos) (by norm_num)).trans W.gap

def I := insert W.r W.J

theorem card : W.I.card = d+1 := by rw [I,card_insert_of_notMem W.ne,W.size]

theorem bandwidth (i) (hi : i ∈ W.I) : b i ≤ 1 := by
  rcases mem_insert.mp hi with rfl|k
  · rw [W.root]; nlinarith [W.pos,W.small]
  · rw [W.leaf _ k]
    exact sub_le_self _ W.gamma_pos.le

def star := Fan.star W.I W.r (mem_insert_self ..) C.w

theorem leaves : W.star.leaves = W.J := erase_insert W.ne

def fan (s) (l : Play W.I s) : Fan :=
  if h : W.r ∈ s then Fan.star s W.r h C.w
  else C.hall.star (Hall.stage 0 W.I s) s l.1

theorem face (s l) : (W.fan s l).face = s := by unfold fan; split <;> rfl

theorem bound (s l) : (W.fan s l).Bounds C.cap C.cap := by
  unfold fan
  split
  · exact Fan.star_bounds _ C.cap_w
  · exact Fan.star_bounds _ (C.cap_win (by simpa [W.card] using Hall.stage_le 0 l))

def plan : FanPlan W.I where
  fan := W.fan
  face := W.face _
  anti {s t} p q sub := by
    rcases eq_or_ssubset_of_subset sub with rfl|lt
    · exact le_rfl
    unfold fan
    by_cases h : W.r ∈ s
    · rw [dite_eq_left h,dite_eq_left (sub h)]
      exact Fan.mk_le sub (fun _ _ ↦ le_rfl)
    rw [dite_eq_right h]
    split
    next k =>
      refine ⟨sub,fun _ hx ↦ C.hall.later (Hall.stage_gt ..) _ ?_⟩
      exact (C.boxes k (lt_of_le_of_lt p.1.card_pos (card_lt_card lt)) hx).mono sub le_rfl le_rfl
    exact C.hall.projects (Hall.stage_lt _ q lt) _ _ lt

def rank (s : Finset ℕ) : ℕ := if W.r ∈ s then d+1 else s.card

theorem rank_le (s) (p : Play W.I s) : W.rank s ≤ d+1 := by
  unfold rank; split
  · exact le_rfl
  exact (card_le_card p.sub).trans W.card.le

theorem rank_mono {s t} (p : Play W.I s) (q : Play W.I t) (sub : s ⊆ t) :
    W.rank s ≤ W.rank t ∧
    ((W.fan t q).root ≠ (W.fan s p).root → W.rank s < W.rank t) := by
  rcases eq_or_ssubset_of_subset sub with rfl|lt
  · simp
  by_cases h : W.r ∈ s
  · simp [rank,fan,h,sub h,Fan.star]
  have g : W.rank s < W.rank t := by
    apply lt_of_lt_of_le (b := t.card)
    · simpa [rank,h] using card_lt_card lt
    unfold rank; split
    · exact (card_le_card q.sub).trans W.card.le
    exact le_rfl
  exact ⟨g.le,fun _ ↦ g⟩

variable {h : ℝ}

theorem brief (high : 2*C.cap < h) : Brief W.plan h :=
  fun s p i hi ↦ C.short (W.bound s p i hi) high

/-- Scalar estimate to fit a pair under the rooted window.
`z` is the time of the root; `y` that of the leaf. -/
private theorem scalar (y z a p : ℝ)
    (range : |y| ≤ C.U) (center : |z| ≤ W.e)
    (leaf : a + C.cost * W.e < C.w y) (root : p ≤ W.e) :
    a + exp (-(y-z)) * p < C.w (y-z) := by
  have fee : exp (-(y-z)) * p ≤ exp 1 * exp C.U * W.e :=
    (mul_le_mul_of_nonneg_left root (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (by
        rw [← exp_add]
        apply exp_le_exp.mpr
        linarith [(abs_le.mp range).1,(abs_le.mp center).2,W.small]) W.pos.le)
  have lip := (abs_le.mp (C.lip y (y-z))).2
  rw [sub_sub_cancel] at lip
  have loss : C.w y - C.w (y-z) ≤ exp 1 * C.L * W.e :=
    lip.trans (mul_le_mul (le_mul_of_one_le_left C.slope (Real.one_le_exp (by norm_num)))
      center (abs_nonneg _) (mul_nonneg (exp_pos _).le C.slope))
  unfold Peak.cost at leaf
  linarith only [fee,loss,leaf]

/-- The trial is firm with pad size uniformly bounded. -/
theorem spring (high : 2*C.cap < h) :
    Nonempty (Spring W.plan.plan b h C.cap) := by
  have e := W.pos
  obtain ⟨u,m,_,r⟩ := Win.pad (-W.e) W.e W.e (W.e^2) h
    (by linarith) W.pos (by nlinarith)
    (by linarith [C.range_zero,C.u,W.small])
  obtain ⟨v,le,gap,mv⟩ := C.w.soften C.up.le C.bounds.range (mul_pos C.cost_pos W.pos)
  let pad i := if i = W.r then u else v
  have range (i) : (pad i).Bounds C.U C.T := by
    unfold pad
    split
    · constructor
      · exact fun t p ↦ abs_le.mpr (by
          constructor <;> linarith [(r t p).1,(r t p).2.1,W.small,C.u])
      · intro t
        rcases le_or_gt (u t) 0 with p|p
        · exact p.trans C.tp.le
        exact (r t p).2.2.trans (W.small.le.trans C.t)
    exact ⟨fun t p ↦ C.bounds.range t (p.trans_le (le _)),
      fun t ↦ (le t).trans (C.bounds.high t)⟩
  have cap i := (range i).mono C.range_zero C.high_zero
  refine ⟨pad, firm_plan _ (fun i _ ↦ C.short (cap i) high) ?_ ?_, fun i _ ↦ cap i⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|k
    · simpa [W.root,pad]
    rw [W.leaf i k]
    have ne : i ≠ W.r := ne_of_mem_of_not_mem k W.ne
    simp only [pad, ite_eq_right ne]
    rw [C.mass] at mv
    have g := W.gap
    unfold Peak.factor at g
    linarith only [g,mv]
  · intro s p x t g
    have span i (hi : i ∈ s) : |x.t i - t| ≤ C.U :=
      (range i).range _ ((x.pos i).trans (g i hi))
    change x ∈ (W.fan s p).mask
    unfold fan
    split
    next hr =>
      have z := g W.r hr
      simp only [pad, ↓reduceIte] at z
      obtain ⟨l,q,k⟩ := r _ ((x.pos _).trans z)
      intro i hi
      obtain ⟨ne,a⟩ := mem_erase.mp hi
      have y : x.a i < v (x.t i - t) := by
        simpa only [pad, ite_eq_right (show i ≠ W.r from ne)] using g i a
      have s := W.scalar _ _ _ _ (span i a)
        (abs_le.mpr ⟨l.le,q.le⟩)
        ((add_lt_add_left y _).trans_le (gap _ ((x.pos _).trans y)))
        (z.le.trans k)
      rw [sub_sub_sub_cancel_right] at s
      exact s
    apply C.hall.later (Hall.stage_gt ..)
    constructor
    · intro i hi j hj
      have base : C.hall.rad 0 = C.U := by simp [Hall.rad,Peak.hall]
      rw [base,Box.lag,abs_le]
      constructor <;> linarith [abs_le.mp (span i hi),abs_le.mp (span j hj),C.up]
    · exact fun i hi ↦ (g i hi).le.trans (((range i).high _).trans (C.hall.le_reach 0))

end Trial
end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
