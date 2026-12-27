module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Core

/-!
# Two-stage removal: auxiliary window geometry

`Guard` = coverage of a path through an attachment.
`Reach` = coverage across a change of center.
If an arrow exists, adding an auxiliary spoke to both
stars only requires Reach for the added spoke.

For the Rope branch pattern (attachment has a near
window) we explicitly give auxiliary windows, both
before and after recentering; see `branch`, `boost`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open P3.Stars P4


def Guard (A B D : Window) : Prop :=
  ∀ x y, 0 < A x → 0 < B y →
    Real.exp (-y) * A x + B y ≤ D (x+y)

def Through (A B D : Window) : Prop :=
  ∀ x y, 0 < A x → 0 < B y →
    Real.exp (x-y) * A x + B y ≤ D (y-x)


lemma Guard.mono {A B D D' : Window} (h : Guard A B D) (le : D ≤ D') :
    Guard A B D' :=
  fun _ _ hx hy => (h _ _ hx hy).trans (le _)

variable {p : Aster ℝ Unit → Prop} {a b : Slice.Test p}

/-- Extending the source (center c) with a spoke U, the
target b with a spoke V. -/
structure Reach (c : ℝ) (b : Slice.Test p) (U V : Window) : Prop where
  same : c = b.center → V ≤ U
  move : c ≠ b.center → Through (b.wind c) V U

lemma Reach.stationary {c} {U V : Window}
    (e : c = b.center) (h : V ≤ U) : Reach c b U V :=
  ⟨fun _ => h, fun ne => (ne e).elim⟩

lemma Reach.moving {c} {U V : Window}
    (e : c ≠ b.center) (h : Through (b.wind c) V U) : Reach c b U V :=
  ⟨fun eq => (e eq).elim, fun _ => h⟩

lemma Reach.graft {c j} {U V : Window} (h : Reach c a U V)
    (g : a.Graft b j) (m : c ∈ a.face) : Reach c b U V where
  same e := h.same (e.trans g.center)
  move e := by
    have l : a.Leaf c := ⟨m, fun he => e (he.trans g.center.symm)⟩
    rw [g.wind l]
    exact h.move l.2

private def thickness (x : Box ℝ Unit) (c i : ℝ) :=
  x.a i + Real.exp (x.t c - x.t i) * x.a c


private lemma thin {x : Box ℝ Unit} (hx : x ∈ b.val.mask)
    {c i} (cm : c ∈ b.face) (hi : b.Leaf i)
    {U} (h : Reach c b U (b.wind i)) :
    thickness x c i < U (x.t i - x.t c) := by
  by_cases e : c = b.center
  · subst c
    exact (hx.2 _ hi).trans_le (h.same rfl _)
  have l : b.Leaf c := ⟨cm,e⟩
  have est {j} (k : b.Leaf j) : x.a j < b.wind j (x.t j - x.t b.center) :=
    lt_trans (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (hx.1 _ b.mem))) (hx.2 _ k)
  have H := h.move e _ _
    ((hx.1 _ cm).trans (est l)) ((hx.1 _ hi.1).trans (est hi))
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, add_comm] at H
  exact (add_lt_add (est hi) (mul_lt_mul_of_pos_left (est l) (Real.exp_pos _))).trans_le H

lemma Reach.graft_le {j} {a' b'} (u : a.Graft a' j)
    (v : b.Graft b' j) (le : a ≤ b)
    (h : Reach a.center b (a'.wind j) (b'.wind j)) : a' ≤ b' := by
  have sub : a'.face ⊆ b'.face := by
    rw [u.face,v.face]
    exact Finset.insert_subset_insert _ le.1
  refine ⟨sub,fun x hx => ⟨fun i hi => hx.1 i (sub hi), fun i hi => ?_⟩⟩
  change thickness x a'.center i < a'.wind i (x.t i - x.t a'.center)

  rw [u.center]
  rcases Finset.mem_insert.mp (show i ∈ insert j a.face from u.face ▸ hi.1) with eq|hi'
  · subst j
    have cm : a.center ∈ b.face := le.1 a.mem
    have l : b'.Leaf i := ⟨sub hi.1, fun e =>
      (ne_of_mem_of_not_mem b.mem v.fresh) (e.trans v.center).symm⟩
    exact thin hx (v.restrict.sub cm) l (h.graft v cm)
  · have l : a.Leaf i := ⟨hi',fun e => hi.2 (e.trans u.center.symm)⟩
    rw [u.wind l]
    exact (le.2 (v.le.2 hx)).2 i l

/-- Basic geometry of a change-of-center arrow. -/
structure Swing (a b : Slice.Test p) : Prop where
  ne : a.center ≠ b.center
  sub : a.face ⊆ b.face
  rev : b.center ∈ a.face → ∀ x, 0 < b.wind a.center x →
    Real.exp x * b.wind a.center x ≤ a.wind b.center (-x)
  pair i : a.Leaf i → i ≠ b.center →
    Through (b.wind a.center) (b.wind i) (a.wind i)

lemma Swing.le (h : Swing a b) : a ≤ b := by
  refine ⟨h.sub,fun x hx => ⟨fun i hi => hx.1 i (h.sub hi),fun i hi => ?_⟩⟩
  by_cases e : i = b.center
  · subst i
    have l : b.Leaf a.center := ⟨h.sub a.mem, h.ne⟩
    have k : thickness x b.center a.center < b.wind a.center (x.t a.center - x.t b.center) :=
      hx.2 _ l
    have H := h.rev hi.1 (x.t a.center - x.t b.center) (b.val.positive hx _ l)

    have K := (mul_lt_mul_of_pos_left k (Real.exp_pos _)).trans_le H
    rw [neg_sub, thickness, mul_add, ← mul_assoc, ← Real.exp_add,
      sub_add_sub_cancel, sub_self, Real.exp_zero, one_mul, add_comm] at K
    exact K
  · exact thin hx (h.sub a.mem) ⟨h.sub hi.1,e⟩ (.moving h.ne (h.pair _ hi e))


namespace Horizon

variable (h : Horizon)

/-- Window in the auxiliary spot. -/
structure Knot (h : Horizon) where
  w : Window
  short : h.P.Small w

lemma short_head : h.P.Small (h.W .head) :=
  ⟨_,_, by rw [P_T]; linarith [h.large], fun _ _ hx => h.shape.head_spec hx⟩

lemma short_exit : h.P.Small (h.W .exit) :=
  ⟨_,_, by rw [P_T]; linarith [h.large], fun _ _ hx => h.shape.exit_spec hx⟩

lemma short_V : h.P.Small h.shape.V :=
  ⟨_,_, by rw [P_T]; linarith [h.large], fun _ _ hx => h.shape.V_spec hx⟩

lemma short_Y : h.P.Small h.shape.Y :=
  ⟨_,_, by rw [P_T]; linarith [h.large], fun _ _ hx => h.shape.Y_spec hx⟩

def head : Knot h := ⟨_,h.short_head⟩
def middle : Knot h := ⟨_,h.short_Y⟩

lemma end_tail : Guard (h.W .head) (h.W .tail) h.P.F := by
  intro x y hx hy
  have k := h.shape.head_spec hx
  have fine := h.shape.end_tail k.1 le_rfl k.2
  exact (fine.guard (by constructor <;> linarith [h.inv_T_pos]) hx hy).trans (fine.le _)

lemma middle_tail : Guard h.middle.w (h.W .tail) h.shape.V := by
  intro x y hx hy
  have k := h.shape.Y_spec hx
  have fine := h.shape.probe_tail k.1 le_rfl k.2
  exact (fine.guard (by constructor <;> linarith [h.inv_T_pos]) hx hy).trans (fine.le _)


def wetGate : Rack.Gate :=
  padGate (2*h.T - 3) (4*h.T)

lemma middle_head : Guard (h.wetGate.wind h.shape.V) (h.W .head) h.middle.w := by
  intro x y hx hy
  obtain ⟨a,b⟩ := padGate_bound hx
  have le := h.wetGate.wind_le h.shape.V x
  have fine := h.shape.probe_head le_rfl (by linarith [h.large]) le_rfl
  exact (add_le_add (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le) le_rfl).trans
    ((fine.guard (by constructor <;> linarith [h.inv_T_pos]) (hx.trans_le le) hy).trans (fine.le _))

namespace Aux

structure Profile where
  a : ℝ
  m : ℝ
  c : ℝ
  d : ℝ
  lo : 0 < a
  pos : 0 < m
  len : c+d ≤ 100

def P : Profile := ⟨80,1,6,1,by norm_num,by norm_num,by norm_num⟩
def Q : Profile := ⟨500,10000,8,8,by norm_num,by norm_num,by norm_num⟩

namespace Profile
open Rope (width width_pos)
variable (k : ℕ) (s : Profile)

def shape (x : ℝ) := h.P.scale * (s.a + s.m * width k * Real.exp (-x))

lemma shape_pos (x : ℝ) : 0 < s.shape h k x := by
  have := s.pos
  have := width_pos k
  exact mul_pos h.P.scale_pos (add_pos s.lo (by positivity))


def w : Window where
  toFun x := s.shape h k x * Window.plateau (0.01*h.T-s.c) (0.03*h.T+s.d) 1 x
  nonneg' _ := mul_nonneg (s.shape_pos ..).le (Window.nonneg ..)
  smooth' := ContDiff.mul (by unfold shape; fun_prop) (Window.smooth _)
  compact' := (Window.compact _).mul_left

lemma loc {x} (hx : 0 < s.w h k x) :
    x ∈ Set.Icc (0.01*h.T-s.c-1) (0.03*h.T+s.d+1) :=
  Set.Ioo_subset_Icc_self ((Window.plateau_pos zero_lt_one).mp
    (pos_of_mul_pos_right hx (s.shape_pos ..).le))

lemma upper (x) : s.w h k x ≤ s.shape h k x :=
  mul_le_of_le_one_right (s.shape_pos ..).le (Window.plateau_le_one ..)

lemma eq {x} (hx : x ∈ Set.Icc (0.01*h.T-s.c) (0.03*h.T+s.d)) :
    s.w h k x = s.shape h k x :=
  (congrArg (s.shape h k x * ·) (Window.plateau_one zero_lt_one hx)).trans (mul_one _)

def knot : Knot h :=
  ⟨_,_,_, by rw [P_T]; linarith [s.len,h.large], fun _ _ hx => s.loc h k hx⟩

end Profile
end Aux

def branch (k : ℕ) : Knot h := Aux.P.knot h k
def boost (k : ℕ) : Knot h := Aux.Q.knot h k

variable (k : ℕ)
open Rope (width width_pos)

private lemma transmit {x y A B B' E F G C W V : ℝ}
    (U : E ≤ h.P.scale * (A + W * Real.exp (-x)))
    (D : F ≤ h.P.scale * B)
    (Z : h.P.scale * (C + V * Real.exp (-(x+y))) ≤ G)
    (H : A * Real.exp (-y) ≤ B') (J : B' + B ≤ C) (K : W ≤ V) :
    Real.exp (-y) * E + F ≤ G := by
  calc
    _ ≤ Real.exp (-y) * (h.P.scale * (A + W * Real.exp (-x))) + h.P.scale * B :=
      add_le_add (mul_le_mul_of_nonneg_left U (Real.exp_pos _).le) D
    _ = h.P.scale * ((A * Real.exp (-y) + B) + W * Real.exp (-(x+y))) := by
      rw [neg_add, Real.exp_add]; ring
    _ ≤ G := le_trans (mul_le_mul_of_nonneg_left
      (add_le_add ((add_le_add H le_rfl).trans J)
        (mul_le_mul_of_nonneg_right K (Real.exp_pos _).le)) h.P.scale_pos.le) Z

lemma branch_head : Guard (h.P.near k) (h.W .head) (h.branch k).w := by
  intro x y hx hy
  obtain ⟨u,v⟩ := (h.P.near_pos _ _).mp hx
  obtain ⟨a,b⟩ := h.shape.head_spec hy

  refine h.transmit (C := 80) (V := 1 * width k) (B' := 1)
    (h.P.near_le k x) (h.shape.head_hi y)
    (Aux.P.eq h k ?_).ge ?_ (by norm_num) (one_mul _).ge
  · dsimp [Aux.P]
    constructor <;> linarith
  · rw [one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith [h.large])


lemma branch_tail : Guard (h.branch k).w (h.W .tail) (h.P.full k) := by
  intro x y hx hy
  obtain ⟨a,b⟩ := Aux.P.loc h k hx
  dsimp [Aux.P] at a b
  obtain ⟨u,v⟩ := h.shape.tail_spec hy
  refine h.transmit (B' := 0.1)
    (Aux.P.upper h k _) (h.shape.tail_hi _)
    (h.P.full_eq k ?_).ge ?_ (by norm_num) (one_mul _).le
  · rw [P_T]
    constructor <;> linarith [h.large]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    dsimp [Aux.P]
    linarith [h.large, Real.add_one_le_exp y]

lemma boost_head : h.W .head ≤ (h.boost k).w := by
  intro x
  obtain hx|hx := le_or_gt (h.W .head x) 0
  · exact hx.trans (Window.nonneg ..)
  obtain ⟨a,b⟩ := h.shape.head_spec hx
  refine (h.shape.head_hi x).trans (le_trans ?_ (Aux.Q.eq h k ?_).ge)
  · apply mul_le_mul_of_nonneg_left _ h.P.scale_pos.le
    have := width_pos k
    dsimp [Aux.Q]
    exact le_trans (by norm_num : (40 : ℝ) ≤ 500) (le_add_of_nonneg_right (by positivity))
  · dsimp [Aux.Q]
    constructor <;> linarith

lemma boost_tail {B : Window}
    (hw : ∀ z ∈ Set.Icc 0 h.P.T,
      h.P.scale * (1000000 * width k * Real.exp (-z) + 1000) ≤ B z) :
    Guard (h.boost k).w (h.W .tail) B := by
  intro x y hx hy

  obtain ⟨a,b⟩ := Aux.Q.loc h k hx
  dsimp [Aux.Q] at a b
  obtain ⟨u,v⟩ := h.shape.tail_spec hy
  refine h.transmit (B' := 500) (V := 1000000 * width k) (C := 1000)
    (Aux.Q.upper h k _) (h.shape.tail_hi _) ?_ ?_ (by norm_num)
    (mul_le_mul_of_nonneg_right (by norm_num [Aux.Q]) (width_pos _).le)
  · rw [add_comm]
    apply hw
    rw [P_T]
    constructor <;> linarith [h.large]
  · exact mul_le_of_le_one_right (by norm_num [Aux.Q])
      (Real.exp_le_one_iff.mpr (by linarith [h.large]))

private lemma exp_lower {x : ℝ} (hx : -6 ≤ x) : 2 ≤ 10000 * Real.exp x := by
  have q := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.75)
    (show (0.75 : ℝ) ≤ Real.exp (-0.25) from
      le_trans (by norm_num) (Real.add_one_le_exp _)) 24
  rw [← Real.exp_nat_mul] at q
  have r := q.trans (Real.exp_le_exp.mpr (show (↑(24:ℕ) : ℝ) * (-0.25) ≤ x from
    le_trans (by norm_num) hx))
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left r (by norm_num))


lemma boost_reach : Through (h.P.near k) (h.branch k).w (h.boost k).w := by
  intro x y hx hy
  obtain ⟨a,b⟩ := (h.P.near_pos _ _).mp hx
  obtain ⟨u,v⟩ := Aux.P.loc h k hy
  dsimp [Aux.P] at u v
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.P.near_le k x) (Real.exp_pos _).le)
      (Aux.P.upper h k _)).trans (le_trans ?_ (Aux.Q.eq h k ?_).ge)
  · dsimp [Rope.Config.plane,Aux.Profile.shape,Aux.P,Aux.Q]
    rw [mul_left_comm, ← mul_add, neg_sub]
    apply mul_le_mul_of_nonneg_left _ h.P.scale_pos.le
    have e : Real.exp (x-y) * Real.exp (-x) = Real.exp (-y) := by
      rw [← Real.exp_add, show x-y + -x = -y by ring]
    calc
      _ = (Real.exp (x-y) + 80) + 2 * (width k * Real.exp (-y)) := by rw [← e]; ring
      _ ≤ 500 + (10000 * Real.exp x) * (width k * Real.exp (-y)) := by
        apply add_le_add
        · have q : Real.exp (x-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.large])
          linarith
        · exact mul_le_mul_of_nonneg_right (exp_lower (by linarith))
            (mul_nonneg (width_pos _).le (Real.exp_pos _).le)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  · dsimp [Aux.Q]
    constructor <;> linarith


lemma injective_near : Function.Injective h.P.near := by
  intro i j e
  have k := (h.P.near_eq i (s := 0) (by constructor <;> norm_num)).symm
  rw [e, h.P.near_eq j (by constructor <;> norm_num)] at k
  simp only [Rope.Config.plane, width, neg_zero, Real.exp_zero, mul_one,
    mul_right_inj' h.P.scale_pos.ne', add_right_inj, mul_right_inj' (by norm_num : (10:ℝ) ≠ 0)] at k
  exact (pow_right_strictMono₀ (by norm_num)).injective k

/-! ### Broad spokes for a change from attachment to probe -/

/-- A broad window D on each ordinary leaf when centered at the
attachment; U the local y-spoke. We arrange this after one
extra sector clip. -/
structure Wide (h : Horizon) (A : Window) (U D : Knot h) : Prop where
  le : h.P.F ≤ D.w
  head : h.W .head ≤ U.w
  tail : Guard U.w (h.W .tail) D.w
  aux : Through A h.shape.Y U.w
  ordinary : Through A h.shape.V D.w

private lemma max_width (w : Window) : ∃ C, ∀ x, w x ≤ C := by
  obtain ⟨C,hC⟩ := w.compact.exists_bound_of_continuous w.smooth.continuous
  exact ⟨_,fun x => (Real.le_norm_self _).trans (hC x)⟩


private lemma broad {L R : ℝ} (len : R-L+2 < 5*h.T) (A B E : Window) (c : ℝ)
    (through : ∀ x y, 0 < A x → 0 < B y → y-x ∈ Set.Icc L R)
    (inc : ∀ x, 0 < E x → x ∈ Set.Icc L R) :
    ∃ D : Knot h, E ≤ D.w ∧ Through A B D.w ∧
      (∀ x ∈ Set.Icc L R, c ≤ D.w x) ∧ (∀ x, 0 < D.w x → x ∈ Set.Icc (L-1) (R+1)) := by
  obtain ⟨a,ha⟩ := max_width A
  obtain ⟨b,hb⟩ := max_width B
  obtain ⟨d,hd⟩ := max_width E
  let M := max 0 (max (max d (Real.exp (-L) * a + b)) c)
  let w : Window :=
    ⟨fun x => M * Window.plateau L R 1 x,
      fun _ => mul_nonneg (le_max_left ..) (Window.nonneg ..),
      contDiff_const.mul (Window.smooth _),
      (Window.compact _).mul_left⟩
  have top {x} (hx : x ∈ Set.Icc L R) : w x = M :=
    (congrArg (M * ·) (Window.plateau_one zero_lt_one hx)).trans (mul_one _)
  have loc x (hx : 0 < w x) : _ :=
    Set.Ioo_subset_Icc_self ((Window.plateau_pos zero_lt_one).mp
      (pos_of_mul_pos_right hx (le_max_left ..)))
  have small : h.P.Small w := ⟨_,_, by rw [P_T]; linarith, fun _ => loc⟩

  have ⟨⟨Hd,H⟩,Hc⟩ : (d ≤ M ∧ Real.exp (-L) * a + b ≤ M) ∧ c ≤ M := by
    rw [← max_le_iff, ← max_le_iff]
    exact le_max_right ..
  refine ⟨⟨w,small⟩, ?_, fun x y hx hy => ?_, fun x hx => Hc.trans (top hx).ge,loc⟩
  · intro x
    obtain p|p := le_or_gt (E x) 0
    · exact p.trans (Window.nonneg ..)
    · exact (hd x).trans (Hd.trans (top (inc x p)).ge)
  · have k := through _ _ hx hy
    exact (add_le_add
      (mul_le_mul (Real.exp_le_exp.mpr (by linarith [k.1])) (ha x) hx.le (Real.exp_pos _).le)
      (hb y)).trans (H.trans (top k).ge)


lemma exists_wide (A : Window) {p q : ℝ}
    (hp : p ≤ 4*h.T+2) (hq : 2*h.T-4 ≤ q) (gap : q-p ≤ 1.5*h.T)
    (loc : ∀ {x}, 0 < A x → x ∈ Set.Icc p q) :
    ∃ U D, h.Wide A U D := by
  have ht := h.large
  obtain ⟨U,head,aux,-,bnd⟩ := h.broad (L := 2*h.T-4-q) (R := 4.04*h.T+2-p)
    (by linarith) A h.shape.Y (h.W .head) 0
    (by
      intro _ _ hx hy
      obtain ⟨a,b⟩ := loc hx
      obtain ⟨u,v⟩ := h.shape.Y_spec hy
      constructor <;> linarith)
    (by
      intro _ hx
      obtain ⟨a,b⟩ := h.shape.head_spec hx
      constructor <;> linarith)
  obtain ⟨m,hm⟩ := max_width U.w
  obtain ⟨d,hd⟩ := max_width (h.W .tail)
  obtain ⟨D,le,ord,hi,-⟩ := h.broad (L := 2*h.T-4-q) (R := 5*h.T+3-p)
    (by linarith) A h.shape.V h.P.F (m+d)
    (by
      intro _ _ hx hy
      obtain ⟨a,b⟩ := loc hx
      obtain ⟨u,v⟩ := h.shape.V_spec hy
      constructor <;> linarith)

    (by
      intro _ hx
      obtain ⟨a,b⟩ := (h.shape.F_spec hx).1
      constructor <;> linarith)
  refine ⟨U,D,le,head,fun x y hx hy => ?_,aux,ord⟩
  obtain ⟨a,b⟩ := bnd x hx
  obtain ⟨u,v⟩ := h.shape.tail_spec hy
  exact (add_le_add
    ((mul_le_of_le_one_left hx.le (Real.exp_le_one_iff.mpr (by linarith))).trans (hm x))
    (hd y)).trans (hi _ (by constructor <;> linarith))

end Horizon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
