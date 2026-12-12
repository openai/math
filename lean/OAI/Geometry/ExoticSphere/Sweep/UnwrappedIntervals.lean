import OAI.Geometry.LittleDisks

/-!
Use real lifts of angular intervals to compare local sweep values across overlapping gaps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Sweep
open Set Function

def Interval := LittleDisks.Homothety ℝ

namespace Interval

instance : Group Interval := inferInstanceAs (Group (LittleDisks.Homothety ℝ))

abbrev scale (i : Interval) : LittleDisks.Homothety ℝ := i

variable {i j k : Interval}

lemma ext (l : i.lo = j.lo) (h : i.hi = j.hi) : i = j := LittleDisks.Homothety.ext_real l h

def join (a b : ℝ) (h : a < b) : Interval :=
  (⟨(a+b)/2, (b-a)/2, by linarith⟩ : LittleDisks.Homothety ℝ)

lemma join_lo (a b : ℝ) (h) : (join a b h).lo = a := by
  erw [LittleDisks.Homothety.lo_eq]; show (a+b)/2 - (b-a)/2 = _; ring

lemma join_hi (a b : ℝ) (h) : (join a b h).hi = b := by
  erw [LittleDisks.Homothety.hi_eq]; show (a+b)/2 + (b-a)/2 = _; ring

lemma one_f (x : ℝ) : (1 : Interval).f x = x := LittleDisks.Homothety.one_f _

lemma mul_f (i j : Interval) (x : ℝ) : (i*j).f x = i.f (j.f x) := i.scale.mul_f j x

lemma one_lo : (1 : Interval).lo = -1 := one_f _

lemma one_hi : (1 : Interval).hi = 1 := one_f _

lemma mul_lo (i j : Interval) : (i*j).lo = i.f j.lo := mul_f ..

lemma mul_hi (i j : Interval) : (i*j).hi = i.f j.hi := mul_f ..

instance : PartialOrder Interval where
  le i j := j.lo ≤ i.lo ∧ i.hi ≤ j.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ a b := ⟨b.1.trans a.1, a.2.trans b.2⟩
  le_antisymm _ _ a b := ext (b.1.antisymm a.1) (a.2.antisymm b.2)

lemma le_iff : i ≤ j ↔ j.lo ≤ i.lo ∧ i.hi ≤ j.hi := Iff.rfl

lemma core_mono (h : i ≤ j) : i.openBall ⊆ j.openBall := by
  rw [i.openBall_real, j.openBall_real]
  exact Ioo_subset_Ioo h.1 h.2

lemma mul_le_iff : i*j ≤ i*k ↔ j ≤ k := by
  rw [le_iff, mul_lo, mul_lo, mul_hi, mul_hi, i.mono.le_iff_le, i.mono.le_iff_le, le_iff]

lemma mul_le (i : Interval) (h : j ≤ k) : i*j ≤ i*k := mul_le_iff.mpr h

lemma mul_le_self (i : Interval) {j : Interval} (h : j ≤ 1) : i*j ≤ i :=
  (mul_le i h).trans_eq (mul_one _)

lemma inv_le (h : i ≤ j) : j⁻¹*i ≤ 1 := (mul_le j⁻¹ h).trans_eq (inv_mul_cancel _)

instance : Max Interval where
  max i j := join (min i.lo j.lo) (max i.hi j.hi)
    ((min_le_left ..).trans_lt (i.lo_lt_hi.trans_le (le_max_left ..)))

lemma hull_lo (i j : Interval) : (i ⊔ j).lo = min i.lo j.lo := join_lo ..

lemma hull_hi (i j : Interval) : (i ⊔ j).hi = max i.hi j.hi := join_hi ..

instance : SemilatticeSup Interval where
  sup := max
  le_sup_left i j := by
    rw [le_iff, hull_lo, hull_hi]
    exact ⟨min_le_left .., le_max_left ..⟩
  le_sup_right i j := by
    rw [le_iff, hull_lo, hull_hi]
    exact ⟨min_le_right .., le_max_right ..⟩
  sup_le i j k h g := by
    rw [le_iff, hull_lo, hull_hi]
    exact ⟨le_min h.1 g.1, max_le h.2 g.2⟩

lemma mul_sup (i j k : Interval) : i * (j ⊔ k) = i*j ⊔ i*k := by
  refine le_antisymm ?_ (sup_le (mul_le _ le_sup_left) (mul_le _ le_sup_right))
  rw [← mul_le_iff (i := i⁻¹), inv_mul_cancel_left]
  apply sup_le <;> rw [← mul_le_iff (i := i), mul_inv_cancel_left]
  · exact le_sup_left
  · exact le_sup_right

/-- Strictly to the left. -/
def Before (i j : Interval) : Prop := i.hi < j.lo

lemma Before.before (h : i.Before j) : i.hi < j.lo := h

lemma Before.trans (h : i.Before j) (g : j.Before k) : i.Before k :=
  h.before.trans (j.lo_lt_hi.trans g)

lemma Before.left (h : i.Before j) (a : k ≤ i) : k.Before j := a.2.trans_lt h

lemma Before.right (h : i.Before j) (a : k ≤ j) : i.Before k := h.before.trans_le a.1

lemma Before.mono {l} (h : i.Before j) (a : k ≤ i) (b : l ≤ j) : k.Before l := (h.left a).right b

lemma Before.mul (h : i.Before j) (k : Interval) : (k*i).Before (k*j) := by
  rw [Before, mul_hi, mul_lo]; exact k.mono h

lemma Before.supL (h : i.Before k) (g : j.Before k) : (i ⊔ j).Before k := by
  rw [Before, hull_hi]; exact max_lt h g

lemma Before.supR (h : i.Before j) (g : i.Before k) : i.Before (j ⊔ k) := by
  rw [Before, hull_lo]; exact lt_min h g

lemma Before.lo (h : i.Before j) : (i ⊔ j).lo = i.lo := by
  rw [hull_lo, min_eq_left (i.lo_lt_hi.trans h).le]

lemma Before.hi (h : i.Before j) : (i ⊔ j).hi = j.hi := by
  rw [hull_hi, max_eq_right (h.before.trans j.lo_lt_hi).le]

lemma Before.between (h : i.Before j) (g : j.Before k) : j ≤ i ⊔ k := by
  rw [le_iff, (h.trans g).lo, (h.trans g).hi]
  exact ⟨(i.lo_lt_hi.trans h).le, (g.before.trans k.lo_lt_hi).le⟩

lemma Before.disjoint (h : i.Before j) : Disjoint i.openBall j.openBall := by
  rw [i.openBall_real, j.openBall_real]
  exact disjoint_left.mpr fun _ a b => (a.2.trans h).not_gt b.1

lemma inside {a b : ℝ} (h : a < b) : ∃ i : Interval, a < i.lo ∧ i.hi < b := by
  obtain ⟨x, hx, h⟩ := exists_between h
  obtain ⟨y, hy, h⟩ := exists_between h
  exact ⟨join x y hy, by rwa [join_lo], by rwa [join_hi]⟩

private def mix (a b : ℝ) (t : unitInterval) : ℝ := (1 - t.1) * a + t.1 * b

private lemma mix_le {a b c d : ℝ} (l : a ≤ c) (r : b ≤ d) (t) : mix a b t ≤ mix c d t :=
  add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr t.prop.2))
    (mul_le_mul_of_nonneg_left r t.prop.1)

private lemma mix_lt {a b c d : ℝ} (l : a < c) (r : b < d) (t) : mix a b t < mix c d t := by
  rcases t.prop.1.eq_or_lt with h|h
  · simpa [mix, h.symm]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr t.prop.2))
    (mul_lt_mul_of_pos_left r h)

def move (i j : Interval) (t : unitInterval) : Interval :=
  (⟨mix i.c j.c t, mix i.r j.r t, by simpa [mix] using mix_lt i.pos j.pos t⟩ :
      LittleDisks.Homothety ℝ)

lemma move_f (i j : Interval) (t) (x : ℝ) :
    (i.move j t).f x = (1 - t.1) * i.f x + t.1 * j.f x := by
  unfold LittleDisks.Homothety.f
  dsimp only [move, mix, smul_eq_mul]
  ring

lemma move_zero (i j : Interval) : i.move j 0 = i :=
  LittleDisks.Homothety.ext (by simp [move, mix]) (by simp [move, mix])

lemma move_one (i j : Interval) : i.move j 1 = j :=
  LittleDisks.Homothety.ext (by simp [move, mix]) (by simp [move, mix])

lemma fun_ext (e : ∀ x, i.f x = j.f x) : i = j := ext (e _) (e _)

lemma move_self (i : Interval) (t) : i.move i t = i :=
  fun_ext (fun x => by rw [move_f]; ring)

set_option backward.isDefEq.respectTransparency false in
lemma mul_move (i j k : Interval) (t) : i * j.move k t = (i*j).move (i*k) t := by
  refine fun_ext (fun x => ?_)
  rw [mul_f, move_f, move_f, mul_f, mul_f]
  conv_lhs => rw [LittleDisks.Homothety.f, smul_eq_mul]
  simp only [LittleDisks.Homothety.f, smul_eq_mul]
  ring

lemma move_mul (i j k : Interval) (t) : i.move j t * k = (i*k).move (j*k) t :=
  fun_ext fun x => by rw [mul_f,move_f,move_f,mul_f,mul_f]

private lemma move_lo (i j : Interval) (t) : (i.move j t).lo = mix i.lo j.lo t := move_f ..

private lemma move_hi (i j : Interval) (t) : (i.move j t).hi = mix i.hi j.hi t := move_f ..

lemma move_mono {l} (a : i ≤ k) (b : j ≤ l) (t) : i.move j t ≤ k.move l t := by
  rw [le_iff, move_lo, move_lo, move_hi, move_hi]
  exact ⟨mix_le a.1 b.1 _, mix_le a.2 b.2 _⟩

lemma move_le (a : i ≤ k) (b : j ≤ k) (t) : i.move j t ≤ k :=
  (move_mono a b t).trans_eq (move_self _ _)

lemma Before.move {l} (a : i.Before k) (b : j.Before l) (t) :
    (i.move j t).Before (k.move l t) := by
  rw [Before, move_hi, move_lo]
  exact mix_lt a b _

def shift (n : ℤ) : Interval := (⟨n, 1, zero_lt_one⟩ : LittleDisks.Homothety ℝ)

lemma shift_f (n) (x : ℝ) : (shift n).f x = x + n := by
  simp [shift, LittleDisks.Homothety.f, add_comm]

lemma shift_add (m n) : shift (m + n) = shift m * shift n := by
  apply fun_ext; intro; rw [shift_f, mul_f, shift_f, shift_f, Int.cast_add]; abel

lemma shift_zero : shift 0 = 1 := fun_ext (fun x => by rw [shift_f, one_f, Int.cast_zero, add_zero])

def up (i : Interval) : Interval := shift 1 * i

def dn (i : Interval) : Interval := shift (-1) * i

lemma up_f (i : Interval) (x : ℝ) : i.up.f x = i.f x + 1 := by
  rw [up, mul_f, shift_f, Int.cast_one]

lemma up_dn (i : Interval) : i.dn.up = i := by
  rw [up, dn, ← mul_assoc, ← shift_add, add_neg_cancel, shift_zero, one_mul]

lemma dn_up (i : Interval) : i.up.dn = i := by
  rw [dn, up, ← mul_assoc, ← shift_add, neg_add_cancel, shift_zero, one_mul]

lemma up_mono : Monotone up := fun _ _ => mul_le _

lemma up_sup (i j : Interval) : (i ⊔ j).up = i.up ⊔ j.up := mul_sup ..

lemma Before.up (h : i.Before j) : i.up.Before j.up := h.mul _

lemma Before.dn (h : i.Before j) : i.dn.Before j.dn := h.mul _

lemma dn_before : i.dn.Before j ↔ i.Before j.up :=
  ⟨fun h => up_dn i ▸ h.up, fun h => dn_up j ▸ h.dn⟩

lemma up_shift (n : ℤ) (i : Interval) : (shift n * i).up = shift n * i.up := by
  rw [up, up, ← mul_assoc, ← mul_assoc, ← shift_add, ← shift_add, add_comm]

def Short (i : Interval) : Prop := i.Before i.up

lemma short_iff : i.Short ↔ i.hi < i.lo + 1 :=
  show i.hi < i.up.f (-1) ↔ _ from by rw [up_f]; rfl

lemma Short.mono (h : i.Short) (a : j ≤ i) : j.Short :=
  Before.mono h a (up_mono a)

lemma Short.shift (h : i.Short) (n : ℤ) : (shift n * i).Short := by
  rw [Short, up_shift]; exact Before.mul h _

def Pair (i j : Interval) : Prop := i.Before j ∧ j.Before i.up

lemma Before.pair (h : i.Before j) (s : k.Short) (a : i ≤ k) (b : j ≤ k) : i.Pair j :=
  ⟨h, Before.mono s b (up_mono a)⟩

lemma Pair.mono {l} (h : i.Pair j) (a : k ≤ i) (b : l ≤ j) : k.Pair l :=
  ⟨h.1.mono a b, h.2.mono b (up_mono a)⟩

lemma Pair.up (h : i.Pair j) : j.Pair i.up :=
  ⟨h.2, h.1.up⟩

lemma Pair.dn (h : i.Pair j) : j.dn.Pair i :=
  ⟨dn_before.mpr h.2, by rw [up_dn]; exact h.1⟩

lemma Pair.supL (h : i.Pair k) (g : j.Pair k) : (i ⊔ j).Pair k :=
  ⟨h.1.supL g.1, by rw [up_sup]; exact h.2.supR g.2⟩

lemma Pair.supR (h : i.Pair j) (g : i.Pair k) : i.Pair (j ⊔ k) :=
  ⟨h.1.supR g.1, h.2.supL g.2⟩

lemma Pair.short (h : i.Pair j) : (i ⊔ j).Short := by
  rw [short_iff, h.1.hi, h.1.lo]
  have : j.hi < i.up.f (-1) := h.2
  rwa [up_f] at this

lemma Pair.complement (h : i.Pair j) : (j.dn ⊔ i).Short := h.dn.short

lemma pair_inside (i j : Interval) :
    ∃ n : ℤ, ∃ k ≤ i, ∃ l ≤ shift n * j, k.Pair l := by
  obtain ⟨n, h, h'⟩ : ∃ n : ℤ, i.lo ≤ j.lo + n ∧ j.lo + n < i.lo + 1 :=
    ⟨⌈i.lo - j.lo⌉,by linarith [Int.le_ceil (i.lo - j.lo)],
      by linarith [Int.ceil_lt_add_one (i.lo - j.lo)]⟩
  have e : (shift n * j).lo = j.lo + n := by rw [mul_lo,shift_f]
  rw [← e] at h h'
  obtain ⟨l, ll, lh⟩ := inside (lt_min (shift n * j).lo_lt_hi h')
  obtain ⟨k, kl, kh⟩ := inside (lt_min i.lo_lt_hi (h.trans_lt ll))
  refine ⟨n, k, ⟨kl.le, (kh.trans_le (min_le_left ..)).le⟩,
    l, ⟨ll.le, (lh.trans_le (min_le_left ..)).le⟩, kh.trans_le (min_le_right ..), ?_⟩
  change l.hi < k.up.f (-1)
  rw [up_f]
  exact (lh.trans_le (min_le_right ..)).trans (by simpa [LittleDisks.Homothety.lo] using kl)

def Inset (i j : Interval) := j.lo < i.lo ∧ i.hi < j.hi

lemma Inset.le (h : i.Inset j) : i ≤ j := ⟨h.1.le, h.2.le⟩

lemma Inset.mono (h : i.Inset j) (a : k ≤ i) : k.Inset j :=
  ⟨h.1.trans_le a.1, a.2.trans_lt h.2⟩

lemma Inset.mul (h : i.Inset j) (k : Interval) : (k*i).Inset (k*j) := by
  rw [Inset, mul_lo, mul_lo, mul_hi, mul_hi]
  exact ⟨k.mono h.1, k.mono h.2⟩

lemma inset (j : Interval) : ∃ i : Interval, i.Inset j := inside j.lo_lt_hi

lemma Inset.next (h : i.Inset j) : ∃ k, i.Before k ∧ k.Inset j := by
  obtain ⟨k, l, r⟩ := inside h.2
  exact ⟨k, l, h.1.trans (i.lo_lt_hi.trans l), r⟩

end Interval

structure OrderedTriple where
  l : Interval
  m : Interval
  r : Interval
  lm : l.Before m
  mr : m.Before r

namespace OrderedTriple
variable (t : OrderedTriple)

def hull := t.l ⊔ t.r

def first := t.l ⊔ t.m

def last := t.m ⊔ t.r

lemma left_le_first : t.l ≤ t.first := le_sup_left

lemma middle_le_first : t.m ≤ t.first := le_sup_right

lemma middle_le_last : t.m ≤ t.last := le_sup_left

lemma right_le_last : t.r ≤ t.last := le_sup_right

lemma lh : t.l ≤ t.hull := le_sup_left

lemma rh : t.r ≤ t.hull := le_sup_right

lemma mh : t.m ≤ t.hull := t.lm.between t.mr

lemma first_le : t.first ≤ t.hull := sup_le t.lh t.mh

lemma last_le : t.last ≤ t.hull := sup_le t.mh t.rh

lemma lr : t.l.Before t.r := t.lm.trans t.mr

lemma first_r : t.first.Before t.r := t.lr.supL t.mr

lemma l_last : t.l.Before t.last := t.lm.supR t.lr

theorem onto (i : Interval) : ∃ t : OrderedTriple, t.hull = i := by
  obtain ⟨m, ml, mh⟩ := i.inset
  obtain ⟨a, al, ah⟩ := exists_between ml
  obtain ⟨b, bl, bh⟩ := exists_between mh
  let t : OrderedTriple :=
    { l := .join _ _ al, m := m, r := .join _ _ bh
      lm := by rwa [Interval.Before,Interval.join_hi]
      mr := by rwa [Interval.Before,Interval.join_lo] }
  exact ⟨t, Interval.ext (t.lr.lo.trans (Interval.join_lo _ _ al))
      (t.lr.hi.trans (Interval.join_hi _ _ bh))⟩

structure Sub (s t : OrderedTriple) : Prop where
  l : s.l ≤ t.l
  m : s.m ≤ t.m
  r : s.r ≤ t.r

variable {s t : OrderedTriple}

lemma Sub.hull (h : s.Sub t) : s.hull ≤ t.hull := sup_le_sup h.l h.r

lemma Sub.first (h : s.Sub t) : s.first ≤ t.first := sup_le_sup h.l h.m

lemma Sub.last (h : s.Sub t) : s.last ≤ t.last := sup_le_sup h.m h.r

def child (t : OrderedTriple) {i j : Interval} (a : i ≤ 1) (b : j ≤ 1) : OrderedTriple where
  l := t.l * i
  m := t.m * j
  r := t.r * i
  lm := t.lm.mono (Interval.mul_le_self _ a) (Interval.mul_le_self _ b)
  mr := t.mr.mono (Interval.mul_le_self _ b) (Interval.mul_le_self _ a)

lemma child_sub (t : OrderedTriple) {i j : Interval} (a : i ≤ 1) (b : j ≤ 1) :
    (t.child a b).Sub t :=
  ⟨t.l.mul_le_self a, t.m.mul_le_self b, t.r.mul_le_self a⟩

end OrderedTriple

namespace Interval

structure Network (ok : Interval → Prop) : Prop where
  mono {i j} : ok i → j ≤ i → ok j
  portless {i} : ok i → ∀ n, ok (shift n * i)
  next {i} : ok i → ∃ j, ok j ∧ i.Pair j

def CanEnlarge (P : Interval → Prop) (i : Interval) := ∃ j : Interval, j.Short ∧ P j ∧ i.Inset j

lemma canEnlarge_network {P : Interval → Prop} (deck : ∀ {i}, P i → ∀ n, P (shift n * i)) :
    Network (CanEnlarge P) where
  mono Si h := by
    obtain ⟨k, s, p, e⟩ := Si; exact ⟨k, s, p, e.mono h⟩
  portless Si n := by
    obtain ⟨k, s, p, e⟩ := Si; exact ⟨_, s.shift n, deck p n, e.mul _⟩
  next Si := by
    obtain ⟨k, s, p, e⟩ := Si
    obtain ⟨j, h, f⟩ := e.next
    exact ⟨j, ⟨k, s, p, f⟩, h.pair s e.le f.le⟩

namespace Network

variable {ok : Interval → Prop} (N : Network ok)
variable {i j : Interval}
include N

theorem constant {X : Type*} (f : Interval → X)
    (step : ∀ {i j}, ok i → ok j → i.Pair j → f i = f j)
    (a : ok i) (b : ok j) : f i = f j := by
  have down {i j} (s : ok i) (h : j ≤ i) : f i = f j := by
    obtain ⟨k, c, p⟩ := N.next s
    exact (step s c p).trans (step (N.mono s h) c (p.mono h le_rfl)).symm
  have upstep {i} (s : ok i) : f i = f i.up := by
    obtain ⟨k, c, p⟩ := N.next s
    exact (step s c p).trans (step c (N.portless s 1) p.up)
  have turn (n : ℤ) : f j = f (shift n * j) := by
    induction n using Int.induction_on with
    | zero => rw [shift_zero, one_mul]
    | succ k ih =>
      rw [add_comm, shift_add, mul_assoc]
      exact ih.trans (upstep (N.portless b _))
    | pred k ih =>
      rw [upstep (N.portless b _), up, ← mul_assoc, ← shift_add,
        show (1:ℤ) + (-↑k - 1) = -↑k by omega]
      exact ih
  obtain ⟨n, k, h, l, g, r⟩ := pair_inside i j
  calc
    f i = f k := down a h
    _ = f l := step (N.mono a h) (N.mono (N.portless b n) g) r
    _ = f j := ((turn n).trans (down (N.portless b n) g)).symm

theorem unique {X : Type*} (R : Interval → X → Prop)
    (has : ∀ i, ok i → ∃ x, R i x)
    (step : ∀ {i j x y}, ok i → ok j → i.Pair j → R i x → R j y → x = y)
    (a : ok i) (b : ok j) {x y} (hx : R i x) (hy : R j y) : x = y := by
  classical
  let f (k) : X := if h : ok k then (has k h).choose else x
  have hf {k} (c : ok k) : R k (f k) := by simpa [f,c] using (has k c).choose_spec
  have eqv {k z} (c : ok k) (h : R k z) : z = f k := by
    obtain ⟨l, d, p⟩ := N.next c
    exact (step c d p h (hf d)).trans (step c d p (hf c) (hf d)).symm
  rw [eqv a hx, eqv b hy]
  exact N.constant f (fun c d p => step c d p (hf c) (hf d)) a b

end Network

end Interval

end Sweep

end

end OAI.Geometry.ExoticSphere
