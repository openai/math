module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

namespace Lot

variable {l : Lot} (hl : l.Valid)

theorem avg_congr {f g : l.ι → ℝ} (h : ∀ a, f a = g a) :
    l.avg f = l.avg g := congrArg l.avg (funext h)

theorem avg_add (f g : l.ι → ℝ) :
    l.avg (fun a => f a + g a) = l.avg f + l.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (z : ℝ) (f : l.ι → ℝ) :
    l.avg (fun a => z * f a) = z * l.avg f := by
  simp_rw [avg, mul_left_comm _ z, Finset.mul_sum]

include hl

theorem Valid.const (z : ℝ) : l.avg (fun _ => z) = z := by
  simp [avg, ← Finset.sum_mul, hl.sum]

theorem Valid.mono {f g : l.ι → ℝ} (h : ∀ a, f a ≤ g a) :
    l.avg f ≤ l.avg g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hl.nonneg a)

theorem Valid.gram (i : Bool) (x : Axis) : 0 ≤ l.gram i i x x :=
  (hl.const 0).symm.le.trans (hl.mono fun _ => mul_self_nonneg _)

omit hl

theorem bill_pay (t : Time) (b : l.ι → Spot) (q : ℝ) (f : Spot → ℝ) :
    bill (l.pay t b q) f = bill t f + q ^ 4 * l.avg (fun a => f (b a)) := by
  simp only [bill, pay, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [avg, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

namespace Adds

variable {m : Menu} {b : l.ι → Spot} {q : ℝ} {l' : Lot}
variable (h : l.Adds m b q l') (hm : m.Valid)
include h

theorem tower (F : (Bool → Axis → ℝ) → ℝ) :
    l'.avg (fun r => F fun i x => l'.g i x r)
    = l.avg fun a => (m (b a)).avg fun r =>
        F fun i x => l.g i x a + q^2 * (m (b a)).g i x r := by
  obtain ⟨e, ew, eg⟩ := h
  unfold avg
  rw [← e.sum_comp, Fintype.sum_sigma]
  simp only [ew, eg, mul_assoc, Finset.mul_sum]

include hl hm in
theorem valid : l'.Valid where
  nonneg r := by
    obtain ⟨e, ew, _⟩ := h
    obtain ⟨⟨a,r⟩,rfl⟩ := e.surjective r
    rw [ew]
    exact mul_nonneg (hl.nonneg _) ((hm.lot _).nonneg _)
  sum := by
    have e := h.tower (fun _ => 1)
    simp only [(hm.lot _).const, hl.const] at e
    simpa [avg] using e
  mean i x := by
    refine (h.tower fun g => g i x).trans ?_
    simpa only [avg_add, avg_mul, (hm.lot _).const, (hm.lot _).mean, mul_zero, add_zero]
      using hl.mean i x

include hm

theorem gram (i j : Bool) (x y : Axis) :
    l'.gram i j x y = l.gram i j x y + q^4 * l.avg (fun a => (m (b a)).gram i j x y) := by
  refine (h.tower fun g => g i x * g j y).trans ?_
  unfold Lot.gram
  rw [← avg_mul, ← avg_add]
  refine avg_congr fun a => ?_
  let z := l.g i x a
  let w := l.g j y a
  let r := m (b a)
  refine Eq.trans (b := r.avg fun k =>
    (z*w + ((w*q^2) * r.g i x k + (z*q^2) * r.g j y k)) +
    q^4 * (r.g i x k * r.g j y k)) (avg_congr fun k => ?_) ?_
  · dsimp [z, w, r]
    ring
  simp only [z, w, r]
  rw [avg_add, avg_add, avg_add, (hm.lot _).const, avg_mul, avg_mul, avg_mul,
      (hm.lot _).mean, (hm.lot _).mean, mul_zero, mul_zero, add_zero, add_zero]

omit h hm in
private theorem fourth_small {z q t : ℝ} (ht : |q^2 * t| ≤ 1) :
    (z + q^2 * t)^4 ≤
      z^4 + (4*z^3*q^2)*t + (q^4 * (8*(z*z)+3)) * (t*t) := by
  let u := q^2 * t
  have hu : 0 ≤ 1 - u^2 := by
    obtain ⟨hl',hr⟩ := abs_le.mp (show |u| ≤ 1 from ht)
    linarith [mul_nonneg (show 0 ≤ 1+u by linarith) (sub_nonneg.mpr hr)]
  have hn : 0 ≤ u^2 * (2*(z-u)^2 + 3*(1-u^2)) := by positivity
  unfold u at hn
  linarith only [hn]

include hl in
theorem fourth {C} (x : Axis)
    (upper : ∀ a, (m (b a)).gram false false x x ≤ C)
    (small : ∀ a r, |q^2 * (m (b a)).g false x r| ≤ 1) :
    l'.fourth x ≤ l.fourth x + (q^4*C) * (8*l.gram false false x x + 3) := by
  rw [Lot.fourth, Lot.fourth, Lot.gram,
    ← hl.const 3, ← avg_mul, ← avg_add, ← avg_mul, ← avg_add]
  refine (h.tower fun g => g false x ^ 4).le.trans (hl.mono fun a => ?_)
  apply ((hm.lot _).mono (fun r => fourth_small (z := l.g false x a) (small a r))).trans
  rw [avg_add, avg_add, (hm.lot _).const, avg_mul, (hm.lot _).mean, mul_zero, add_zero, avg_mul]
  rw [mul_right_comm _ C]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (upper a) ?_)
  have := mul_self_nonneg (l.g false x a)
  positivity

theorem fourth_eq (x : Axis)
    (quiet : ∀ a r, (m (b a)).g false x r = 0) :
    l'.fourth x = l.fourth x := by
  refine (h.tower fun g => g false x ^ 4).trans ?_
  simp only [quiet, mul_zero, add_zero, (hm.lot _).const, Lot.fourth]

end Adds
end Lot

theorem coord0 (f) :
    coord f 0 = f (test 0) - (f (test 2) - f (test 0) - f (test 1))/2 := rfl

theorem coord1 (f) :
    coord f 1 = f (test 1) - (f (test 2) - f (test 0) - f (test 1))/2 := rfl

theorem coord2 (f) :
    coord f 2 = (f (test 2) - f (test 0) - f (test 1))/2 := rfl

theorem coord_zero (r) : coord (fun _ => 0) r = 0 := by
  fin_cases r <;> simp [coord0, coord1, coord2]

theorem coord_affine (f g : Axis → ℝ) (q : ℝ) (r) :
    coord (fun x => f x + q * g x) r = coord f r + q * coord g r := by
  fin_cases r <;> simp [coord0, coord1, coord2] <;> ring

namespace Market

structure Ur (m : Menu) (P : Lot → Time → Prop) (K : ℝ) (l : Lot) (t : Time) : Prop where
  paid : P l t
  valid : l.Valid
  gram (i j x y) : l.gram i j x y = bill t (fun s => (m s).gram i j x y)
  nonneg (s) : 0 ≤ t s
  cube (r a) : |l.c r a| ≤ K

structure Size (m : Menu) (d : ℝ) (q : ℚ) : Prop where
  pos : 0 < q
  small : (q:ℝ)^4 ≤ d
  coord (s r a) : |(q:ℝ)^2 * (m s).c r a| ≤ d
  vertical (s r a) : |(q:ℝ)^2 * (m s).g false (test r) a| ≤ 1

variable {m : Menu} {P : Lot → Time → Prop} {K : ℝ} {l : Lot} {t : Time}

theorem start (hop : m.Open P) (hK : 0 ≤ K) :
    ∃ l, Ur m P K l 0 ∧ ∀ x, l.fourth x = 0 := by
  obtain ⟨l,pl,vl,z⟩ := hop.start
  refine ⟨l, ⟨pl,vl,?_, fun _ => le_rfl, ?_⟩, ?_⟩
  · intros; simp [bill, Lot.gram, z, vl.const]
  · intros; simpa [Lot.c, z, coord_zero]
  · intros; simp [Lot.fourth, z, vl.const]

open Filter Topology

theorem small (m : Menu) {d} (hd : 0 < d) : ∃ q, Size m d q := by
  let q (n : ℕ) : ℚ := 1 / ((n:ℚ)+1)
  have lim : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 0) := by
    simp only [q, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h (z : ℝ) {r} (hr : 0 < r) : ∀ᶠ n in atTop, |(q n:ℝ)^2 * z| ≤ r :=
    ((lim.pow 2).mul_const z).abs.eventually (ge_mem_nhds (by simpa))
  have hc : ∀ᶠ n in atTop, ∀ s r a, |(q n:ℝ)^2 * (m s).c r a| ≤ d := by
    simp only [eventually_all]
    exact fun _ _ _ => h _ hd
  have hv : ∀ᶠ n in atTop, ∀ s r a, |(q n:ℝ)^2 * (m s).g false (test r) a| ≤ 1 := by
    simp only [eventually_all]
    exact fun _ _ _ => h _ zero_lt_one
  have hq : ∀ᶠ n in atTop, (q n:ℝ)^4 ≤ d := (lim.pow 4).eventually (ge_mem_nhds (by simpa))
  obtain ⟨n,hn,cc,vv⟩ := (hq.and (hc.and hv)).exists
  exact ⟨q n, by unfold q; positivity, hn, cc, vv⟩

theorem Ur.step (u : Ur m P K l t) (hm : m.Valid) (hop : m.Open P)
    {d q} (size : Size m d q) (p : Mode) (b : l.ι → Bool)
    (inside : ∀ a, b a = true → ∀ r, p = none ∨ p = some r → |l.c r a| ≤ K-d) :
    ∃ l', Ur m P K l' (l.pay t (fun a => (p,b a)) q) ∧ l.Adds m (fun a => (p,b a)) q l' := by
  obtain ⟨l', pl, adds⟩ := hop.append u.paid p b q size.pos
  refine ⟨l', ⟨pl, adds.valid u.valid hm, ?_, ?_, ?_⟩, adds⟩
  · intros; rw [Lot.bill_pay, adds.gram hm, u.gram]
  · intro s
    refine add_nonneg (u.nonneg s) (mul_nonneg (by positivity)
      ((u.valid.const 0).symm.le.trans (u.valid.mono fun _ => ?_)))
    split <;> simp
  intro r o
  obtain ⟨e,_,eg⟩ := adds
  obtain ⟨⟨a,y⟩,rfl⟩ := e.surjective o
  simp only [Lot.c, eg, coord_affine]
  change |l.c r a + (q:ℝ)^2 * (m (p,b a)).c r y| ≤ K
  by_cases z : (m (p,b a)).c r y = 0
  · rw [z, mul_zero, add_zero]; exact u.cube _ _
  have hit (p : Mode) (i : Bool) (y : (m (p,i)).ι) (h : (m (p,i)).c r y ≠ 0) :
      i = true ∧ (p = none ∨ p = some r) := by
    cases i
    · exact False.elim (h (by simp [Lot.c, hm.safe, coord_zero]))
    cases p with
    | none => simp
    | some r' =>
      have : r' = r := by_contradiction fun ne => h (hm.dir _ _ _ ne)
      simp [this]
  obtain ⟨ha,hp⟩ := hit _ _ _ z
  exact (abs_add_le _ _).trans ((add_le_add (inside a ha r hp) (size.coord _ _ _)).trans
    (sub_add_cancel K d).le)

/-- Pick a near-optimal state. -/
theorem best (S : Lot → Time → Prop) (start : ∃ l t, S l t)
    (objective : Lot → Time → ℝ) {C} (ub : ∀ l t, S l t → objective l t ≤ C)
    {δ} (pos : 0 < δ) :
    ∃ l t, S l t ∧ ∀ l' t', S l' t' → objective l' t' < objective l t + δ := by
  let X : Set ℝ := {x | ∃ l t, S l t ∧ objective l t = x}
  have ne : X.Nonempty := by
    obtain ⟨l,t,h⟩ := start
    exact ⟨_, l,t,h,rfl⟩
  have bd : BddAbove X := by
    refine ⟨C, ?_⟩
    rintro _ ⟨l,t,h,rfl⟩
    exact ub _ _ h
  obtain ⟨_, ⟨l,t,h,rfl⟩, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ pos)
  refine ⟨l,t,h, fun l' t' h' => lt_of_le_of_lt ?_ (sub_lt_iff_lt_add.mp lt)⟩
  exact le_csSup bd ⟨l', t', h', rfl⟩

end Market
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
