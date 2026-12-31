module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import Mathlib.Algebra.Module.MinimalAxioms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Space for the positive commutator argument

For the wave energy estimate we will only need to do the commutator
argument at unlimited (standard) regularity, taking all Sobolev
norms polynomial. All negligible errors therefore extend to this
regularity; we quotient them out here. This simplifies manipulation
of local frequency windows with negligible tails.

* `Ash`, `Snow`: quotient scalar field and vector space. On
  scalars we still have a notion of bound with sub-power losses,
  `Cost` (`≾`). On vectors we have a positive inner product valued
  in this field.
* To work on representatives use `Carry` (scalars), `Load`
  (vectors), `Rep` (operators). In each case first argument = an
  ordinary hyper-object, subject to growth conditions. For instance
  `Load x v` means `x` is a representative of the vector `v`.
  Default choice: `rep`, with `a.c`, `v.p` denoting the proofs
  it's a representative (for scalars, vectors).
* `Germ i`: equivalence relation localizing to a galaxy.

See ADS yleak (the "outside norms"), yearly (the two high frequency
estimates). This file just builds the setting, not yet those estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy

set_option autoImplicit false

noncomputable section

open scoped Ultra.Auction
open Ultra RM

variable [Request] [Design] [Scene]

public theorem finer : faint ≤ coarse := Budget.subpow_le_poly ..

/-! ## Scalar field -/

/-- Negligibility closure. -/
public abbrev Tiny (x : Hy ℝ) := x ≺[coarse] 1

namespace Tiny

variable {x y z : Hy ℝ}

public theorem of_bound (h : Tiny x) (g : y ≲[coarse] x) : Tiny y :=
  fun b => h (b.trans g)

public theorem add (h : Tiny x) (g : Tiny y) : Tiny (x + y) := by
  rcases coarse.total x y with a|a
  · exact of_bound g (a.add .rfl)
  · exact of_bound h (.add .rfl a)

public theorem neg (h : Tiny x) : Tiny (-x) :=
  of_bound h (.neg .rfl)

public theorem cong (h : Tiny x) (e : ∀ [UIdx], x = y) : Tiny y :=
  of_bound h (.of_ev_eq (.of_forall (Eq.symm e)))

public theorem mul (h : Tiny x) (g : y ≲[coarse] 1) : Tiny (x * y) :=
  of_bound h (.mul_right .rfl g)

public theorem sym (h : Tiny (x - y)) : Tiny (y - x) :=
  cong (neg h) (neg_sub ..)

public theorem tri (h : Tiny (x - y)) (g : Tiny (y - z)) : Tiny (x - z) :=
  cong (add h g) (sub_add_sub_cancel ..)

end Tiny

def realEqv : Setoid {x : Hy ℝ // x ≲[coarse] 1} where
  r a b := a.val - b.val ≺[coarse] 1
  iseqv := {
    refl := fun _ => by aprice []
    symm := fun h => Tiny.sym h
    trans := fun h g => Tiny.tri h g }

/-- Polynomial-growth hyperreals modulo negligibles. -/
public def Ash := Quotient realEqv

public def Ash.rep (a : Ash) : Hy ℝ := (Quotient.out a).val

open Classical in
public def ash (x : Hy ℝ) : Ash :=
  if h : x ≲[coarse] 1 then Quotient.mk realEqv ⟨x, h⟩
  else Quotient.mk realEqv ⟨0, .zero⟩

public def Carry (x : Hy ℝ) (a : Ash) : Prop := x - a.rep ≺[coarse] 1

section
variable {x y : Hy ℝ} {a b : Ash}

public theorem carry_ash (h : x ≲[coarse] 1) : Carry x (ash x) := by
  erw [ash, dite_eq_left h]
  exact Quotient.exact (Quotient.out_eq (Quotient.mk realEqv ⟨x, h⟩)).symm

public theorem Ash.poly (a : Ash) : a.rep ≲[coarse] 1 := (Quotient.out a).property

public theorem Ash.c (a : Ash) : Carry a.rep a := by unfold Carry; aprice []

namespace Carry

public theorem diff (h : Carry x a) : Tiny (x - a.rep) := h

public theorem poly (h : Carry x a) : x ≲[coarse] 1 := by aprice [h.diff, a.poly]

public theorem eq_iff (h : Carry x a) (g : Carry y b) :
    a = b ↔ x - y ≺[coarse] 1 := by
  constructor
  · rintro rfl; exact h.diff.tri g.diff.sym
  · intro hg
    have d : a.rep - b.rep ≺[coarse] 1 := h.diff.sym.tri (Tiny.tri hg g.diff)
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound d

public theorem eq (h : Carry x a) (g : Carry y b) (e : Ev (x = y)) : a = b :=
  (h.eq_iff g).mpr (by aprice [e])

public theorem uniq (h : Carry x a) (g : Carry x b) : a = b :=
  h.eq g (.of_forall rfl)

public theorem change (h : Carry x a) (d : y - x ≺[coarse] 1) : Carry y a := by
  unfold Carry
  exact Tiny.tri d h.diff

public theorem congr (h : Carry x a) (e : Ev (x = y)) : Carry y a :=
  h.change (by aprice [e])

end Carry

@[expose] public section
instance : Zero Ash := ⟨ash 0⟩
instance : One Ash := ⟨ash 1⟩
instance : Add Ash := ⟨fun a b => ash (a.rep + b.rep)⟩
instance : Mul Ash := ⟨fun a b => ash (a.rep * b.rep)⟩
instance : Neg Ash := ⟨fun a => ash (-a.rep)⟩
open Classical in
instance : Inv Ash := ⟨fun a => if a = 0 then 0 else ash a.rep⁻¹⟩

namespace Carry

theorem zero : Carry 0 0 := carry_ash .zero
theorem one : Carry 1 1 := carry_ash .rfl

theorem eq_zero (h : Carry x a) : a = 0 ↔ x ≺[coarse] 1 := by
  simpa only [sub_zero] using h.eq_iff zero

theorem ne_zero (h : Carry x a) : a ≠ 0 ↔ 1 ≲[coarse] x :=
  (not_congr h.eq_zero).trans not_not

theorem add (h : Carry x a) (g : Carry y b) : Carry (x + y) (a+b) :=
  (carry_ash (a.poly.add b.poly)).change ((h.diff.add g.diff).cong (by intro; ring))

theorem neg (h : Carry x a) : Carry (-x) (-a) :=
  (carry_ash a.poly.neg).change (h.diff.neg.cong (by intro; ring))

theorem mul (h : Carry x a) (g : Carry y b) : Carry (x * y) (a*b) := by
  refine (carry_ash (a.poly.mul_left b.poly)).change ?_
  exact ((g.diff.mul h.poly).add (h.diff.mul b.poly)).cong (by intro; ring)

end Carry

instance : Field Ash := fast_instance% Field.ofMinimalAxioms Ash
  (fun a b c => ((a.c.add b.c).add c.c).eq (a.c.add (b.c.add c.c)) (.of_forall (add_assoc ..)))
  (fun a => (Carry.zero.add a.c).eq a.c (.of_forall (zero_add _)))
  (fun a => (a.c.neg.add a.c).eq .zero (.of_forall (neg_add_cancel _)))
  (fun a b c => ((a.c.mul b.c).mul c.c).eq (a.c.mul (b.c.mul c.c)) (.of_forall (mul_assoc ..)))
  (fun a b => (a.c.mul b.c).eq (b.c.mul a.c) (.of_forall (mul_comm ..)))
  (fun a => (Carry.one.mul a.c).eq a.c (.of_forall (one_mul _)))
  (fun a ha => by
    classical
    have h := a.c.ne_zero.mp ha
    change a * (if a = 0 then 0 else ash a.rep⁻¹) = 1
    rw [ite_eq_right ha]
    exact (a.c.mul (carry_ash (by aprice [h]))).eq .one
      ((h.nz (.of_forall one_ne_zero)).mono mul_inv_cancel₀))
  (by
    classical
    exact ite_eq_left rfl)
  (fun a b c => (a.c.mul (b.c.add c.c)).eq ((a.c.mul b.c).add (a.c.mul c.c))
    (.of_forall (mul_add ..)))
  ⟨1, 0, Carry.one.ne_zero.mpr .rfl⟩

instance : LinearOrder Ash where
  le a b := Ev (a.rep ≤ b.rep)
  le_refl _ := .of_forall le_rfl
  le_trans _ _ _ h g := (h.and g).mono (fun p => p.1.trans p.2)
  le_antisymm a b h g := a.c.eq b.c ((h.and g).mono (fun p => p.1.antisymm p.2))
  le_total _ _ := ev_or.mp (.of_forall (le_total _ _))
  toDecidableLE := Classical.decRel _

theorem Carry.sub (h : Carry x a) (g : Carry y b) : Carry (x - y) (a-b) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem Carry.le (h : Carry x a) (g : Carry y b) (e : Ev (x ≤ y)) : a ≤ b := by
  rcases ev_or.mp (.of_forall (le_total a.rep b.rep)) with r|r
  · exact r
  have z := (h.diff.neg.add g.diff)
  have t : Tiny (a.rep - b.rep) := by
    refine z.of_bound (.of_le (r.mono sub_nonneg.mpr) ?_)
    exact e.mono fun p => by linarith
  exact ((a.c.eq_iff b.c).mpr t).le

theorem Carry.lt_ev (h : Carry x a) (g : Carry y b) (e : a < b) : Ev (x < y) :=
  (ev_not.mpr (fun s => e.not_ge (g.le h s))).mono not_le.mp

instance : IsOrderedAddMonoid Ash where
  add_le_add_left a b e c :=
    (a.c.add c.c).le (b.c.add c.c) (Ev.mono e (fun g => add_le_add_left g _))

instance : IsStrictOrderedRing Ash :=
  letI : ZeroLEOneClass Ash := ⟨Carry.zero.le .one (.of_forall zero_le_one)⟩
  .of_mul_pos (fun a b ha hb => lt_of_le_of_ne
    (Carry.zero.le (a.c.mul b.c)
      (((Carry.zero.lt_ev a.c ha).and (Carry.zero.lt_ev b.c hb)).mono
        (fun g => (mul_pos g.1 g.2).le)))
    (mul_ne_zero ha.ne' hb.ne').symm)

namespace Carry

theorem nonneg (h : Carry x a) (e : Ev (0 ≤ x)) : 0 ≤ a := zero.le h e

theorem pos (h : Carry x a) (e : Ev (0 < x)) (g : 1 ≲[coarse] x) : 0 < a :=
  lt_of_le_of_ne (h.nonneg (e.mono le_of_lt)) (h.ne_zero.mpr g).symm

theorem max (h : Carry x a) (g : Carry y b) : Carry (max x y) (max a b) := by
  rcases ev_or.mp (.of_forall (le_total x y)) with e|e
  · rw [max_eq_right (h.le g e)]
    exact g.congr (e.mono fun p => (max_eq_right p).symm)
  · rw [max_eq_left (g.le h e)]
    exact h.congr (e.mono fun p => (max_eq_left p).symm)

theorem abs (h : Carry x a) : Carry |x| |a| := h.max h.neg

theorem sq (h : Carry x a) : Carry (x^2) (a^2) := by
  simp only [pow_two]
  exact h.mul h

end Carry

/-! ## Bounds on Ash -/

/-- A bound with sub-power losses. -/
def Cost (a b : Ash) := ∃ x y, Carry x a ∧ Carry y b ∧ x ≲[faint] y

scoped infix:50 " ≾ " => Cost

theorem Carry.cost (h : Carry x a) (g : Carry y b) (e : x ≲[faint] y) : a ≾ b :=
  ⟨x, y, h, g, e⟩

namespace Cost

theorem rescue (h : a ≾ b) (hx : Carry x a) (hy : Carry y b) (g : b ≠ 0) :
    x ≲[faint] y := by
  obtain ⟨x', y', hx', hy', e⟩ := h
  have lift {z w : Hy ℝ} (d : z - w ≺[coarse] 1) (f : w ≲[faint] y) : z ≲[faint] y := by
    have l : z - w ≲[faint] y := by
      rcases faint.total (z - w) y with l|l
      · exact l
      · exact (d ((hy.ne_zero.mp g).trans (l.mono finer))).elim
    simpa only [sub_add_cancel] using l.add f
  exact lift ((hx.eq_iff hx').mp rfl) (e.trans (lift ((hy'.eq_iff hy).mp rfl) .rfl))

theorem zero : 0 ≾ a := Carry.zero.cost a.c .zero

@[refl] theorem refl (a : Ash) : a ≾ a := a.c.cost a.c .rfl

theorem rfl : a ≾ a := refl _

theorem eq_zero (h : a ≾ b) (e : b = 0) : a = 0 := by
  obtain ⟨_, _, hx, hy, f⟩ := h
  exact hx.eq_zero.mpr (Tiny.of_bound (hy.eq_zero.mp e) (f.mono finer))

variable {c d : Ash}

theorem trans (f : a ≾ b) (g : b ≾ c) : a ≾ c := by
  by_cases e : b = 0
  · rw [f.eq_zero e]; exact zero
  obtain ⟨_, _, hb, hc, g⟩ := g
  exact a.c.cost hc ((f.rescue a.c hb e).trans g)

instance : Trans Cost Cost Cost := ⟨trans⟩

theorem add (f : a ≾ c) (g : b ≾ c) : a+b ≾ c := by
  by_cases e : c = 0
  · rw [f.eq_zero e, g.eq_zero e, zero_add]; exact zero
  exact (a.c.add b.c).cost c.c ((f.rescue a.c c.c e).add (g.rescue b.c c.c e))

theorem mul (f : a ≾ b) (g : c ≾ d) : a*c ≾ b*d := by
  obtain ⟨_, _, ha, hb, f⟩ := f
  obtain ⟨_, _, hc, hd, g⟩ := g
  exact (ha.mul hc).cost (hb.mul hd) (f.mul g)

theorem abs (f : a ≾ b) : |a| ≾ b := by
  obtain ⟨_, _, ha, hb, f⟩ := f
  exact ha.abs.cost hb f.abs

theorem neg (f : a ≾ b) : -a ≾ b := by
  obtain ⟨_, _, ha, hb, f⟩ := f
  exact ha.neg.cost hb f.neg

theorem sub (f : a ≾ c) (g : b ≾ c) : a-b ≾ c := by
  rw [sub_eq_add_neg]
  exact f.add g.neg

theorem of_le (ha : 0 ≤ a) (e : a ≤ b) : a ≾ b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; exact zero
  exact a.c.cost b.c (.of_le ((Carry.zero.lt_ev a.c h).mono le_of_lt) e)

theorem of_abs (e : |a| ≤ b) : a ≾ b := by
  have h := of_le (abs_nonneg _) e
  rcases le_total 0 a with g|g
  · rwa [abs_of_nonneg g] at h
  · simpa only [abs_of_nonpos g, neg_neg] using h.neg

theorem sq (f : a ≾ b) : a^2 ≾ b^2 := by
  simp only [pow_two]
  exact f.mul f

theorem of_sq (f : a^2 ≾ b^2) : a ≾ b := by
  rcases le_total |a| |b| with e|e
  · exact (of_abs e).trans rfl.abs
  by_cases ha : a = 0
  · rw [ha]; exact zero
  have g := (of_abs e).trans rfl.abs
  have l : a*a ≾ a*b := by simpa only [pow_two] using f.trans (by
    rw [pow_two]
    exact g.mul rfl)
  simpa only [inv_mul_cancel_left₀ ha] using (refl a⁻¹).mul l

theorem mul_left (f : a ≾ 1) (g : b ≾ c) : a*b ≾ c := by
  simpa only [one_mul] using f.mul g

theorem mul_right (f : a ≾ b) (g : c ≾ 1) : a*c ≾ b := by
  simpa only [mul_one] using f.mul g

end Cost

end

end

/-! ## Space of waves -/

open Micro Years

variable {x y z : Hy WaveField}

@[expose] public def Silk (x : Hy WaveField) : Prop := ∀ k : ℝ, OBall coarse (full k) x 1

public section
namespace Silk

theorem ball (h : Silk x) : OBall coarse 1 x 1 := by
  simpa only [SobWt.zero] using h 0

theorem all (h : Silk x) : Full x := fun k => (h k).fits

theorem congr (h : Silk x) (e : Ev (x = y)) : Silk y := fun k => (h k).congr e

theorem zero : Silk 0 := fun _ => .zero

theorem add (h : Silk x) (g : Silk y) : Silk (x+y) := fun k => (h k).add (g k)

theorem sub (h : Silk x) (g : Silk y) : Silk (x-y) := fun k => (h k).sub (g k)

theorem neg (h : Silk x) : Silk (-x) := fun k => (h k).neg

theorem smul {r : Hy ℝ} (h : Silk x) (e : r ≲[coarse] 1) : Silk (r • x) := fun k => by
  simpa only [mul_one] using (h k).rsmul e

end Silk

theorem moot_eq (e : Ev (x = y)) : Moot (x - y) :=
  RBall.zero.congr (e.mono fun h => (sub_eq_zero.mpr h).symm)

theorem moot_symm (h : Moot (x-y)) : Moot (y-x) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem moot_tri (h : Moot (x-y)) (g : Moot (y-z)) : Moot (x-z) :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

def waveEqv : Setoid {x // Silk x} where
  r x y := Moot (x.val - y.val)
  iseqv := ⟨fun _ => moot_eq (.of_forall rfl), fun h => moot_symm h, fun h g => moot_tri h g⟩

/-- Waves modulo negligibles. -/
def Snow := Quotient waveEqv

def Snow.rep (v : Snow) : Hy WaveField := (Quotient.out v).val

open Classical in
def snow (x : Hy WaveField) : Snow :=
  if h : Silk x then Quotient.mk waveEqv ⟨x, h⟩ else Quotient.mk waveEqv ⟨0, .zero⟩

structure Load (x : Hy WaveField) (v : Snow) : Prop where
  silk : Silk x
  diff : Moot (x - v.rep)

theorem load_snow (h : Silk x) : Load x (snow x) := by
  erw [snow, dite_eq_left h]
  exact ⟨h, Quotient.exact (Quotient.out_eq (Quotient.mk waveEqv ⟨x, h⟩)).symm⟩

theorem Snow.silk (v : Snow) : Silk v.rep := (Quotient.out v).property

theorem Snow.p (v : Snow) : Load v.rep v := ⟨v.silk, moot_eq (.of_forall rfl)⟩

variable {v w : Snow}

@[expose] section
instance : Zero Snow := ⟨snow 0⟩
instance : Add Snow := ⟨fun v w => snow (v.rep + w.rep)⟩
instance : Neg Snow := ⟨fun v => snow (-v.rep)⟩
instance : SMul Ash Snow := ⟨fun a v => snow (a.rep • v.rep)⟩
end

namespace Load

theorem change (h : Load x v) (g : Silk y) (d : Moot (y-x)) : Load y v :=
  ⟨g, moot_tri d h.diff⟩

theorem congr (h : Load x v) (e : Ev (x = y)) : Load y v :=
  h.change (h.silk.congr e) (moot_symm (moot_eq e))

theorem eq_iff (h : Load x v) (g : Load y w) :
    v = w ↔ Moot (x - y) := by
  constructor
  · rintro rfl; exact moot_tri h.diff (moot_symm g.diff)
  · intro d
    rw [← Quotient.out_eq v, ← Quotient.out_eq w]
    exact Quotient.sound (moot_tri (moot_symm h.diff) (moot_tri d g.diff))

theorem eq (h : Load x v) (g : Load y w) (e : Ev (x = y)) : v = w :=
  (h.eq_iff g).mpr (moot_eq e)

theorem uniq (h : Load x v) (g : Load x w) : v = w :=
  h.eq g (.of_forall rfl)

theorem zero : Load 0 0 := load_snow .zero

theorem eq_zero (h : Load x v) : v = 0 ↔ Moot x := by
  simpa only [sub_zero] using h.eq_iff zero

theorem add (h : Load x v) (g : Load y w) : Load (x+y) (v+w) :=
  (load_snow (v.silk.add w.silk)).change (h.silk.add g.silk)
    ((h.diff.add g.diff).congr (.of_forall (sub_add_sub_comm ..)))

theorem neg (h : Load x v) : Load (-x) (-v) :=
  (load_snow v.silk.neg).change h.silk.neg
    (h.diff.neg.congr (.of_forall (by intro; abel)))

theorem smul {r : Hy ℝ} {a : Ash} (h : Load x v) (g : Carry r a) : Load (r • x) (a • v) := by
  refine (load_snow (v.silk.smul a.poly)).change (h.silk.smul g.poly) ?_
  have e : Moot (r • (x - v.rep)) := by simpa only [mul_one] using h.diff.rsmul g.poly
  have d : Moot ((r - a.rep) • v.rep) := by
    have b := v.silk.ball.rsmul (Budget.Bound.refl (r - a.rep))
    simp only [mul_one] at b
    exact b.trans_rel (.inr g.diff)
  exact (e.add d).congr (.of_forall (by intro; rw [smul_sub, sub_smul, sub_add_sub_cancel]))

end Load

@[expose] section
instance : AddCommGroup Snow where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w :=
    ((u.p.add v.p).add w.p).eq (u.p.add (v.p.add w.p)) (.of_forall (add_assoc ..))
  add_comm v w := (v.p.add w.p).eq (w.p.add v.p) (.of_forall (add_comm ..))
  zero_add v := (Load.zero.add v.p).eq v.p (.of_forall (zero_add _))
  add_zero v := (v.p.add .zero).eq v.p (.of_forall (add_zero _))
  neg_add_cancel v := (v.p.neg.add v.p).eq .zero (.of_forall (neg_add_cancel _))

instance : Module Ash Snow := Module.ofMinimalAxioms
  (fun a v w => ((v.p.add w.p).smul a.c).eq ((v.p.smul a.c).add (w.p.smul a.c))
    (.of_forall (smul_add ..)))
  (fun a b v => (v.p.smul (a.c.add b.c)).eq ((v.p.smul a.c).add (v.p.smul b.c))
    (.of_forall (add_smul ..)))
  (fun a b v => (v.p.smul (a.c.mul b.c)).eq ((v.p.smul b.c).smul a.c)
    (.of_forall (mul_smul ..)))
  (fun v => (v.p.smul .one).eq v.p (.of_forall (one_smul ..)))
end

theorem Load.sub (h : Load x v) (g : Load y w) : Load (x-y) (v-w) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

abbrev Op := Module.End Ash Snow

/-! ## Pairing -/

omit [Request] [Design] [Scene] in
theorem pairL (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (|(pair x y).re| ≤ wnorm 1 x * wnorm 1 y) :=
  (hx.and hy).mono fun p =>
    (Complex.abs_re_le_norm _).trans (p.1.self.pair_le_one p.2.self)

theorem pairB (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    (pair x y).re ≲[coarse] wnorm 1 x * wnorm 1 y :=
  .of_abs_le ((pairL hx hy).mono fun p => p.trans (le_abs_self _))

theorem tiny_wnorm (h : Moot x) : Tiny (wnorm 1 x) := by aprice [h.norm]

/-- Real part of the Hermitian pairing. -/
def ip (v w : Snow) : Ash := ash (pair v.rep w.rep).re

theorem Load.pairing (h : Load x v) (g : Load y w) : Carry (pair x y).re (ip v w) := by
  let a := v.silk.ball
  let b := w.silk.ball
  refine (carry_ash ((pairB a.fits b.fits).trans (a.norm.mul_left b.norm))).change ?_
  have e := ((tiny_wnorm h.diff).mul g.silk.ball.norm).of_bound
    (pairB h.diff.fits g.silk.ball.fits)
  have d := ((tiny_wnorm g.diff).mul a.norm).of_bound (pairB g.diff.fits a.fits)
  exact (e.add d).cong (by
    intro
    rw [pair_sub_left, ← conj_pair _ (_ - _), Complex.conj_re, pair_sub_right,
      Complex.sub_re, Complex.sub_re, sub_add_sub_cancel])

theorem swap (v w : Snow) : ip v w = ip w v :=
  (v.p.pairing w.p).eq (w.p.pairing v.p) (.of_forall (by intro; rw [← conj_pair, Complex.conj_re]))

theorem add_ip (v w u : Snow) : ip (v+w) u = ip v u + ip w u :=
  ((v.p.add w.p).pairing u.p).eq ((v.p.pairing u.p).add (w.p.pairing u.p))
    (.of_forall (by intro; rw [pair_add_left, Complex.add_re]))

theorem ip_add (v w u : Snow) : ip u (v+w) = ip u v + ip u w := by
  rw [swap, add_ip, swap v, swap w]

theorem sub_ip (v w u : Snow) : ip (v-w) u = ip v u - ip w u :=
  ((v.p.sub w.p).pairing u.p).eq ((v.p.pairing u.p).sub (w.p.pairing u.p))
    (.of_forall (by intro; rw [pair_sub_left, Complex.sub_re]))

theorem ip_sub (v w u : Snow) : ip u (v-w) = ip u v - ip u w := by
  rw [swap, sub_ip, swap v, swap w]

theorem neg_ip (v u : Snow) : ip (-v) u = - ip v u :=
  (v.p.neg.pairing u.p).eq (v.p.pairing u.p).neg
    (.of_forall (by intro; rw [pair_neg_left, Complex.neg_re]))

theorem ip_neg (v u : Snow) : ip u (-v) = - ip u v := by
  rw [swap, neg_ip, swap v]

theorem zero_ip (u : Snow) : ip 0 u = 0 :=
  (Load.zero.pairing u.p).eq .zero
    (.of_forall (by intro; rw [pair_zero_left, Complex.zero_re]))

theorem ip_zero (u : Snow) : ip u 0 = 0 := by
  rw [swap, zero_ip]

theorem smul_ip (a : Ash) (v u : Snow) : ip (a • v) u = a * ip v u :=
  ((v.p.smul a.c).pairing u.p).eq (a.c.mul (v.p.pairing u.p))
    (.of_forall (by intro; rw [pair_rsmul_left, Complex.re_ofReal_mul]))

theorem ip_smul (a : Ash) (v u : Snow) : ip u (a • v) = a * ip u v := by
  rw [swap, smul_ip, swap v]

/-- Square root of the positive pairing. -/
def L (v : Snow) : Ash := ash (wnorm 1 v.rep)

theorem L_nonneg (v : Snow) : 0 ≤ L v :=
  (carry_ash v.silk.ball.norm).nonneg (.of_forall (wnorm_nonneg ..))

theorem Load.pairing_self (h : Load x v) : Carry ((wnorm 1 x)^2) (ip v v) :=
  (h.pairing h).congr (h.silk.ball.fits.mono fun p => by rw [p.pair_self, Complex.ofReal_re])

theorem ip_self (v : Snow) : ip v v = (L v)^2 :=
  v.p.pairing_self.uniq (carry_ash v.silk.ball.norm).sq

theorem Load.mass (h : Load x v) : Carry (wnorm 1 x) (L v) := by
  have g := carry_ash h.silk.ball.norm
  have e := sq_eq_sq₀ (L_nonneg v) (g.nonneg (.of_forall (wnorm_nonneg ..)))
  rw [← ip_self] at e
  rw [e.mp (h.pairing_self.uniq g.sq)]
  exact g

theorem L_zero : L 0 = 0 := Load.zero.mass.eq .zero (.of_forall (wnorm_zero _))

theorem of_L_zero (h : L v = 0) : v = 0 :=
  v.p.eq_zero.mpr (RBall.iff.mpr ⟨v.silk.ball.fits, .inr (v.p.mass.eq_zero.mp h)⟩)

theorem of_null (h : ip v v = 0) : v = 0 := by
  rw [ip_self] at h
  exact of_L_zero (sq_eq_zero_iff.mp h)

theorem ip_bound (v w : Snow) : ip v w ≾ L v * L w :=
  .of_abs ((v.p.pairing w.p).abs.le (v.p.mass.mul w.p.mass)
    (pairL v.silk.ball.fits w.silk.ball.fits))

theorem L_add (v w : Snow) : L (v+w) ≤ L v + L w :=
  (v.p.add w.p).mass.le (v.p.mass.add w.p.mass)
    ((v.silk.ball.fits.and w.silk.ball.fits).mono fun p => (p.1.self.add p.2.self).wnorm_le)

theorem Cost.Ladd {a : Ash} (h : L v ≾ a) (g : L w ≾ a) : L (v+w) ≾ a :=
  (of_le (L_nonneg _) (L_add v w)).trans (h.add g)

theorem L_neg (v : Snow) : L (-v) = L v := by
  rw [← sq_eq_sq₀ (L_nonneg _) (L_nonneg _), ← ip_self, ← ip_self,
    neg_ip, ip_neg, neg_neg]

theorem Cost.Lsub {a : Ash} (h : L v ≾ a) (g : L w ≾ a) : L (v-w) ≾ a := by
  rw [sub_eq_add_neg]
  exact h.Ladd ((L_neg w).symm ▸ g)

theorem L_smul (a : Ash) (v : Snow) : L (a • v) = |a| * L v := by
  rw [← sq_eq_sq₀ (L_nonneg _) (mul_nonneg (abs_nonneg a) (L_nonneg v)),
    mul_pow, sq_abs, ← ip_self, ← ip_self, smul_ip, ip_smul, ← mul_assoc, ← sq]

/-! ## Operators -/

/-- Mootness on Silk controls all norms. -/
theorem Silk.moot (h : Silk x) (m : Moot x) (k : ℝ) : Tiny (wnorm (full k) x) := by
  have t : Ev ((wnorm (full k) x) ^ 2 ≤ wnorm (full (k+k)) x * wnorm 1 x) := by
    filter_upwards [(h k).fits, (h (k+k)).fits, m.fits] with _ g l f
    have e := l.self.weight.pair_le_one f.self
    rw [full.add, ← wpair_eq, g.wpair_self] at e
    rw [full.add]
    exact ((Complex.re_le_norm _).trans e)
  aprice [t, tiny_wnorm m, (h (k+k)).norm]

/-- Wave matrices just required to operate on Silk. -/
abbrev Mat := COp WaveIx WaveIx

@[expose] def Reg (A : Hy Mat) : Prop :=
  ∀ k : ℝ, ∃ l : ℝ, OMB coarse (full l) (full k) A 1

variable {A B : Hy Mat} {S T : Op}

namespace Reg

theorem of_nat (h : ∀ k : ℕ, ∃ l : ℝ, OMB coarse (full l) (full k) A 1) : Reg A := by
  intro k
  obtain ⟨l, g⟩ := h ⌈k⌉₊
  exact ⟨l, g.wmono_ev (.of_forall le_rfl) (.of_forall (full.mono (Nat.le_ceil k)))⟩

theorem congr (h : Reg A) (e : Ev (A = B)) : Reg B := by
  intro k
  obtain ⟨l, g⟩ := h k
  exact ⟨l, g.congr e⟩

theorem one : Reg 1 := fun k => ⟨k, .one⟩

theorem neg (h : Reg A) : Reg (-A) := by
  intro k
  obtain ⟨l, g⟩ := h k
  exact ⟨l, g.neg⟩

theorem add (h : Reg A) (g : Reg B) : Reg (A+B) := by
  intro k
  obtain ⟨l, a⟩ := h k
  obtain ⟨l', b⟩ := g k
  exact ⟨max l l',
    (a.wmono_ev (.of_forall (full.mono (le_max_left ..))) (.of_forall le_rfl)).add
    (b.wmono_ev (.of_forall (full.mono (le_max_right ..))) (.of_forall le_rfl))⟩

theorem mul (h : Reg A) (g : Reg B) : Reg (A ⊚ B) := by
  intro k
  obtain ⟨l, a⟩ := h k
  obtain ⟨l', b⟩ := g l
  exact ⟨l', by simpa only [one_mul] using a.mul b⟩

theorem lbd (h : Reg A) : ∃ l : ℝ, OMB coarse (full l) 1 A 1 := by
  simpa only [SobWt.zero] using h 0

theorem silk (h : Reg A) (hx : Silk x) : Silk (A x) := by
  intro k
  obtain ⟨l, g⟩ := h k
  simpa only [one_mul] using g.ap (hx l)

theorem mul_ap (h : Reg A) (g : Reg B) (hx : Silk x) :
    Ev ((A ⊚ B) x = A (B x)) := by
  obtain ⟨k, a⟩ := h 0
  obtain ⟨l, b⟩ := g k
  filter_upwards [a.maps, b.maps, (hx l).fits] with _ a b f using a.mul_ap b f

theorem moot (h : Reg A) (hx : Silk x) (m : Moot x) : Moot (A x) := by
  obtain ⟨k, g⟩ := h.lbd
  have b : OBall coarse (full k) x (wnorm (full k) x) :=
    RBall.iff.mpr ⟨(hx k).fits, .rfl⟩
  have e := g.ap b
  simp only [one_mul] at e
  exact e.trans_rel (.inr (hx.moot m k))

theorem load (h : Reg A) (f : Load x v) : Load (A x) (snow (A v.rep)) :=
  (load_snow (h.silk v.silk)).change (h.silk f.silk)
    ((h.moot (f.silk.sub v.silk) f.diff).congr (.of_forall (map_sub ..)))

end Reg

/-- Matrix acting on Snow. -/
structure Rep (A : Hy Mat) (T : Op) : Prop where
  reg : Reg A
  ap {x : Hy WaveField} {v : Snow} : Load x v → Load (A x) (T v)

/-- The represented operator (if regular). -/
def hoist (A : Hy Mat) : Op := Classical.epsilon (Rep A)

theorem Reg.rep (h : Reg A) : Rep A (hoist A) := by
  let T : Op :=
    { toFun := fun v => snow (A v.rep)
      map_add' := fun v w =>
        (h.load (v.p.add w.p)).eq ((h.load v.p).add (h.load w.p)) (.of_forall (map_add ..))
      map_smul' := fun a v =>
        (h.load (v.p.smul a.c)).eq ((h.load v.p).smul a.c)
          (.of_forall (LinearMap.map_smul_of_tower ..)) }
  exact Classical.epsilon_spec (p := Rep A) ⟨T, h, fun f => h.load f⟩

namespace Rep

theorem congr (h : Rep A S) (e : Ev (A = B)) : Rep B S :=
  ⟨h.reg.congr e, fun f => (h.ap f).congr (e.mono fun g => by rw [g])⟩

theorem eq (h : Rep A S) (g : Rep B T) (e : Ev (A = B)) : S = T :=
  LinearMap.ext fun v => ((h.congr e).ap v.p).uniq (g.ap v.p)

theorem one : Rep 1 1 :=
  ⟨.one, fun f => f.congr (.of_forall (MatOp.one_ap _).symm)⟩

theorem neg (h : Rep A S) : Rep (-A) (-S) :=
  ⟨h.reg.neg, fun f => (h.ap f).neg.congr (.of_forall (MatOp.neg_ap ..).symm)⟩

theorem add (h : Rep A S) (g : Rep B T) : Rep (A+B) (S+T) :=
  ⟨h.reg.add g.reg, fun f =>
    ((h.ap f).add (g.ap f)).congr (.of_forall (MatOp.add_ap ..).symm)⟩

theorem sub (h : Rep A S) (g : Rep B T) : Rep (A-B) (S-T) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Rep A S) (g : Rep B T) : Rep (A ⊚ B) (S*T) :=
  ⟨h.reg.mul g.reg, fun f =>
    (h.ap (g.ap f)).congr ((h.reg.mul_ap g.reg f.silk).mono Eq.symm)⟩

end Rep

@[expose] def Adj (S T : Op) := ∀ v w, ip (S v) w = ip v (T w)
abbrev SymmOp (S : Op) := Adj S S

theorem Rep.adj (h : Rep A S) (g : Rep A† T) : Adj S T := by
  obtain ⟨k, a⟩ := h.reg.lbd
  intro v w
  refine ((h.ap v.p).pairing w.p).eq (v.p.pairing (g.ap w.p)) ?_
  filter_upwards [a.maps, (v.silk k).fits, w.silk.ball.fits] with _ a f l
  rw [a.law f (by rwa [inv_one])]

theorem Rep.symm (h : Rep A S) (e : Ev (A† = A)) : SymmOp S :=
  h.adj (h.congr (e.mono Eq.symm))

namespace Adj

theorem symm (h : Adj S T) : Adj T S := by
  intro v w; rw [swap, ← h, swap]

theorem neg (h : Adj S T) : Adj (-S) (-T) := by
  intro v w; change ip (-(S v)) w = ip v (-(T w)); rw [neg_ip, ip_neg, h]

variable {S' T' : Op}

theorem mul (h : Adj S T) (g : Adj S' T') : Adj (S*S') (T'*T) := by
  intro v w
  rw [Module.End.mul_apply, h, g]
  rfl

end Adj

/-! ### I -/

def J : Op := hoist (Complex.I • 1)

theorem repJ : Rep (Complex.I • 1) J := by
  apply Reg.rep
  intro k
  refine ⟨k, ?_⟩
  have e : OMB coarse (full k) (full k) (1 : Hy Mat) 1 := .one
  simpa only [mul_one] using e.smul (.const ‖Complex.I‖)

theorem Load.rot (h : Load x v) : Load (Complex.I • x) (J v) :=
  (repJ.ap h).congr (.of_forall (by intro; rw [MatOp.smul_ap, MatOp.one_ap]))

theorem JJ (v : Snow) : J (J v) = -v :=
  v.p.rot.rot.eq v.p.neg
    (.of_forall (by intro; rw [smul_smul, Complex.I_mul_I, neg_one_smul]))

theorem adjJ : Adj J (-J) :=
  repJ.adj (repJ.neg.congr (.of_forall (by
    intro; rw [MatOp.dag_smul, MatOp.dag_one, Complex.conj_I, neg_smul])))

theorem ip_rot (v w : Snow) : ip (J v) w = - ip v (J w) :=
  (adjJ v w).trans (ip_neg ..)

theorem L_rot (v : Snow) : L (J v) = L v := by
  rw [← sq_eq_sq₀ (L_nonneg _) (L_nonneg _), ← ip_self, ← ip_self, ip_rot, JJ, ip_neg, neg_neg]

theorem Rep.rot (h : Rep A S) (v : Snow) : S (J v) = J (S v) :=
  (h.ap v.p.rot).eq (h.ap v.p).rot (.of_forall (map_smul ..))

/-- We can usually work just with the real pairing because all our test
classes can also take a rotation. -/
theorem Load.pairing_im (h : Load x v) (g : Load y w) :
    Carry (pair x y).im (ip (J v) w) :=
  (h.rot.pairing g).congr (.of_forall (by
    intro; rw [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg]))

/-! ## Locality

We localize at pane galaxies. An operator acts on these germs
if agreement at a pane always passes through the operator.
-/

def Germ (i : HPane) (v w : Snow) := Agree v.rep w.rep i

@[expose] def Local (T : Op) := ∀ ⦃i v w⦄, Germ i v w → Germ i (T v) (T w)

@[expose] def Here (i : HPane) (v : Snow) := ∀ j, ¬ Galaxy i j → Germ j v 0

@[expose] def Region (i : HPane) (v : Snow) := ∀ j, ¬ Halo i j → Germ j v 0

variable {i : HPane} {u t : Snow}

theorem Here.region (h : Here i v) : Region i v :=
  fun j g => h j (fun e => g e.halo)

theorem Local.here (h : Local S) (g : Here i v) : Here i (S v) :=
  fun j e => by simpa only [map_zero] using h (g j e)

theorem Local.region (h : Local S) (g : Region i v) : Region i (S v) :=
  fun j e => by simpa only [map_zero] using h (g j e)

theorem Local.mul (h : Local S) (g : Local T) : Local (S*T) :=
  fun _ _ _ a => h (g a)

variable [GalaxyAPI]

namespace Load

theorem germ (h : Load x v) (g : Load y w) : Germ i v w ↔ Agree x y i :=
  let a := Agree.of_moot (i := i) h.diff
  let b := Agree.of_moot (i := i) g.diff
  ⟨fun e => (a.trans e).trans b.symm, fun e => (a.symm.trans e).trans b⟩

theorem here (h : Load x v) : Here i v ↔ RM.Near x i := by
  simp only [Here, near_iff, h.germ .zero]

theorem region (h : Load x v) : Region i v ↔ Around x i := by
  simp only [Region, around_iff, h.germ .zero]

end Load

namespace Germ

@[refl] theorem refl (v : Snow) : Germ i v v := Agree.rfl

theorem rfl : Germ i v v := refl _

theorem symm (h : Germ i v w) : Germ i w v := Agree.symm h

theorem trans (h : Germ i v w) (g : Germ i w u) : Germ i v u := Agree.trans h g

instance : Trans (Germ i) (Germ i) (Germ i) := ⟨trans⟩

theorem add (h : Germ i v w) (g : Germ i u t) : Germ i (v+u) (w+t) :=
  ((v.p.add u.p).germ (w.p.add t.p)).mpr (Agree.add h g)

theorem sub (h : Germ i v w) (g : Germ i u t) : Germ i (v-u) (w-t) :=
  ((v.p.sub u.p).germ (w.p.sub t.p)).mpr (Agree.sub h g)

theorem neg (h : Germ i v w) : Germ i (-v) (-w) :=
  (v.p.neg.germ w.p.neg).mpr (Agree.neg h)

theorem smul (h : Germ i v w) (a : Ash) : Germ i (a • v) (a • w) :=
  ((v.p.smul a.c).germ (w.p.smul a.c)).mpr (Agree.smul_real h a.poly)

theorem eq (h : ∀ j, Germ j v w) : v = w :=
  (v.p.eq_iff w.p).mpr (moot_of_agree h)

end Germ

theorem Local.sub (h : Local S) (g : Local T) : Local (S-T) :=
  fun _ _ _ a => (h a).sub (g a)

theorem Local.add (h : Local S) (g : Local T) : Local (S+T) :=
  fun _ _ _ a => (h a).add (g a)

theorem Here.eq_zero (h : Here i v) (g : Germ i v 0) : v = 0 :=
  v.p.eq_zero.mpr ((v.p.here.mp h).moot ((v.p.germ .zero).mp g))

theorem localJ : Local J := by
  intro i v w h
  exact (v.p.rot.germ w.p.rot).mpr (Agree.smul h (.const _))

theorem Rep.on_germs [BrightSky] (h : Rep A S) (g : Deep A) : Local S := by
  obtain ⟨k, l⟩ := h.reg.lbd
  intro i v w f
  obtain ⟨s, hs⟩ := exists_gt (max k 0)
  exact ((h.ap v.p).germ (h.ap w.p)).mpr
    (Agree.op_high (a := .F) f g l ((v.silk.sub w.silk) s)
      (le_of_lt (max_lt_iff.mp hs).2)
      (max_lt_iff.mp hs).1)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy
