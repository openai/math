module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Catch

/-!
# Split-prime leap belt

The crossing of a negative and a positive arc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier

open Langlands
open _root_.MeasureTheory Langlands.TimeGroup Set Pump Surface

variable {μ : Mission} {k : ℕ} {σ : Scale}
open scoped Classical

def outward (i : Bool) (x : ℝ) := if i then x else -x

lemma outward_flip (i x) : outward (!i) x = -outward i x := by
  cases i <;> simp [outward]

def scope (a : Arc μ k) (i : Bool) (p : Nat.Primes) :=
  {x : Step μ k | pitch μ x + outward i (logPrime p) ∈ a.win}

lemma scope_meas (a : Arc μ k) (i p) : MeasurableSet (scope a i p) :=
  (continuous_fst.toAdd.add continuous_const).measurable measurableSet_Ioc

/-- Leap belt, slope 1. -/
def leap (b a : Arc μ k) (u : Pool μ) : Belt b.band a.band where
  toMatches := trap u b (scope a true) 1
  l := b.find
  r := a.find
  low := false

variable {b a : Arc μ k} {u : Pool μ} {w : Match μ k}

lemma leap_left : b.Captures (leap b a u).toMatches (scope a true) :=
  trap_captures _ _ _ _ (scope_meas _ _)

private lemma hop {j : Bool} {n : ℤ}
    (qn : ∀ y : ℝ, outward j y = n * y)
    {i : Ray μ k} (p : i.p ∈ μ.C.split)
    (h : b.ray i ∈ b.zone ∧ b.ray i ∈ scope a j i.p) :
    a.ray i = advance i n (b.ray i) ∧
    a.ray i ∈ a.zone ∧ a.ray i ∈ scope b (!j) i.p := by
  obtain ⟨l,e⟩ := advance_lights b a p ⟨_,h.1⟩ n (by rw [← qn]; exact h.2)
  refine ⟨e,l.in_zone,?_⟩
  rw [scope,mem_ofPred_eq,e,advance_pitch,outward_flip,qn,add_neg_cancel_right]
  exact h.1.1

lemma leap_right : a.Captures (leap b a u).toMatches (scope b false) where
  meas := scope_meas _ _
  sel i h := (leap_left.sel i h).trans
    ⟨fun z => (hop (n := 1) (by simp [outward]) (u.split _ h) z).2,
      fun z => (hop (n := -1) (by simp [outward]) (u.split _ h) z).2⟩

lemma leap_revisit : Revisit (leap b a u).toMatches b a 1 :=
  ⟨leap_right.caught, fun i h => (hop (n := 1) (by simp [outward]) (u.split _ h.1)
    ((leap_left.sel i h.1).mp h.2)).1⟩

lemma leap_good : (leap b a u).toMatches.Good :=
  trap_good _ _ _ _ (scope_meas _ _) one_pos

namespace Arc

variable (b)

/-- Signed distance of pitch coordinate to zero. -/
abbrev dist (y) := outward b.i y
abbrev center := b.dist b.x

structure Outer : Prop where
  frame : b.Framed
  far : beyond k + 1 ≤ b.center
  tilt : b.i ≠ b.falls

lemma scope_iff (j p x) :
    x ∈ scope b j p ↔
      logPrime p ∈ pane b.r (!j) (outward j b.x - outward j (pitch μ x)) := by
  cases j <;> simp [scope,outward,pane,win,Width.span] <;>
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

lemma density_curved (e : b.i ≠ b.falls) (y) :
    b.density b.i y = b.a * Real.exp (b.dist y) := b.curving _ e y

lemma shift {y} (m : y ∈ b.win) : |b.dist y - b.center| ≤ b.r.w := by
  rw [dist,center,dist,outward,outward]
  split
  · exact b.r.diff m
  · rw [← neg_sub',abs_neg]
    exact b.r.diff m

variable {b}

lemma beyond_nn (k) : 0 ≤ beyond k := by unfold beyond base wave; positivity

lemma Outer.pos (h : b.Outer) {y} (m : y ∈ b.win) : 0 < b.dist y := by
  linarith [h.far,(abs_le.mp (b.shift m)).1,b.r.small,beyond_nn k]

lemma Outer.lure (h : b.Outer) {x} (m : x ∈ b.zone) :
    b.lure 1 x = Real.exp (-b.dist (pitch μ x)) := by
  have p := h.pos m.1
  unfold Arc.lure route rayFactor
  rw [one_mul]
  change min 1 (Real.exp (pitch μ x)) / _ = _
  unfold dist outward at p ⊢
  revert p
  cases b.i <;> intro p
  · simp only [tint,Bool.false_eq_true, ↓reduceIte,div_one,neg_neg] at *
    exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith))
  · simp only [tint, ↓reduceIte] at *
    rw [min_eq_left (Real.one_le_exp p.le),Real.exp_neg, one_div]

lemma Outer.flat (h : b.Outer) {x} (m : x ∈ b.zone) : b.foot 1 x = b.a := by
  rw [← lure_density, h.lure m, b.density_curved h.tilt, mul_left_comm, ← Real.exp_add]
  simp

lemma Outer.footprint (h : b.Outer) (s : w.s = 1) {i} (l : b.Lights i) :
    w.foot b.band.D i = b.a := by
  rw [h.frame.footprint l,s,h.flat l.in_zone]

lemma Outer.cost (h : b.Outer) :
    b.band.T = b.a * Real.exp b.center * breadth μ b.r :=
  h.frame.T.trans (b.mass_curving h.tilt)

lemma Outer.disjoint (h : b.Outer) (g : a.Outer) (e : a.i = !b.i) :
    Disjoint b.win a.win :=
  Set.disjoint_left.mpr fun y m n => by
    have z := g.pos n
    rw [dist,e,outward_flip] at z
    exact not_lt_of_ge (neg_nonpos.mpr (h.pos m).le) z

lemma pane_abs {r : Width} {j x y} (m : y ∈ pane r j x) : |y-x| ≤ r.w := by
  cases j
  · exact r.diff m
  · exact abs_le.mpr ⟨by linarith [m.1], by linarith [m.2]⟩

variable {r : Width}

/-- Arrange pool around total signed span. -/
structure Hoard (u : Pool μ) (b a : Arc μ k) (r : Width) : Prop where
  cap : b.r.w + a.r.w < r.w
  site : u.At r (b.center + a.center)

lemma Hoard.flip (h : Hoard u b a r) : Hoard u a b r :=
  ⟨by rw [add_comm]; exact h.cap,by rw [add_comm]; exact h.site⟩

lemma Hoard.visits (h : Hoard u b a r) (s : w.primes = u.s) (e : a.i = !b.i)
    {x} (m : x ∈ b.zone) :
    Arc.visits w (scope a a.i) x =
      weight (window μ a.r (!a.i) (a.center + b.dist (pitch μ x))) := by
  have n : outward a.i (pitch μ x) = -b.dist (pitch μ x) := by rw [e,outward_flip]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  rw [Finset.mem_filter,s,h.site.mem,mem_window,a.scope_iff,n,sub_neg_eq_add]
  constructor
  · exact fun z => ⟨z.1.1,z.2⟩
  · rintro ⟨d,t⟩
    refine ⟨⟨d,?_⟩,t⟩
    have := abs_le.mp (pane_abs t)
    have := abs_le.mp (b.shift m.1)
    constructor <;> linarith [h.cap]

structure Flares (b : Arc μ k) (j : Bool) (σ : Scale) : Prop extends b.Outer where
  side : b.i = j
  hot : b.band.Hot σ j
  precise : Precise μ b.r σ k

lemma Flares.marginal {j} (f : Flares a j σ) (g : b.Outer) (e : a.i = !b.i)
    (h : Hoard u b a r) (s : w.primes = u.s) (t : w.s = 1) (z : w.Good)
    (c : b.Captures w (scope a j)) (d : a.Caught w) :
    w.Marginal σ b.band a.band := by
  have ja := f.side
  subst j
  refine g.frame.marginal z c (M := a.a) (fun _ l => f.toOuter.footprint t (d l)) ?_
  intro x m
  rw [t,div_one,g.lure m,h.visits s e m,f.toOuter.cost]
  have n := f.precise (!a.i) (a.center + b.dist (pitch μ x))
    (by linarith [f.far,g.pos m.1])
  have e : ∀ y, Real.exp (a.center+y) * breadth μ a.r * (a.a * Real.exp (-y))
      = a.a * Real.exp a.center * breadth μ a.r := fun y => by
        rw [Real.exp_add,Real.exp_neg]
        field_simp
  rw [← e (b.dist (pitch μ x))]
  exact n.scale (mul_nonneg a.pos.le (Real.exp_pos _).le)

end Arc

variable {r : Width}

lemma leap_valid (h : b.Flares false σ) (g : a.Flares true σ)
    (p : Arc.Hoard u b a r) : (leap b a u).Valid σ := by
  have e : a.i = !b.i := by rw [h.side,g.side]; rfl
  exact
    { left := h.frame.good
      right := g.frame.good
      ok := leap_good
      l := h.frame.hits leap_left.caught one_pos
      r := g.frame.hits leap_right.caught one_pos
      apart := h.frame.apart g.frame (h.toOuter.disjoint g.toOuter e)
      large := h.hot.large.trans (le_mul_of_one_le_right h.hot.pos.le
        (by linarith [big g.hot]))
      tight := tight h.hot g.hot
      marg_l := g.marginal h.toOuter e p rfl rfl leap_good leap_left leap_right.caught
      marg_r := h.marginal g.toOuter (by rw [e,Bool.not_not]) p.flip
        rfl rfl leap_good leap_right leap_left.caught }

lemma leap_third (h : b.Outer) (g : a.Outer)
    {v : Pole μ k} (p : Arc.Hoard v.u b a r) (l : b.a + a.a ≤ v.b)
    {C : ℝ} (c : 0 ≤ C)
    (m : v.b^2 ≤ C^2 * ((b.a * breadth μ b.r) * (a.a * breadth μ a.r))) :
    (leap b a v.u).Third v.band v.find C := by
  have cap : v.foot (leap b a v.u).s = v.b := by
    change ratio v.i 1 * _ = _
    simp [ratio]
  refine Enough.axis ?_ rfl leap_left.caught
  rw [cap]
  refine ⟨leap_good,h.frame.compact,g.frame.compact,c,?_,?_⟩
  · intro i d
    rw [h.footprint rfl (leap_left.caught d),g.footprint rfl (leap_right.caught d)]
    exact l
  · rw [h.cost,g.cost]
    change v.u.total * _ / 1 ≤ _
    rw [div_one]
    have t := p.site.upper
    have y : v.u.total ≤ Real.exp (b.center+a.center) :=
      t.trans (by
        rw [mul_left_comm]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (by linarith [breadth_le μ r]))
    refine (mul_le_mul y m (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_add]; ring


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
