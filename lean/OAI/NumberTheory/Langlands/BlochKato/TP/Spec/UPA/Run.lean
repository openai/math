module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo.PhotoOps
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Lattice

/-!
# Geometry in a run of trials

Radius upper bounds and budgets admit o(gap size) errors.
Lower bounds and cuts are exact.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

open Filter

set_option backward.isDefEq.respectTransparency.types false in
structure Run (ι C T : Type) [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι] where
  F : Frame ι C
  charge : T → C
  raw : T → Plain ι
  E : Set (Word T)
  O : Output (Frame.plain ι) raw E False
  up : Upgrade F charge O
  D : Test ι T True
  I : Type
  l : Filter I
  [ne : l.NeBot]
  J : I → Finset (Request T D.s.index)
  t : ∀ i, Trial O.M D (J i)
  small : ∀ c, 0 < c → ∀ᶠ i in l, (t i).u ≤ c
  demand : ∀ r, ∀ᶠ i in l, r ∈ J i

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run

open Filter

attribute [instance] ne

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    (s : Run ι C T)

abbrev R := Limit s.l (fun _ => s.O.X)
abbrev P := Photo.id s.l (fun _ => s.O.X)
abbrev q := Limit.q s.l (fun _ => s.O.X)
abbrev B := s.O.M.B

private def low (a : ℝ) : AddSubgroup s.O.X where
  carrier := {x | s.B.Below a x}
  zero_mem' := map_zero _
  add_mem' := add_low
  neg_mem' := fun hx => by
    show s.B.cut a (-_) = _
    rw [map_neg,hx]

def above (b : ℝ) : AddSubgroup s.R :=
  s.P.sub (fun _ => (s.B.cut b).ker)

def below (a : ℝ) : AddSubgroup s.R :=
  ⨅ (c : ℝ) (_ : 0 < c), s.P.sub (fun i => s.low (a+c*(s.t i).u))

def box (p : C) : AddSubgroup s.R :=
  ⨅ (c : ℝ) (_ : 0 < c), s.P.sub (fun i => s.up.wide (p+s.F.j (pad (c*(s.t i).u))))

variable {x y : s.R} {xs ys : s.I → s.O.X} {a b : ℝ} {p : C}

theorem mem_above (r : s.P.Rep x xs) :
    x ∈ s.above b ↔ ∀ᶠ i in s.l, s.B.Above b (xs i) :=
  r.sub_mem _

theorem mem_below (r : s.P.Rep x xs) :
    x ∈ s.below a ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in s.l, s.B.Below (a+c*(s.t i).u) (xs i) := by
  simp only [below, AddSubgroup.mem_iInf, r.sub_mem]
  rfl

theorem mem_box (r : s.P.Rep x xs) :
    x ∈ s.box p ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in s.l, xs i ∈ s.up.wide (p+s.F.j (pad (c*(s.t i).u))) := by
  simp only [box, AddSubgroup.mem_iInf, r.sub_mem]

theorem bound (r : s.P.Rep x xs) (h : x ∈ s.below a) :
    ∀ᶠ i in s.l, s.B.Below (a+(s.t i).u) (xs i) := by
  simpa only [one_mul] using (s.mem_below r).mp h 1 one_pos

theorem sq (x : s.R) (h : x*x=0) : x=0 := by
  obtain ⟨_,r⟩ := s.P.represents x
  rw [r.eq s.P.zero]
  exact (((r.mul r).eq s.P.zero).mp h).mono fun _ => s.O.valid.reduced _

theorem above_zero (x) : x ∈ s.above 0 :=
  (s.mem_above (s.P.represents_rep x)).mpr (Eventually.of_forall fun _ => s.B.above_zero _)

theorem above_anti (h : a ≤ b) : s.above b ≤ s.above a := by
  intro x
  obtain ⟨_,r⟩ := s.P.represents x
  rw [s.mem_above r, s.mem_above r]
  exact fun g => g.mono fun _ hi => hi.mono h

theorem below_mono (h : a ≤ b) : s.below a ≤ s.below b := by
  intro x
  obtain ⟨_,r⟩ := s.P.represents x
  rw [s.mem_below r,s.mem_below r]
  exact fun g c pos => (g c pos).mono fun _ hi => hi.mono (add_le_add_left h _)

theorem above_mul : x ∈ s.above a → y ∈ s.above b → x*y ∈ s.above (a+b) := by
  obtain ⟨_,r⟩ := s.P.represents x; obtain ⟨_,t⟩ := s.P.represents y
  rw [s.mem_above r,s.mem_above t,s.mem_above (r.mul t)]
  intro h g
  filter_upwards [h,g] with _ h g using h.mul g

theorem below_mul : x ∈ s.below a → y ∈ s.below b → x*y ∈ s.below (a+b) := by
  obtain ⟨_,r⟩ := s.P.represents x; obtain ⟨_,t⟩ := s.P.represents y
  rw [s.mem_below r,s.mem_below t,s.mem_below (r.mul t)]
  intro h g c pos
  filter_upwards [h _ (half_pos pos),g _ (half_pos pos)] with _ h g
  apply (h.mul g).mono
  linarith

theorem box_mul {q : C} : x ∈ s.box p → y ∈ s.box q → x*y ∈ s.box (p+q) := by
  obtain ⟨_,r⟩ := s.P.represents x; obtain ⟨_,t⟩ := s.P.represents y
  rw [s.mem_box r,s.mem_box t,s.mem_box (r.mul t)]
  intro h g c pos
  filter_upwards [h _ (half_pos pos),g _ (half_pos pos)] with i h g
  have e : (pad (c*(s.t i).u) : Plain ι) =
      pad ((c/2)*(s.t i).u) + pad ((c/2)*(s.t i).u) := by
    ext <;> simp [pad] <;> linarith
  rw [e,map_add,add_add_add_comm]
  exact s.up.mul_mem h g

def cut (a : ℝ) : s.R →+ s.R := (Photo.Closed.id (fun _ => s.B.cut a)).op

theorem cut_rep (r : s.P.Rep x xs) (b) :
    s.P.Rep (s.cut b x) (fun i => s.B.cut b (xs i)) :=
  r.op _

theorem cut_nonpos (h : b ≤ 0) (x) : s.cut b x = 0 :=
  ((s.cut_rep (s.P.represents_rep x) b).eq s.P.zero).mpr
    (Eventually.of_forall fun _ => s.B.cut_nonpos h _)

theorem cut_lo (x) : s.cut b x ∈ s.below b :=
  (s.mem_below (s.cut_rep (s.P.represents_rep x) b)).mpr fun _ pos =>
    Eventually.of_forall fun i =>
      (s.B.below_cut ..).mono (le_add_of_nonneg_right (mul_pos pos (s.t i).pos).le)

theorem cut_hi (x) : x - s.cut b x ∈ s.above b := by
  obtain ⟨_,r⟩ := s.P.represents x
  exact (s.mem_above (r.sub (s.cut_rep r b))).mpr
    (Eventually.of_forall fun _ => s.B.above_sub_cut ..)

theorem cut_box (b) : x ∈ s.box p → s.cut b x ∈ s.box p := by
  obtain ⟨_,r⟩ := s.P.represents x
  rw [s.mem_box r,s.mem_box (s.cut_rep r b)]
  exact fun g c pos => (g c pos).mono fun _ => s.up.cut_mem b

theorem on_hi (h : x ∈ s.above b) : s.cut b x = 0 := by
  obtain ⟨_,r⟩ := s.P.represents x
  exact ((s.cut_rep r b).eq s.P.zero).mpr ((s.mem_above r).mp h)

theorem kill (j p) (hp : s.F.width j p < 0) (x) (hx : x ∈ s.box p) : x=0 := by
  obtain ⟨_,r⟩ := s.P.represents x
  rw [r.eq s.P.zero]
  filter_upwards [(s.mem_box r).mp hx 1 one_pos,
    s.small (-s.F.width j p / 4) (by linarith)] with i h g
  refine s.up.kill j _ ?_ _ h
  rw [map_add,s.F.width_j,one_mul]
  change _ + ((s.t i).u + (s.t i).u) < 0
  linarith

theorem sq_le (c : ℝ) (pos : 0 < c) : ∀ᶠ i in s.l, (s.t i).u^2 ≤ c*(s.t i).u := by
  filter_upwards [s.small c pos] with i h
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right h (s.t i).pos.le

theorem box_plain (r : s.P.Rep x xs) (p : Plain ι)
    (h : ∀ i, Positive s.B.toSpectrum (xs i) ∧ xs i ∈ s.B.box (p+pad ((s.t i).u^2))) :
    x ∈ s.box (s.F.j p) := by
  rw [s.mem_box r]
  intro c pos
  filter_upwards [s.sq_le c pos] with i g
  obtain ⟨⟨I,hi,hx⟩,hb⟩ := h i
  rw [← map_add, s.up.plain I hi _ hx]
  exact s.B.box_mono (add_le_add le_rfl (fun _ => ⟨g,g⟩)) hb

variable [IsOrderedAddMonoid C]

theorem box_mono : Monotone s.box := by
  intro _ _ h x
  obtain ⟨_,r⟩ := s.P.represents x
  rw [s.mem_box r,s.mem_box r]
  exact fun g c pos => (g c pos).mono fun _ hx => s.up.mono (add_le_add_left h _) hx

theorem box_inter {q : C} : x ∈ s.box p → x ∈ s.box q → x ∈ s.box (p⊓q) := by
  obtain ⟨_,r⟩ := s.P.represents x
  rw [s.mem_box r,s.mem_box r,s.mem_box r]
  intro g h c pos
  filter_upwards [g c pos,h c pos] with i g h
  rw [inf_add]
  exact s.up.inf_mem g h

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run
