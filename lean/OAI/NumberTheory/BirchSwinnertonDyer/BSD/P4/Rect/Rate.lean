module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.CanSwitch

/-!
# Numerical data for testing raw diagrams

* Lower and upper margins on section widths.
* Fee for changing stars (independent of cutoff).
* Subdivision guard.

This data can be made uniform over each placed family used below.
Importantly none of it is part of the *quiver*, and it is not required
that maps of raw diagrams respect it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open P3.Stars

open Wide Filter

structure Rate (p : Cfg) where
  /-- If total pole degree is ≥ this, the high-section regime applies.
  Vertices below this threshold will be set to zero artificially. -/
  ceil : p.Plays → ℝ → ℝ
  /-- Detection threshold. -/
  floor : p.Plays → ℝ → ℝ
  mono : ∀ s, Monotone (ceil s)
  /-- Worst-case cost needed to change stars. -/
  fee : p.Plays → p.Plays → Fee p.V
  free : ∀ s t : p.Plays, Elem s t → fee s t = 1
  speed {s t : p.Plays} (v : p.V) (st : s ≤ t) (live : t.val.mask.Nonempty)
    {d e : ℝ} (hd : Aster.Delay d s.val t.val) (he : e < d) :
    ∀ᶠ h in atTop, Real.exp (h + e) ≤ (fee s t v).edge (Real.exp h)
  guard : BinaryCut ℝ Unit → PVec p
  nonneg : ∀ c, 0 ≤ guard c


namespace Rate

variable {p : Cfg}

abbrev High (r : Rate p) (s : p.Plays) (c : ℝ) (a : PVec p) :=
  r.ceil s c ≤ deg a

abbrev Low (r : Rate p) (s : p.Plays) (c : ℝ) (a : PVec p) :=
  deg a ≤ r.floor s c

/-- Criterion for the corresponding carry to be used. -/
structure Trip (r : Rate p) (s t : p.Plays) (c : ℝ) (a : PVec p) (d : ℝ) (b : PVec p) : Prop where
  le : s ≤ t
  cut : s.val.CanSwitch t.val c d
  src : r.High s c a
  dst : r.High t d b
  pay : (r.fee s t).pay a ≤ b

/-- Criterion for the corresponding scroll to be used. -/
structure Cost (r : Rate p) (s t : p.Plays) (v : p.V) (k l k' l' : ℝ) : Prop where
  le : s ≤ t
  left : k' ≤ (r.fee s t v).edge k
  right : l' ≤ (r.fee s t v).edge l

variable {r : Rate p} {s t : p.Plays} {c d : ℝ} {a b : PVec p}

theorem High.mono (h : r.High s c a) (ab : a ≤ b) : r.High s c b :=
  h.trans (deg_mono ab)

theorem High.lower (h : r.High s d a) (cd : c ≤ d) : r.High s c a :=
  (r.mono s cd).trans h


theorem Trip.elem (e : Elem s t) (hc : r.High s c a) (hd : r.High t d b)
    (cd : c ≤ d) (ab : a ≤ b) : r.Trip s t c a d b :=
  ⟨e.le, Aster.canSwitch_same e.root cd, hc, hd, by
    rwa [r.free s t e, Fee.one_pay]⟩

theorem High.trip (h : r.High s c a) (k : r.High s d b)
    (cd : c ≤ d) (ab : a ≤ b) : r.Trip s s c a d b :=
  .elem ⟨le_rfl,rfl⟩ h k cd ab

theorem High.inc (h : r.High s c a) (ab : a ≤ b) : r.Trip s s c a c b :=
  h.trip (h.mono ab) le_rfl ab

theorem High.cut (h : r.High s d a) (cd : c ≤ d) : r.Trip s s c a d a :=
  (h.lower cd).trip h cd le_rfl

theorem High.refl (h : r.High s c a) : r.Trip s s c a c a :=
  h.inc le_rfl

variable {v : p.V} {k l k' l' : ℝ}

theorem Cost.elem (e : Elem s t) (hk : k' ≤ k) (hl : l' ≤ l) : r.Cost s t v k l k' l' :=
  ⟨e.le, by simpa [r.free s t e], by simpa [r.free s t e]⟩

theorem Cost.self (hk : k' ≤ k) (hl : l' ≤ l) : r.Cost s s v k l k' l' :=
  .elem ⟨le_rfl,rfl⟩ hk hl

@[simp] theorem fee_self (r : Rate p) (s : p.Plays) : r.fee s s = 1 :=
  r.free _ _ ⟨le_rfl,rfl⟩


end Rate

/-- Switching costs are achievable; height part of the cost. -/
theorem eventually_above (w : Window) :
    ∀ᶠ c in atTop, ∀ x, Real.exp x * w x < Real.exp c := by
  obtain ⟨b,h⟩ := (w.compact.image (Real.continuous_exp.mul w.smooth.continuous)).bddAbove
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_gt_atTop b)] with c hc x
  by_cases e : w x = 0
  · simp [e, Real.exp_pos]
  · exact lt_of_le_of_lt (h ⟨x, subset_tsupport _ e,rfl⟩) hc

theorem eventually_switch (s t : Scene) (c) :
    ∀ᶠ d in atTop, s.CanSwitch t c d := by
  let w := t.wind s.root ()
  obtain ⟨b,h⟩ := w.compact.bddAbove
  filter_upwards [eventually_ge_atTop c, eventually_above w,
    eventually_ge_atTop (c+b)] with d cd high far
  exact ⟨fun _ ↦ cd, fun _ _ x p ↦ ⟨(high x).le,
    (add_le_add le_rfl (h (subset_tsupport _ p.ne'))).trans far⟩⟩

theorem tendsto_deg (p : Cfg) :
    Tendsto (deg : PVec p → ℝ) atTop atTop :=
  tendsto_atTop.mpr fun b ↦
    (eventually_ge_atTop (Finsupp.single (Classical.ofNonempty : p.V) b)).mono fun a h ↦ by
      simpa using deg_mono h


theorem Rate.eventually_high {p : Cfg} (r : Rate p) (s) (c) :
    ∀ᶠ a in atTop, r.High s c a :=
  (tendsto_deg p).eventually (eventually_ge_atTop (r.ceil s c))

theorem Rate.eventually_trip {p : Cfg} (r : Rate p) {s t} (st : s ≤ t) {c a}
    (ha : r.High s c a) :
    ∀ᶠ d in atTop, ∀ᶠ b in atTop, r.Trip s t c a d b := by
  filter_upwards [eventually_switch s t c] with d hd
  filter_upwards [r.eventually_high t d, eventually_ge_atTop ((r.fee s t).pay a)] with b hb ab
  exact ⟨st,hd,ha,hb,ab⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
