module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac

/-!
# Scalar knobs for ordinary wave packets

Part of the compact wave machinery (ADS, esp. `breact`).

* Each year furnishes an ordered set of ordinary pens (wave packets).
* Knowing the valuation of the year's large frequency parameter `X`,
  the shelves prescribe many separated valuations for use by these pens.
* Here, fix the actual small positive parameters (`knob`) having those
  valuations, as well as wave amplitudes. They admit real renderings
  just in terms of `X` and standard finite parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast]

/-- Just the data needed for the knobs and amplitudes. -/
structure Leaflet (A : Type) where
  page : Menu
  X : A

@[expose] def Almanac.leaflet {A : Type} (s : Almanac A) : Leaflet A := ⟨s.page, s.X⟩

namespace Leaflet

variable {A : Type} [Field A]

section Widths

omit [Forecast] in
private def depth (p : Year.Page) (i : ℕ) : ℕ :=
  c 100 * c 110 ^ (1048576 * p.val + min i 1048575)

private theorem depth_width (y : Year) (p : Year.Page) (i : ℕ) :
    y.width p i = depth p i * y.x := by
  rw [Year.width_formula, Year.shelf_formula, Year.B0, depth, Nat.cast_mul, Nat.cast_pow,
      mul_assoc, mul_comm y.x]

def scale (l : Leaflet A) (p : Year.Page) (i : ℕ) : A :=
  (l.X⁻¹) ^ depth p i

/-- Scalar knobs on an ordinary pen's page. -/
@[expose] def knob (l : Leaflet A) (a : Year.Cell) (i : ℕ) : A :=
  l.scale (Year.penPage a) i

abbrev tau (l : Leaflet A) (a : Year.Cell) : A := l.knob a 20000
abbrev mesh (l : Leaflet A) (a : Year.Cell) : A := l.knob a 45000
abbrev ratio (l : Leaflet A) (a : Year.Cell) : A := l.knob a 120000 / l.knob a 400000 ^ 2

variable [Zoom]

structure Good (l : Leaflet K) (y : Year) : Prop where
  page : l.page = y.menu
  pos : 0 < l.X
  exactPrice : ExactPrice (-y.x) l.X

structure Link (l : Leaflet K) (r : Hy (Leaflet ℝ)) : Prop where
  page : Ev (r.page = l.page)
  X : Reads l.X r.X

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Almanac.Link.leaflet {s : Almanac K} {r : Hy (Almanac ℝ)}
    (h : s.Link r) : s.leaflet.Link r.leaflet := ⟨h.page, h.X⟩

variable {l : Leaflet K} {r : Hy (Leaflet ℝ)} {y : Year}

theorem Good.scale_pos (h : l.Good y) (p i) : 0 < l.scale p i := by
  unfold scale; exact pow_pos (inv_pos.mpr h.pos) _

theorem Good.knob_pos (h : l.Good y) (a i) : 0 < l.knob a i := h.scale_pos _ _

theorem Good.ratio_pos (h : l.Good y) (a) : 0 < l.ratio a :=
  div_pos (h.knob_pos ..) (pow_pos (h.knob_pos ..) _)

theorem Good.scale (h : l.Good y) (p i) : ExactPrice (y.width p i) (l.scale p i) := by
  rw [depth_width]
  exact ExactPrice.pow (by simpa only [neg_neg] using h.exactPrice.inv) _

theorem Good.knob (h : l.Good y) (a i) : ExactPrice (y.pen a i) (l.knob a i) := h.scale _ _

theorem Good.ratio (h : l.Good y) (a) :
    ExactPrice (y.pen a 120000 - 2 * y.pen a 400000) (l.ratio a) :=
  (h.knob ..).div (by simpa only [Nat.cast_ofNat] using (h.knob a 400000).pow 2)

theorem Link.scale (h : l.Link r) (g : l.Good y) (p i) :
    Reads (l.scale p i) (r.scale p i) := (h.X.inv g.pos.ne').pow _

theorem Link.knob (h : l.Link r) (g : l.Good y) (a i) :
    Reads (l.knob a i) (r.knob a i) := h.scale g _ _

theorem Link.ratio (h : l.Link r) (g : l.Good y) (a) :
    Reads (l.ratio a) (r.ratio a) :=
  (h.knob g ..).div ((h.knob g ..).pow 2) (pow_ne_zero _ (g.knob_pos ..).ne')

end Widths
end Leaflet

section Root
omit [Request] [Design] [Forecast]

private def bulb {A : Type} [Field A] [LinearOrder A] (x : A) (n : ℕ) : A :=
  Classical.epsilon fun y => 0 ≤ y ∧ y ≤ x+1 ∧ y ^ n = x

variable {n : ℕ}

private theorem bulb_real {x : ℝ} (hx : 0 < x) (hn : 0 < n) :
    0 ≤ bulb x n ∧ bulb x n ≤ x+1 ∧ bulb x n ^ n = x := by
  refine Classical.epsilon_spec (p := fun y => 0 ≤ y ∧ y ≤ x+1 ∧ y ^ n = x) ?_
  have lo : 0 ^ n ≤ x := (zero_pow hn.ne').le.trans hx.le
  have hi : x ≤ (x+1) ^ n := (le_add_of_nonneg_right zero_le_one).trans
    ((pow_one _).ge.trans (pow_le_pow_right₀ (le_add_of_nonneg_left hx.le) hn))
  obtain ⟨y, ⟨yl, yu⟩, h⟩ := intermediate_value_Icc
    (add_nonneg hx.le zero_le_one) (continuous_id.pow n).continuousOn ⟨lo, hi⟩
  exact ⟨y, yl, yu, h⟩

variable [Zoom] {a : K}

private theorem bulb_lifts {x : Hy ℝ} (hx : Reads a x) (ha : 0 < a) (hn : 0 < n) :
    Reads (bulb a n) (bulb x n) ∧ 0 < bulb a n ∧ bulb a n ^ n = a := by
  have ev := (hx.ev_pos ha).mono fun h => bulb_real h hn
  have m : Moderate (bulb x n) := (hx.moderate.add (.const 1)).of_bound
    (.of_le (ev.mono (·.1)) (ev.mono (·.2.1)))
  obtain ⟨b, hb⟩ := m.exists_value
  have l := hb.nonneg (ev.mono (·.1))
  have u := hb.le (hx.add .one) (ev.mono (·.2.1))
  have e := (hb.pow n).eq hx (ev.mono (·.2.2))
  have f := Classical.epsilon_spec (p := fun y => 0 ≤ y ∧ y ≤ a+1 ∧ y ^ n = a) ⟨b,l,u,e⟩
  have k : bulb a n = b := (pow_left_inj₀ f.1 l hn.ne').mp (f.2.2.trans e.symm)
  rw [k]
  refine ⟨hb, l.lt_of_ne ?_, e⟩
  rintro rfl
  exact ha.ne ((zero_pow hn.ne').symm.trans e)

private theorem bulb_exact (ha : 0 < a) (hn : 0 < n) {p : ℝ}
    (h : ExactPrice p a) :
    0 < bulb a n ∧ ExactPrice (p / n) (bulb a n) := by
  have ⟨hp, e⟩ := (bulb_lifts (.rep a) ha hn).2
  obtain ⟨q,g⟩ := exists_exact hp.ne'
  have eq : p = n*q := h.uniq (e ▸ (g.pow n))
  rw [eq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact ⟨hp,g⟩

end Root

/-- Target wave price.

* Transactions: nominal.
* Soloiso (aka isotropic-compensation waves): cheap on the four
  bargain ranks L, O, H, C (indices less than 4), or on a reserve
  batch; otherwise a hundred times the cheap price.
-/
@[expose] def Year.fare (y : Year) (j : Year.Rank) (last iso : Bool) : ℝ :=
  if iso then
    if last ∨ j.val < 4 then y.cheap j else 100 * y.cheap j
  else y.p j

namespace Leaflet

private def count (j : Year.Rank) (last iso : Bool) : ℕ :=
  if iso then
    if last ∨ j.val < 4 then 1 else 100
  else 10 ^ 14

private theorem fare_eq (y : Year) (j : Year.Rank) (last iso : Bool) :
    y.fare j last iso = count j last iso * y.cheap j := by
  unfold Year.fare count
  split
  · split
    · rw [Nat.cast_one, one_mul]
    · rw [Nat.cast_ofNat]
  · rw [Nat.cast_pow, Nat.cast_ofNat, Year.cheap, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))]

private def depthAmp (p : Menu) (j : Year.Rank) : ℕ :=
  p.ratio * p.v 234.5 * (10 ^ 32) ^ j.val

private theorem depthAmp_p (y : Year) (j : Year.Rank) :
    y.p j = depthAmp y.menu j * y.x := by
  rw [Year.p, Year.f, depthAmp, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc y.x, mul_assoc y.x, mul_comm y.x]

/-- Actual positive scale of wave amplitude. -/
def amplitude {A : Type} [Field A] [LinearOrder A] (l : Leaflet A)
    (j : Year.Rank) (last iso : Bool) : A :=
  bulb ((l.X⁻¹) ^ depthAmp l.page j) (10 ^ 14) ^ count j last iso

variable [Zoom] {l : Leaflet K} {r : Hy (Leaflet ℝ)} {y : Year}

private theorem amp0 (h : l.Good y) (j : Year.Rank) :
    0 < bulb ((l.X⁻¹) ^ depthAmp l.page j) (10 ^ 14) ∧
    ExactPrice (y.cheap j) (bulb ((l.X⁻¹) ^ depthAmp l.page j) (10 ^ 14)) := by
  rw [h.page, Year.cheap, depthAmp_p, ← Nat.cast_ofNat (R := ℝ) (n := 10), ← Nat.cast_pow]
  exact bulb_exact (pow_pos (inv_pos.mpr h.pos) _) (by decide)
    (ExactPrice.pow (by simpa only [neg_neg] using h.exactPrice.inv) _)

theorem Good.amplitude_pos (h : l.Good y) (j last iso) :
    0 < l.amplitude j last iso :=
  pow_pos (amp0 h j).1 _

theorem Good.amplitude (h : l.Good y) (j last iso) :
    ExactPrice (y.fare j last iso) (l.amplitude j last iso) := by
  rw [fare_eq]
  exact (amp0 h j).2.pow _

theorem Link.amplitude (h : l.Link r) (g : l.Good y) (j last iso) :
    Reads (l.amplitude j last iso) (r.amplitude j last iso) := by
  apply Reads.pow
  apply (bulb_lifts _ (pow_pos (inv_pos.mpr g.pos) _) (by decide)).1
  exact ((h.X.inv g.pos.ne').pow _).congr (h.page.mono fun e => by rw [e])

end Leaflet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
