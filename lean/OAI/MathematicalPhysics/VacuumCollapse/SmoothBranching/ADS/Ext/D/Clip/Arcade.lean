module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Motion and angular width tests in the low chamber

Local criteria, in the zoom field; part of making the station arguments of
ADS dann and dstations with effective operators. A finite recipe comprises
steps like taking coefficients, moving, multiplying, differentiating.
Criteria on the *geometric inputs to this process* allow us to use them in
rather different arguments (e.g. energy near a junction, testing voltages
at different stations, modulated packets in a fan).

The criteria here:

* `Arcade` for coefficients and motion (the spells behind a
  `D.Track`). Every motion on the test region has a local integral
  representation with widths, either a short chord of tier L (`LGood`)
  or a glider motion (`AGood`).
* `Eye` for optical coefficients. Here we want estimates of width in
  momentum too. In particular the glider cutoff has angular resolution
  requirements depending on depth. We give a probe formulation with the
  option to test near the glider direction with *comoving* angle, rather
  than requiring a very expensive variation fee on every argument.

Throughout:

* `g : Ann K` the stationary glider annulus.
* `s : Slip` the era slip for the incoming chambers (not the startup
  case). In particular the menu in width formulas below is
  `s.oldPage`.
* Observer position in **pocket** coordinates T,Z,x,Y. The argument
  to a track coefficient is a Cartesian point (`g.pocketChart`).
  Momenta are Cartesian too.
* We allow a set of spectator values `B`. On this region our
  criteria will also exhibit exact independence of spectators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc T.Glide Geo.Echo

variable [Request] [Design] [Forecast] [Zoom] (g : Ann K) (s : Slip) {B : Type}

/-! ## Chamber and alcoves -/

/-- Chamber range in depth x: an interval with a little room at both ends. -/
def InRange (x : K) : Prop :=
  ∀ r : ℝ, 0 < r →
    K.real (-0.3 - r) * s.dial.Ldiam ≤ x ∧ x ≤ K.real (2 + r) * s.dial.Ldiam

def Atrium : Set K4 :=
  g.pocketChart '' {q | InRange s (q 2)}

/-- L length price. L depth unit has twice this price. -/
def span : ℝ := s.dialPrices.δ
def pit : ℝ := s.dialPrices.pi

/-- A little width overhead. Also our width cost for T,Z. -/
def ζ : ℝ := s.x / (s.oldPage.v 244.35 : ℝ)
def ζL : ℝ := s.x / (s.oldPage.v 244.85 : ℝ)
def ζA : ℝ := s.x / (s.oldPage.v 244.68 : ℝ)

open Classical in
/-- Depth price with lip floor on the size. -/
def X (x : K) : ℝ :=
  if h : ∃ p, ExactPrice p (max |x| s.dial.a) then h.choose else 0

/-- Widths in pocket coordinates at a short-chord pose. -/
def short (x y : K) : Stool :=
  ⟨x, y, ζ s, 2 * span s + ζ s, span s + ζ s⟩

/-- Width with depth-dependent radial cost. -/
def deep (x y : K) : Stool :=
  ⟨x, y, ζ s, X s x + ζ s, span s + ζ s⟩

open Classical in
/-- Testing widths. On the angular aperture the cheaper widths
suffice (glider moves must miss it). -/
def alcove (x y : K) : Stool :=
  { short s x y with
    r := (if s.dial.Ap g 500 y then 2 * span s else X s x) + ζ s }

/-- Arcs in the postulated booths for spacetime coefficients. -/
structure Post (u : K → K4) : Prop where
  obs : Arc u
  pose : ∃ x y, InRange s x ∧ Set.MapsTo u delta (alcove g s x y).rows
  ht : ∀ i ∈ delta, High (ζ s) (u i - u 0)

/-! ## Optical widths -/

open scoped Matrix

/-- Optical probe: position in pocket coordinates, momentum
in Cartesian coordinates; test about depth x. Sets position widths
and some minimal momentum variation fee. An additional condition
`AGap` will address the sharper glider angular issues. -/
structure Ray (x : K) (e : ℝ) (u p : K → K4) : Prop where
  obs : Arc u
  mom : Arc p
  depth : InRange s x
  ht : ∀ t ∈ delta, High (4 * pit s) (u t - u 0)
  hx : ∀ t ∈ delta, High (X s x + ζ s) (u t 2 - x)
  hy : ∀ t ∈ delta, High (span s + ζ s) (u t 3 - u 0 3)
  pe : ∀ t ∈ delta, ExactPrice e (p t)
  hp : ∀ t ∈ delta, High (e + 4 * pit s) (p t - p 0)

def kc (u : K4) : K4 :=
  difZ g.chart (g.pocket u) (g.vel (g.pocket u))

def defect (u p : K4) : K :=
  p ⬝ᵥ ((g.gCart (g.pocketChart u))⁻¹ *ᵥ p)

/-- Glider band allowance at depth x. -/
def band (x : K) : ℝ :=
  2 * X s x + 6.1 * s.dialPrices.Δ

/-- The additional glider condition.

* Slow variation in *all* arguments (any direction, even off the cone).
* Or approximately null, and controlling the glider gap: either it's
  always tiny, or larger and of constant price. -/
def AGap (x : K) (e : ℝ) (u p : K → K4) : Prop :=
  (∀ t ∈ delta, High (4 * X s x) (u t - u 0) ∧ High (e + 4 * X s x) (p t - p 0)) ∨
  ((∀ t ∈ delta, Price (2 * e + band s x) (defect g (u t) (p t))) ∧
    ((∀ t ∈ delta, Price (e + band s x) (p t ⬝ᵥ kc g (u t))) ∨
      ∃ r < e + band s x, ∀ t ∈ delta, ExactPrice r (p t ⬝ᵥ kc g (u t))))

/-- Angular coefficient width criterion. -/
structure Eye (back : Set (B → OH)) : Prop where
  arc {f x e u p} : f ∈ back → Ray s x e u p → AGap g s x e u p →
    ∀ a : K → B, Arc (fun t => f (a t) (g.pocketChart (u t), p t))
  still {f x p} : f ∈ back → x ∈ Atrium g s → p ≠ 0 →
    ∀ a b, f a (x, p) = f b (x, p)

/-! ## Motion criteria -/

def legL (obs child : K4) : Prop :=
  InRange s (child 2) ∧ (child 2 ≤ 2e-7 * s.dial.Ldiam → obs 2 ≤ child 2)

def legA (obs child : K4) : Prop :=
  ¬s.dial.Ap g 500 (obs 3) ∧ ¬s.dial.Ap g 500 (child 3) ∧
    (¬s.dial.Ap g 240 (obs 3) → ¬s.dial.Ap g 240 (child 3))

/-- Endpoint criterion for a glider motion of Y-gap h. -/
def CheckA (a : K4) (h : K) (b : K4) : Prop :=
  let q := g.pocket a
  let p := q 2
  |h| ≤ 20 * g.a ∧
    g.pocket b = g.gauss p (g.ungauss p q + (h / g.a) • g.drift p)

/-- Velocity criterion for short motions. -/
def CheckL (g : Ann K) (s : Slip) (a v : K4) : Prop :=
  v 3 = 1 ∧ v 0 ∈ Set.Icc 0.9 1.1 ∧
  (g.gPocket a *ᵥ v) 1 = 0 ∧ v ⬝ᵥ (g.gPocket a *ᵥ v) = 0 ∧
  Price (span s) (v 2)

def LGood (E : Move B) : Prop :=
  ∃ H, span s ≤ H ∧ ∀ x y, InRange s x →
    Short g.pocketChart (short s x y) (ζL s) H (span s) s.dial.Ldiam
      (legL s) (CheckL g s) E

def AGood (E : Move B) : Prop :=
  ∃ H, ∀ x y, InRange s x →
    Long g.pocketChart (alcove g s x y) (ζA s) H (legA g s) (CheckA g) E

/-- Additional support clause: if supported in the chamber, the output
can't leak out of it either. -/
def Shutter (E : Move B) : Prop :=
  ∀ b f, Lifts f → Function.support f ⊆ Atrium g s →
    Function.support (E b f) ⊆ Atrium g s

structure Arcade (active : Bool) (air : Track B) : Prop where
  cue {f} : f ∈ air.cue → ∀ x y, InRange s x →
    ClearTone g.pocketChart (alcove g s x y) f
  shutter {E} : E ∈ air.move → Shutter g s E
  move {E} : E ∈ air.move → LGood g s E ∨ (active ∧ AGood g s E)

/-! ## Elementary depth API -/

section
variable (x : K) {y : K} {p : ℝ}

private theorem a_pos : 0 < s.dial.a := mon_pos _

theorem exact_X : ExactPrice (X s x) (max |x| s.dial.a) := by
  have h := exists_exact ((a_pos s).trans_le (le_max_right |x| _)).ne'
  rw [X, dite_eq_left h]
  exact h.choose_spec

theorem price_X : Price (X s x) x :=
  (exact_X s x).price.of_abs_le ((le_max_left ..).trans (le_abs_self _))

/-- Depth price is the price of x clipped from above at the lip price. -/
theorem le_X_iff : p ≤ X s x ↔ Price p x ∧ p ≤ s.dialPrices.a := by
  have he : ExactPrice s.dialPrices.a s.dial.a := .mon _
  constructor
  · intro h
    exact ⟨(price_X s x).mono h, he.price_iff.mp <|
      ((exact_X s x).price.mono h).of_le (a_pos s).le (le_max_right ..)⟩
  rintro ⟨hx, ha⟩
  apply (exact_X s x).price_iff.mp
  rcases max_choice |x| s.dial.a with h|h <;> rw [h]
  · exact hx.abs
  · exact he.price.mono ha

theorem X_le : X s x ≤ s.dialPrices.a :=
  ((le_X_iff s x).mp le_rfl).2

theorem X_eq (h : ExactPrice p x) :
    X s x = min p s.dialPrices.a :=
  le_antisymm
    (le_min (h.price_iff.mp (price_X s x)) (X_le s x))
    ((le_X_iff s x).mpr ⟨h.price.mono (min_le_left ..), min_le_right ..⟩)

theorem X_lip (h : Price s.dialPrices.a x) : X s x = s.dialPrices.a :=
  le_antisymm (X_le s x) ((le_X_iff s x).mpr ⟨h, le_rfl⟩)

theorem X_congr (h : High (X s x) (y - x)) : X s y = X s x := by
  have hz : High (X s x) (max |y| s.dial.a - max |x| s.dial.a) :=
    h.of_abs_le ((abs_max_sub_max_le_abs ..).trans (abs_abs_sub_abs_le_abs_sub _ _))
  apply (exact_X s y).uniq
  simpa only [add_sub_cancel] using (exact_X s x).add hz

end

theorem ld_pos : 0 < s.dial.Ldiam :=
  mul_pos (by norm_num) (pow_pos (mon_pos _) _)

theorem ld_price : ExactPrice (2 * span s) s.dial.Ldiam := by
  have h : ExactPrice 0 (1e-14 : K) := by
    rw [show (1e-14 : K) = K.real 1e-14 by
      simpa only [NNRat.cast_ofScientific] using (map_nnratCast K.real 1e-14).symm]
    exact .real (by norm_num)
  have he : ExactPrice (span s) s.dial.δ := .mon _
  simpa using h.mul (he.pow 2)

variable {s} {x y : K}

theorem InRange.price (hx : InRange s x) : Price (2 * span s) x := by
  have h (r : ℝ) : Price (2 * span s) (K.real r * s.dial.Ldiam) := by
    simpa only [zero_add] using (Price.real r).mul (ld_price s).price
  rcases le_total x 0 with ho|ho
  · exact (h _).of_abs_le (by
      rw [abs_of_nonpos ho]
      exact (neg_le_neg (hx 1 one_pos).1).trans (neg_le_abs _))
  · exact (h _).of_le ho (hx 1 one_pos).2

theorem InRange.perturb (hx : InRange s x) (h : High (2 * span s) (y - x)) :
    InRange s y := by
  intro r hr
  let c := r / 2
  have hc : 0 < c := half_pos hr
  have hc' : 0 < K.real c := by simpa only [map_zero] using K.real_strictMono hc
  have he : ExactPrice (2 * span s) (K.real c * s.dial.Ldiam) := by
    simpa only [zero_add] using (ExactPrice.real hc.ne').mul (ld_price s)
  have hb := h.abs_lt he.low
  rw [abs_of_pos (mul_pos hc' (ld_pos s)), abs_lt] at hb
  obtain ⟨hl, hu⟩ := hx _ hc
  rw [show r = c + c from (add_halves _).symm, ← sub_sub, ← add_assoc,
    map_sub, sub_mul, map_add, add_mul]
  constructor
  · exact sub_le_iff_le_add.mpr <| hl.trans <| neg_le_sub_iff_le_add.mp hb.1.le
  · exact (sub_le_iff_le_add'.mp hb.2.le).trans (add_le_add_left hu _)

theorem inRange_zero (s : Slip) : InRange s 0 := by
  intro r hr
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (by
      rw [← map_zero K.real]
      apply K.real_strictMono.monotone
      linarith) (ld_pos s).le
  · exact mul_nonneg (by
      rw [← map_zero K.real]
      apply K.real_strictMono.monotone
      linarith) (ld_pos s).le

/-! ## Fee ordering -/

variable (s)

theorem ζL_lt_span : ζL s < span s := by
  simp only [span, ζL, Slip.dialPrices, Dial.fees, Dial.startupWidth, db, dgamma]
  split <;> eprice [s.pos]

theorem two_span_lt_a : 2 * span s < s.dialPrices.a := by
  simp only [span, Slip.dialPrices, Dial.fees, Dial.startupWidth, db, dgamma, Depth.lip]
  split <;> eprice [s.pos]

theorem ζL_pos : 0 < ζL s :=
  div_pos s.pos (Nat.cast_pos.mpr (s.oldPage.pos (by decide +kernel)))

theorem ζL_lt_ζA : ζL s < ζA s := by
  unfold ζL ζA
  eprice [s.pos]

theorem ζA_lt_ζ : ζA s < ζ s := by
  unfold ζA ζ
  eprice [s.pos]

theorem ζA_pos : 0 < ζA s := (ζL_pos s).trans (ζL_lt_ζA s)
theorem ζ_pos : 0 < ζ s := (ζA_pos s).trans (ζA_lt_ζ s)
theorem span_pos : 0 < span s := (ζL_pos s).trans (ζL_lt_span s)

variable {s}
theorem InRange.le_X (hx : InRange s x) : 2 * span s ≤ X s x :=
  (le_X_iff s x).mpr ⟨hx.price, (two_span_lt_a s).le⟩

/-! ## Width helpers -/

variable {g} {a : K4}

theorem ζL_lt_ζ (s : Slip) : ζL s < ζ s :=
  (ζL_lt_ζA s).trans (ζA_lt_ζ s)

theorem alcove_eq_short (h : s.dial.Ap g 500 y) :
    alcove g s x y = short s x y := by
  rw [alcove, ite_eq_left h]
  rfl

theorem alcove_eq_deep (h : ¬s.dial.Ap g 500 y) :
    alcove g s x y = deep s x y := by
  rw [alcove, ite_eq_right h]
  rfl

theorem short_le_alcove (hx : InRange s x) :
    2 * span s + ζ s ≤ (alcove g s x y).r := by
  simp only [alcove]
  apply add_le_add_left
  split
  · exact le_rfl
  · exact hx.le_X

theorem alcove_le_deep (hx : InRange s x) :
    (alcove g s x y).r ≤ X s x + ζ s := by
  simp only [alcove]
  apply add_le_add_left
  split
  · exact hx.le_X
  · exact le_rfl

theorem alcove_rows_subset (hx : InRange s x) :
    (alcove g s x y).rows ⊆ (short s x y).rows :=
  Stool.rows_subset Stool.center_mem (short_le_alcove hx) le_rfl

theorem deep_rows_subset (hx : InRange s x) :
    (deep s x y).rows ⊆ (alcove g s x y).rows :=
  Stool.rows_subset Stool.center_mem (alcove_le_deep hx) le_rfl

theorem alcove_fee (hx : InRange s x) (i) :
    ζ s ≤ (alcove g s x y).fee i := by
  have hy : ζ s ≤ span s + ζ s := le_add_of_nonneg_left (span_pos s).le
  have hr : ζ s ≤ 2 * span s + ζ s :=
    le_add_of_nonneg_left (mul_nonneg (by norm_num) (span_pos s).le)
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · exact hr.trans (short_le_alcove (g := g) (y := y) hx)
  · exact hy

theorem short_center (s : Slip) (a : K4) :
    a ∈ (short s (a 2) (a 3)).rows :=
  ⟨mem_disc_self, mem_disc_self⟩

theorem alcove_center (g : Ann K) (s : Slip) (a : K4) :
    a ∈ (alcove g s (a 2) (a 3)).rows :=
  ⟨mem_disc_self, mem_disc_self⟩

theorem short_range (hx : InRange s x) (ha : a ∈ (short s x y).rows) :
    InRange s (a 2) :=
  hx.perturb ((Stool.mem_rows.mp ha).1.mono (le_add_of_nonneg_right (ζ_pos s).le))

theorem alcove_range (hx : InRange s x) (ha : a ∈ (alcove g s x y).rows) :
    InRange s (a 2) :=
  short_range hx (alcove_rows_subset hx ha)

theorem rates_short (s : Slip) (x y : K) :
    Rates (short s x y) (ζL s) (span s) :=
  ⟨(ζL_pos s).le, ζL_lt_span s,
    add_le_add_right (ζL_lt_ζ s).le _, add_le_add_right (ζL_lt_ζ s).le _⟩

theorem rates_alcove (hx : InRange s x) :
    Rates (alcove g s x y) (ζL s) (span s) :=
  { (rates_short s x y) with
    r := (rates_short s x y).r.trans (short_le_alcove hx) }

theorem Post.of_box {u : K → K4} (hx : InRange s x) (ha : a ∈ (alcove g s x y).rows)
    (hu : Arc u) (hd : Set.MapsTo u delta (box (alcove g s x y).fee a)) :
    Post g s u where
  obs := hu
  pose := ⟨x, y, hx, fun _ hi => Stool.box_subset ha (hd hi)⟩
  ht _ hi := high_pi_iff.mpr fun j =>
    ((hd hi j).sub_trans (hd zero_mem_delta j).sub_symm).mono (alcove_fee hx j)

theorem Post.range {u : K → K4} (h : Post g s u) {t : K} (ht : t ∈ delta) :
    InRange s (u t 2) := by
  obtain ⟨_, _, hx, hu⟩ := h.pose
  exact alcove_range hx (hu ht)

theorem Ray.post {e : ℝ} {u p : K → K4}
    (h : Ray s x e u p) (hz : ζ s ≤ 4 * pit s) : Post g s u where
  obs := h.obs
  pose := ⟨x, u 0 3, h.depth, fun _ hi =>
    deep_rows_subset h.depth ⟨h.hx _ hi, h.hy _ hi⟩⟩
  ht i hi := (h.ht i hi).mono hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip
