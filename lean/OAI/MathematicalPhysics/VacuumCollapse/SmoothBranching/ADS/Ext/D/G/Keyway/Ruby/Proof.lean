module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Knot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Lustre

/-!
# Optical dictionary, gliding regime

Proof of `Theory`. Two parts:

## Shape and interpolation

Cf. ADS bchirp (Optical dictionary; especially “Interpolation and
size”), F.C12 on the common frame. Proof of `Ruby.Theory`,
assuming estimates for one stencil row at a time (`Ticketed`).

* `Stencil.exists_stencil` and `works_of_award`: scaled inclination
  in the model column is a simple nonlinear recharting. Place moments
  to synthesize individual jet monomials.
* `Fore.spot`: String probe in boosted coordinates; accurate comparison
  to model.
* `Fore.award`: polarization calibration and freezing *after* stencil
  elimination and billing.

This keeps rank and interpolation elementary without losing the
gliding-scale angular accuracy. The slit angle in each denominator
is calculated using the *actual* metric. Also the pole estimate
works before undoing yaw (rotation/opening of velocity plot):
we froze neither angle nor direction at expensive scales. But we can
afford to freeze both in the final rank calculation.

## Microscope

Cf. ADS bchirp (“Angular control by complementary groups”), F.C12
on incidence and the small pole displacement. Application of
`Pole.Theory` to the actual pitches. Verifies:

* **affine incidence**. Through the slit room, the exceptional phase
  gradients use the detuned weights; their longitudinal approximation
  is especially accurate. The repairs did not touch the prescribed
  half sum. For the other proper subsets we have longitudinal separation.
* **regularity in stencil node** (`Solo.Inked`). Even some terms that
  are expensive as absolute errors are regular in this sense. Mask
  payment has no node dependence at all. Weight perturbations and
  slope corrections are actually affine.

Then do playback (actual mask recipes), averaging the payments,
and assemble the result `Theory`. See `Take.Valid.staged`,
`role_error` (uses pole expansion), `ticketed` (clearing one
stripe/polarization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-! # Shape -/

section

open ZoomCalc Head E.Ark
open scoped Matrix

open Cameo hiding Screen

variable [Zoom]

abbrev Pair := Fin 2 → K

/-- Quadratic. -/
def sq (z : Pair) := (z 0 ^ 2 + z 1 ^ 2) / 2

/-- Model depth. -/
def longitudinal (t : K) (z : Pair) := 1 + (t ^ 2 / 2 * sq z - t * z 0)

/-- Model inclination. -/
def slant (t : K) (z : Pair) :=
  (longitudinal t z)⁻¹ • (sq z • ![t, 0] - z)

namespace Chart

variable {z : Pair} {t : K}

theorem longitudinal_zero (t : K) : longitudinal t 0 = 1 := by
  simp [longitudinal, sq]

theorem slant_zero (t : K) : slant t 0 = 0 := by
  simp [slant, sq]

theorem sq_high (hz : z ∈ disc 0 0) : High 0 (sq z) := by
  unfold sq
  rw [mem_disc, sub_zero] at hz
  zprice [hz]

theorem exact (ht : Price 0 t) (hz : z ∈ disc 0 0) :
    ExactPrice 0 (longitudinal t z) := by
  unfold longitudinal
  have high := sq_high hz
  rw [mem_disc, sub_zero] at hz
  zprice [ht, high, hz]

theorem mem (ht : Price 0 t) (hz : z ∈ disc 0 0) :
    slant t z ∈ disc 0 0 := by
  have hi := exact ht hz
  have hs := sq_high hz
  rw [mem_disc, sub_zero] at hz ⊢
  unfold slant
  zprice [hi, hs, hz, ht]

theorem holSq : Hol sq (disc 0 0) := by
  unfold sq
  simp only [div_eq_mul_inv]
  exact .mul (.add (.pow (Hol.id.apply _) _) (.pow (Hol.id.apply _) _)) (.const _)

theorem holLongitudinal (t : K) : Hol (longitudinal t) (disc 0 0) :=
  .add (.const _) (.sub (.mul (.const _) holSq) (.mul (.const _) (Hol.id.apply _)))

theorem holSlant [ArcTheory] (ht : Price 0 t) : Hol (slant t) (disc 0 0) :=
  .smul ((holLongitudinal _).inv (fun _ => exact ht)) (.sub (holSq.smul (.const _)) .id)

theorem difSq (v : Pair) : HasDifZ sq 0 v 0 := by
  have h := HasDifZ.id (x := 0) (v := v)
  unfold sq
  simpa [pow_two, div_eq_mul_inv] using
    (((h.apply 0).mul (h.apply 0)).add ((h.apply 1).mul (h.apply 1))).mul
      (.const (2 : K)⁻¹)

theorem dif [ArcTheory] (ht : Price 0 t) (v : Pair) :
    difZ (slant t) 0 v = (-1 : K) • v := by
  have h := (holLongitudinal t).inv (fun _ => exact ht)
  unfold slant
  simpa only [longitudinal_zero, inv_one, zero_smul, sub_zero, smul_zero, zero_add,
    zero_sub, one_smul, neg_smul, show sq 0 = 0 from by simp [sq]] using
    (((h.at_disc mem_disc_self).hasDifZ v).smul
      (((difSq v).smul (.const ![t,0])).sub .id)).difZ

end Chart

/-! ## Interpolation -/

def glyph {n : ℕ} (j : Spot n) (z : Pair) : K :=
  z 0 ^ j.i * z 1 ^ j.j

theorem glyph_price {n} (j : Spot n) {z} (hz : z ∈ disc 0 0) : Price 0 (glyph j z) := by
  rw [mem_disc, sub_zero] at hz
  simpa only [glyph, mul_zero, add_zero] using
    ((hz.price 0).pow j.i).mul ((hz.price 1).pow j.j)

theorem hol_glyph {n} (j : Spot n) : Hol (glyph j) (disc 0 0) :=
  .mul (.pow (Hol.id.apply _) _) (.pow (Hol.id.apply _) _)

variable [Request] [Design] [Forecast] {m : Menu}

def angle (h : Hue m) := K.real (Head.tune h)

theorem price_angle (h : Hue m) : Price 0 (angle h) := .real _

def number (n : Node m) : ℝ := n.val + 1

omit [Zoom] in
theorem number_inj : Function.Injective (number (m := m)) :=
  fun _ _ e => Fin.ext (Nat.cast_injective (add_right_cancel e))

omit [Zoom] in
theorem number_ne (n : Node m) : number n ≠ 0 := by unfold number; positivity

def node (n : Node m) := K.real (number n)

theorem node_eq (n : Node m) : node n = (n.val : K) + 1 := by simp [node, number]

theorem node_exact (n : Node m) : ExactPrice 0 (node n) := .real (number_ne _)

def course (L : Stripe m) : Pair := ![1, L.val]

theorem spans : Spans (course (m := m)) where
  coords := by
    refine ⟨fun _ => 1, fun i => i.val, fun i => by rw [one_mul]; rfl,
      fun _ => .one, fun _ => .natCast _, ?_⟩
    intro i j h
    have e : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (fun g => h (Fin.ext (Nat.cast_injective g)))
    simpa only [map_sub, map_natCast] using ExactPrice.real e

theorem price_course (L : Stripe m) : Price 0 (course L) := spans.price L

/-- Model response after synthesis. -/
def reward (a : Plan m) (h : Hue m) (z : Pair) : K :=
  longitudinal (angle h) z ^ 2 * ∑ L,
    column node (a L) (course L) (slant (angle h) z)

/-- Annihilate the regular parts via node interpolation. -/
structure Clear (a : Node m → K) : Prop where
  price : Price 0 a
  moment (k) : k < Spice.degree m → ∑ n, a n * node n ^ k = 0

structure Stencil (h : Hue m) (j : Spot (Spice.optic m)) (a : Plan m) : Prop where
  clear (L) : Clear (a L)
  rank {r : ℝ} : 0 < r → ∀ {z}, Price r z →
    Price (((Spice.optic m : ℝ) + 1) * r) (reward a h z - glyph j z)

namespace Stencil

abbrev Ch (m : Menu) := Channel (Spice.optic m)

/-- One column (degree and slope). -/
def row (a : Ch m → Node m → K) (h : Hue m) (d : Ch m) (z : Pair) :=
  longitudinal (angle h) z ^ 2 *
    column node (a d) (course d.slope) (slant (angle h) z)

theorem weights [KnotTheory] (d : Ch m) :
    ∃ a : Node m → K, Clear a ∧
      ∀ k ≤ Spice.optic m, moment node a k = if k = d.k then 1 else 0 := by
  obtain ⟨a, -, kill, pole⟩ := KnotTheory.stencil (Spice.optic m) (Spice.degree m)
    (Spice.samples m) d.k number (by unfold Spice.samples; omega) number_inj number_ne
  refine ⟨K.real ∘ a, ⟨fun _ => .real _, ?_⟩, fun k hk => ?_⟩
  · intro k hk
    simpa only [node, Function.comp_apply, map_zero, map_sum, map_mul, map_pow] using
      congrArg K.real (kill k hk)
  · change moment (K.real ∘ number) _ _ = _
    rw [← map_moment, pole k hk, apply_ite K.real, map_one, map_zero]

variable (a : Ch m → Node m → K) (v : Ch m → K) (h : Hue m)

def mix : Plan m :=
  fun L n => ∑ d, (if L = d.slope then v d else 0) * a d n

theorem mix_sum (L : Stripe m) (f : Node m → K) :
    ∑ n, mix a v L n * f n =
      ∑ d, (if L = d.slope then v d else 0) * ∑ n, a d n * f n := by
  simp only [mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mix_clear (ha : ∀ d, Clear (a d)) (hv : Price 0 v) (L) :
    Clear (mix a v L) where
  price n := .sum fun d _ => by
    split
    · exact ((hv d).mul ((ha d).price n)).mono (zero_add _).ge
    · rw [zero_mul]
      exact .zero
  moment k hk := by
    rw [mix_sum a v L (fun n => node n ^ k)]
    exact Finset.sum_eq_zero fun d _ => by rw [(ha d).moment k hk, mul_zero]

theorem reward_mix (z) :
    reward (mix a v) h z = ∑ d, row a h d z * v d := by
  unfold reward column
  simp_rw [mix_sum a v]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (v d), ← mul_assoc]
  rfl

theorem row_price (ha : ∀ d, Clear (a d)) (d) {z} (hz : z ∈ disc 0 0) :
    Price 0 (row a h d z) := by
  have hi := price_column node_exact (ha d).price (price_course d.slope)
    (Chart.mem (price_angle h) hz)
  simpa only [row, mul_zero, add_zero] using
    ((Chart.exact (price_angle h) hz).price.pow 2).mul hi

variable [ArcTheory]

theorem row_hol (d) : Hol (row a h d) (disc 0 0) :=
  .mul ((Chart.holLongitudinal _).pow _)
    ((hol_column node_exact (price_course _)).comp (Chart.holSlant (price_angle h))
      (fun _ => Chart.mem (price_angle h)))

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem ray {n} (c : Channel n) {f : Pair → K} (hf : Hol f (disc 0 0)) :
    Arc (fun t => f (t • c.dir)) := by
  simpa only [zero_add] using hf.line c.price_dir

def coeff : Matrix (Ch m) (Ch m) K := Matrix.of fun c d => jet _ (row a h d) c

theorem jet_error (j : Spot (Spice.optic m)) (c : Ch m) :
    jet _ (fun z => (∑ d, row a h d z * v d) - glyph j z) c =
      (coeff a h *ᵥ v) c - jet _ (glyph j) c := by
  have u d := ray c (row_hol a h d)
  have w : ∀ d ∈ Finset.univ, Arc (fun t => row a h d (t • c.dir) * v d) :=
    fun d _ => (u d).mul (.const _)
  unfold jet
  rw [(Arc.sum w).coeffZ_sub (ray c (hol_glyph j)), coeffZ_sum w]
  refine congrArg (· - _) (Finset.sum_congr rfl fun d _ => ?_)
  exact (u d).coeffZ_smul_const (v d) _

variable [KnotTheory]

theorem of_solved (j : Spot (Spice.optic m))
    (ha : ∀ d, Clear (a d)) (hv : Price 0 v)
    (he : coeff a h *ᵥ v = jet _ (glyph j)) :
    Stencil h j (mix a v) where
  clear := mix_clear a v ha hv
  rank {r} hr {z} hz := by
    rw [reward_mix]
    refine (KnotTheory.recover (n := Spice.optic m) (p := 0) (s := 0)
      (w := ((Spice.optic m : ℝ) + 1) * r)
      (.sub (.sum fun d _ => (row_hol a h d).mul (.const (v d))) (hol_glyph j))
      ?_ ?_ hz hr hr.le).mono (by simp)
    · exact fun _ e => .sub (.sum fun d _ =>
        ((row_price a h ha d e).mul (hv d)).mono (zero_add _).ge) (glyph_price j e)
    · intro c
      rw [jet_error, he, sub_self]
      exact .zero

theorem exists_stencil (j : Spot (Spice.optic m)) :
    ∃ a : Plan m, Stencil h j a := by
  choose a ha hm using weights (m := m)
  have ht := price_angle h
  obtain ⟨J, hJ, e⟩ := KnotTheory.right_inverse (J := coeff a h) (a := a) spans
    (fun _ => node_exact) (fun d => (ha d).price) hm
    ((Chart.holLongitudinal (angle h)).pow 2) (Chart.holSlant ht)
    (fun z hz => by simpa only [mul_zero] using (Chart.exact ht hz).price.pow 2)
    (fun z hz => by
      have u := Chart.mem ht hz
      rw [mem_disc, sub_zero] at u
      exact u.price)
    (by rw [Chart.longitudinal_zero, one_pow]; exact .one)
    (Chart.slant_zero _) (Chart.dif ht) (.neg .one)
    (fun _ _ => rfl)
  have price : Price 0 (jet (Spice.optic m) (glyph j)) := fun c => by
    simpa only [mul_zero, sub_zero] using
      (KnotTheory.taylor c (hol_glyph j) (fun _ => glyph_price j)).1
  exact ⟨_, of_solved a (J *ᵥ jet _ (glyph j)) h j ha
    ((Price.mulVec hJ price).mono (zero_add _).ge)
    (by rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec])⟩

end Stencil

/-! ## From pointwise precision to the string sampler -/

omit [Request] [Design] [Forecast] in
theorem grid_sample {g : Grid} {s} (h : g.Law s) (i : ℕ) {j : ℕ} (hj : j < g.d)
    (r : KC) :
    g.sample (fun x => (x ^ j) • r) i = (if i = j then r else 0) := by
  unfold Grid.sample
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, h.moment i hj]
  split
  · exact one_smul _ _
  · exact zero_smul _ _

omit [Request] [Design] [Forecast] in
theorem grid_glyph {g : Grid} {s} (h : g.Law s) {n} (hn : n < g.d)
    (p : Spot n) (r : KC) :
    g.jet n (fun x y => glyph p ![x, y] • r) = Pi.single p r := by
  funext q
  have h1 : p.i < g.d := lt_of_lt_of_le p.val.1.isLt hn
  have h2 : p.j < g.d := lt_of_lt_of_le p.val.2.isLt hn
  have inner (x) : g.sample (fun y => glyph p ![x, y] • r) q.j =
      (x ^ p.i) • if q.j = p.j then r else 0 := by
    simp only [glyph, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [mul_comm (x ^ p.i), mul_smul]
    rw [grid_sample h q.j h2]
    split
    · rfl
    · rw [smul_zero]
  simp only [Grid.jet, Grid.double, inner]
  have e : q = p ↔ q.i = p.i ∧ q.j = p.j :=
    ⟨fun a => a ▸ ⟨rfl, rfl⟩, fun ⟨a, b⟩ => Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b))⟩
  rw [grid_sample h q.i h1, Pi.single_apply]
  simp only [e, ite_and]

def probe (i : Issue) (u : K4) (z : Pair) :=
  (string i.y i.ann u).draw (z 0) (z 1) 0

def fee (i : Issue) := i.y.nextDial.pi ^ 2 / 2

variable [Head.Flute] {i : Issue}

/-- Estimates now sufficient at each pose and position. -/
structure Award (i : Issue) (h : Hue i.menu) (u : K4) (r : KC)
    (R : Batch i.menu) (a : Plan i.menu) : Prop where
  energy : Price (200 * pay i.y) (effect a R)
  optic {z : Pair} : Price (step i.y) z →
    Price (cut i.y) (fee i • factor i.roll • tilt a R (probe i u z) - reward a h z • r)

theorem Stencil.win [RootTheorem] {h : Hue i.menu} {j : Spot (length i.y)} {a}
    (s : Stencil h j a) {r} (pr : Price 0 r) {u R} (w : Award i h u r R a) :
    Win i u j r R a where
  energy := w.energy
  memo := by
    have num : length i.y < (grid i.y).d := by
      change _ < i.y.page.v 241.01
      eprice []
    have g := (grid_valid i.y).law
    unfold straight
    rw [← grid_glyph g num, ← Grid.jet_sub]
    refine (g.price_jet (a := ((length i.y : ℝ) + 1) * step i.y) ?_ _).mono (by
      rw [add_mul, one_mul, add_sub_cancel_left])
    intro x y
    have p : Price (step i.y) (![(grid i.y).node x, (grid i.y).node y] : Pair) := by
      intro k
      fin_cases k <;> exact g.price_node _
    have p₂ := (s.rank (step_pos i.y) p).smul pr
    rw [sub_smul, add_zero] at p₂
    have p₁ := ((w.optic p).mono (weights_lt_cut i.y).le).add p₂
    rw [sub_add_sub_cancel] at p₁
    exact p₁

variable [Pen.Press]

theorem works_of_award [KnotTheory] [ArcTheory] [RootTheorem] (i : Issue)
    (award : ∀ {x : Screen i} {z u r R J}, Show x z u r R J →
      ∀ {a}, (∀ L, Clear (a L)) → Award i x.h u r R a) (h j) :
    ∃ a, Works i h j a := by
  obtain ⟨a, s⟩ := Stencil.exists_stencil h j
  refine ⟨a, fun L => (s.clear L).price, ?_⟩
  rintro x z u r R J rfl b
  exact s.win b.datum (award b s.clear)

end

/-! ## Geometry of the gliding slit -/

section

open ZoomCalc Head E.Ark
open scoped Matrix

open Lyre

variable [Request] [Design] [Forecast] [Zoom] {i : Issue}

section
variable (x : Screen i) (z : K4)

def J := x.y.b.jac x.h (x.p.a z)

def pol := (x.y.b.wing x.h).pol 0 (x.p.a z)

def gram := x.y.b.gInv x.h (x.p.a z)

def gamma := x.perch.lower (x.p.a z)

def mapC {l m : Type} (Y : Matrix l m K) :=
  Y.map (algebraMap K KC)

def metric :=
  ((x.y.b.alpha * i.ann.pocketUnit) ^ 2)⁻¹ •
    ((x.p.jac z)ᵀ * i.ann.gCart (x.p.hit z) * x.p.jac z)

def depth := x.A

def tip (i : Issue) := pitchCost i.y

def yaw (i : Issue) := i.y.f * (db i.menu * Design.c 7)

/-- Our slit, on the screen. -/
def slit : Pole.Slit where
  inv a := (x.p.s.bg a)⁻¹
  w := x.p.s.w
  h := x.p.s.h
  N := x.p.s.N
  Q := depth x - tip i
  A := depth x
  z := z
  q := x.y.b.q
  r := (valZ i.ann.pocketUnit).toReal

def clarity (i : Issue) := Roll.clarity i.menu i.y.f

end

variable [Pen.Press] [Flute]

omit [Pen.Press] [Flute] in
theorem depth_eq (x : Screen i) : depth x = i.y.f * Spice.dilation i.menu := rfl

/-- Gather the screen facts for calibration. -/
structure Fore (x : Screen i) : Prop where
  bright : x.Bright
  pitch_eq : x.y.b.pitch = i.y.nextDial.pi
  well : x.y.b.Well i.y.f i.ann
  lustre {z} : z ∈ x.p.s.D → Lustre (gamma x z) (gram x z) (pol x z)

namespace Fore

variable {x : Screen i} (c : Fore x)

theorem of_bright [Geo.Camera] [Heads] (h : x.Bright) : Fore x where
  bright := h
  pitch_eq := h.pitch
  well := h.well
  lustre := h.lustre

include c

theorem scene : x.p.s.Good := c.bright.good

theorem tariff : x.p.s.toTariff = Lyre.tariff i.menu i.y.f := c.bright.tariff

theorem cost : x.p.r.cost = bands (depth x) x.p.s.w := by
  rw [c.bright.cost, c.tariff]; rfl

theorem b : x.y.b = i.roll := c.bright.roll

theorem U_price : Price (-x.p.s.g) i.ann.pocketUnit := c.bright.unit_price

theorem U_low : Low x.p.s.g i.ann.pocketUnit := c.bright.unit_low

theorem J_price {z} (h : z ∈ x.p.s.D) : Price (-x.p.s.g) (J x z) := c.bright.J_price h

theorem reel : x.p.reel.Good i.y.f x.p.s := by
  rw [← c.bright.fee]
  exact c.bright.room.setup.reel

theorem scene_eq : x.p.s = focus x.full x.width := c.bright.scene

theorem bg (z) : x.p.s.bg z = mapC (metric x z) := by
  rw [c.scene_eq, metric, c.bright.hit, c.bright.jac, ← c.bright.kit_unit]
  rfl

theorem pol_eq (z) : x.p.s.pol z = mapC (pol x z) := c.bright.pass.pol z

section

variable {z} (hz : z ∈ x.p.s.D)
include hz

theorem jac : Low (4 * depth x + x.p.s.g) (x.p.jac z).det := by
  rw [c.bright.jac, c.scene_eq]
  exact c.bright.gallery.jac_det z (c.bright.sub hz)

theorem inv : Hol (fun z => (x.p.s.bg z)⁻¹) (box (bands (depth x) x.p.s.w) z) := by
  have anti (A g w : ℝ) (h : g ≤ w) : bands A g ≤ bands A w := by
    intro j
    fin_cases j <;> simp [bands, h]
  rw [c.scene_eq]
  exact (c.bright.gallery.bg_inv z (c.bright.sub hz)).mono
    (box_anti (anti _ _ _ c.bright.gallery.good.tariff.g_lt_w.le))

theorem row : ∀ j, (x.p.s.bg z)⁻¹ 0 j = if j = 3 then -1 else 0 := by
  rw [c.scene_eq]
  exact c.bright.gallery.inv_row z (c.bright.sub hz)

theorem cross : ∀ j, j ≠ 0 → Price (depth x - x.p.s.w) ((x.p.s.bg z)⁻¹ j 3) := by
  rw [c.scene_eq]
  exact c.bright.gallery.inv_cross z (c.bright.sub hz)

theorem last : Price (2 * depth x - x.p.s.w) ((x.p.s.bg z)⁻¹ 3 3) := by
  rw [c.scene_eq]
  exact c.bright.gallery.inv_last z (c.bright.sub hz)

end

theorem register : x.y.b.Register i.y.f := c.well.register

theorem alpha : ExactPrice (depth x) x.y.b.alpha := by
  rw [c.register.alpha, depth_eq]
  exact .mon _

theorem pitch : ExactPrice (tip i) x.y.b.pitch :=
  c.pitch_eq.symm ▸ pitch_price i.y

theorem q : ExactPrice (depth x - tip i) x.y.b.q := c.alpha.div c.pitch

theorem tau : ExactPrice 0 x.y.b.tau := c.register.tau

theorem U_ne : i.ann.pocketUnit ≠ 0 := c.U_low.ne_zero

theorem radial (z) : ExactPrice (slit x z).r i.ann.pocketUnit :=
  exactPrice_iff_valZ.mpr (EReal.coe_toReal
    ((low_iff_valZ.mp c.U_low).trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le (price_iff_valZ.mp c.U_price)).ne').symm

/-- Rate ladder used for elementary arithmetic. -/
theorem chain :
    0 < tip i ∧
    tip i ≤ yaw i ∧
    yaw i ≤ x.p.s.g ∧
    10 ^ 100 * x.p.s.g ≤ x.p.s.p ∧
    10 ^ 100 * x.p.s.p ≤ x.p.s.w ∧
    10 ^ 100 * x.p.s.w ≤ x.p.s.h ∧
    10 ^ 100 * x.p.s.h ≤ x.p.s.N ∧
    10 ^ 100 * x.p.s.N ≤ depth x := by
  have p := c.scene.tariff
  refine ⟨pitch_pos _, ?_, ?_, p.gp, p.pw, p.wh, p.hN, ?_⟩
  · unfold tip yaw
    eprice [i.y.pos]
  · rw [c.tariff]
    unfold yaw
    simp only [Lyre.tariff]
    eprice [i.y.pos]
  · rw [depth_eq, c.tariff]
    simp only [Lyre.tariff]
    eprice [i.y.pos]

variable {z : K4}

theorem parent : (slit x z).parent ⊆ box (bands (depth x) x.p.s.w) z := by
  intro y hy j
  refine (hy j).mono ?_
  fin_cases j <;>
    simp [bands, slit, Pole.Slit.xFee] <;>
    price [c.chain]

theorem sub : (slit x z).room ⊆ (slit x z).parent := by
  intro y hy j
  refine (hy j).mono ?_
  simp only [Pole.Slit.xFee, slit]
  split <;> price [c.chain]

theorem box : (slit x z).room ⊆ box x.p.r.cost z :=
  c.sub.trans (c.parent.trans (box_anti c.cost.le))

theorem stays (hz : z ∈ x.p.s.D) : (slit x z).parent ⊆ x.p.s.D :=
  c.parent.trans ((box_anti c.cost.le).trans (x.p.r.stable hz))

theorem contains (hz : z ∈ x.p.s.D) : (slit x z).room ⊆ x.p.s.D :=
  c.sub.trans (c.stays hz)

theorem good (hz : z ∈ x.p.s.D) : (slit x z).Good where
  positive := c.scene.tariff.w_pos
  fee := by simp only [slit]; price [c.chain]
  freq := by simp only [slit]; price [c.chain]
  scale := by simp only [slit]; price [c.chain]
  boost := sub_le_self _ c.chain.1.le
  lower := by
    change -x.p.s.w ≤ _
    zprice [c.U_price, c.radial z, c.scene.tariff.g_lt_w]
  upper := by
    change _ ≤ x.p.s.w
    zprice [c.U_low, c.radial z, c.scene.tariff.g_lt_w]
  displacement := c.q.ofK
  hol := (c.inv hz).mono c.parent
  symm hy := (c.scene.ready (c.stays hz hy)).bg_symm.inv
  price hy := (c.scene.bg_inv.price (c.stays hz hy)).mono (neg_le_neg c.scene.tariff.g_lt_w.le)
  row hy := c.row (c.stays hz hy)
  cross hy k := c.cross (c.stays hz hy) _ (by fin_cases k <;> decide)
  last hy := c.last (c.stays hz hy)

end Fore

section
omit [Pen.Press] [Flute]

/-! ## Pocket to Cart -/

omit [Request] [Design] [Forecast] in
theorem mat_smul_inv {l : Type} [Fintype l] [DecidableEq l] (A : Matrix l l K)
    {r : K} (hr : r ≠ 0) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  have g : (r • (1 : Matrix l l K))⁻¹ = r⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by
      rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hr, one_smul])
  conv_lhs => rw [← one_mul A, ← smul_mul_assoc]
  rw [Matrix.mul_inv_rev, g, Matrix.mul_smul, mul_one]

def mer (i : Issue) (u : K4) := Geo.mer i.ann u false

def pole (i : Issue) (X : Pair) : K4 :=
  let p := i.y.nextDial.pi
  ![1, sq X / p ^ 2, X 0 / p, X 1 / p]

theorem probe_eq (i : Issue) (u X) :
    probe i u X = -(mer i u)ᵀ⁻¹ *ᵥ pole i X := by
  unfold probe Bow.draw string
  rw [add_zero]
  change (-mer i u)ᵀ⁻¹ *ᵥ pole i X = _
  rw [Matrix.transpose_neg, ← neg_one_smul K, mat_smul_inv _ (neg_ne_zero.mpr one_ne_zero),
    inv_neg, inv_one, neg_one_smul]

theorem to_mer {u} (h : Setting i.ann u) (X) :
    (mer i u)ᵀ *ᵥ probe i u X = -pole i X := by
  have g : IsUnit (mer i u)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr h.staff.det
  rw [probe_eq, Matrix.mulVec_mulVec, mul_neg, Matrix.mul_nonsing_inv _ g,
    Matrix.neg_mulVec, Matrix.one_mulVec]

theorem pitch (i : Issue) : ExactPrice (tip i) i.y.nextDial.pi := pitch_price _

theorem tip_pos (i : Issue) : 0 < tip i := pitch_pos _

theorem frame_price {X} (hx : X ∈ disc 0 0) :
    Price (-3 * tip i) (pole i X) := by
  unfold pole
  have hs := Chart.sq_high hx
  rw [mem_disc, sub_zero] at hx
  dsimp only
  zprice [hs, hx, pitch i, tip_pos i]

theorem plain {u} (h : Setting i.ann u) {X} (hx : X ∈ disc 0 0) :
    Plain i.y (probe i u X) := by
  constructor
  · rw [probe_eq, ← Matrix.transpose_nonsing_inv]
    have e : Price 0 (mer i u)⁻¹ := h.staff.price_inv h.price
    have g : Price 0 (mer i u)⁻¹ᵀ := fun k j => e j k
    exact (g.neg.mulVec (frame_price hx)).mono (zero_add _).ge
  · change Low (3 * tip i) _
    have e : Price 0 (mer i u) := h.staff.price
    have v : ((mer i u)ᵀ *ᵥ probe i u X) 0 = -1 := by rw [to_mer h]; rfl
    zprice [v, e, tip_pos i]

theorem admitted {u} (h : Setting i.ann u) {X} (hx : Price (step i.y) X) :
    Slant i.y i.ann u (probe i u X) := by
  unfold Slant
  rw [← mer, to_mer h]
  have g := hx.high (stop_lt_step i.y)
  have e : High (stop i.y) (sq X) := by
    unfold sq
    zprice [g, stop_pos i.y]
  exact ⟨rfl, (e.div (by simpa only [Nat.cast_ofNat] using
    ((pitch_price i.y).pow 2).low)).neg,
    ((g.apply 0).div (pitch_price i.y).low).neg, ((g.apply 1).div (pitch_price i.y).low).neg⟩

/-- The string direction, as a meridian-frame velocity at pitch. -/
def ray (X : Pair) : K4 := ![sq X, 1, -X 0, -X 1]

omit [Request] [Design] [Forecast] in
theorem price_ray {X} (hx : X ∈ disc 0 0) : Price 0 (ray X) := by
  have hs := Chart.sq_high hx
  rw [mem_disc, sub_zero] at hx
  unfold ray
  zprice [hx, hs]

def pitchMat (p : K) := Matrix.diagonal ![1, p ^ 2, p, p]

theorem null_ray (i : Issue) (X) :
    Geo.Meridian.nullGram *ᵥ (-pole i X) =
      (i.y.nextDial.pi ^ 2)⁻¹ • (pitchMat i.y.nextDial.pi *ᵥ ray X) := by
  have hp := (pitch i).ne_zero
  funext j
  fin_cases j <;>
    simp [Geo.Meridian.nullGram, pole, pitchMat, ray, Matrix.mulVec_diagonal] <;>
    field_simp

end

namespace Fore

variable {x : Screen i} (c : Fore x)
include c

omit [Pen.Press] [Flute] c in
theorem mer_eq (x : Screen i) (u) :
    mer i u * pitchMat x.y.b.pitch =
      i.ann.pocketUnit⁻¹ • x.y.b.meridian i.ann u := by
  unfold mer Geo.mer
  rw [smul_mul_assoc, smul_mul_assoc]
  rfl

theorem cart {z u} (h : Focus x z u) (X) :
    (i.ann.gCart (x.p.hit z))⁻¹ *ᵥ probe i u X =
      ((x.y.b.pitch ^ 2)⁻¹ * i.ann.pocketUnit⁻¹) •
      (x.y.b.meridian i.ann u *ᵥ ray X) := by
  rw [h.hit, h.setting.staff.g_inv, ← mer]
  rw [← Matrix.mulVec_mulVec, to_mer h.setting, ← Matrix.mulVec_mulVec,
    null_ray, Matrix.mulVec_smul, ← c.pitch_eq, Matrix.mulVec_mulVec,
    mer_eq, Matrix.smul_mulVec, smul_smul]

end Fore

/-! ## Boosting -/

section
omit [Request] [Design] [Forecast] [Pen.Press] [Flute]

def stretch (a : K) := Matrix.diagonal ![a ^ 2, a, a, 1]

theorem stretch_mul (a b : K) : stretch a * stretch b = stretch (a * b) := by
  unfold stretch
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_pow]

theorem stretch_inv {a} (ha : a ≠ 0) : (stretch a)⁻¹ = stretch a⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [stretch_mul, inv_mul_cancel₀ ha]
  unfold stretch
  have e : ![(1 : K) ^ 2, 1, 1, 1] = fun _ => 1 := by
    funext j
    fin_cases j <;> simp
  rw [e]
  exact Matrix.diagonal_one

end

section
variable (x : Screen i) (z u : K4)

/-- Probe in boosted coordinates. -/
def cov (X) := (x.p.jac z)ᵀ *ᵥ probe i u X

def columns := x.y.b.columns x.h (x.p.a z)

/-- Pitch-normalized velocity. -/
def kappa (X) := ((columns x z)⁻¹ * x.y.b.meridian i.ann u) *ᵥ ray X

end

namespace Fore

variable {x : Screen i} (c : Fore x)
include c

theorem jac_eq (z) : x.p.jac z = columns x z * stretch x.y.b.q := by
  change J x z * stretch x.y.b.alpha =
    J x z * stretch x.y.b.pitch * _
  unfold Roll.q
  rw [mul_assoc, stretch_mul, mul_div_cancel₀ _ c.pitch.ne_zero]

variable {z u : K4}

theorem lift (h : Focus x z u) (X) :
    (metric x z)⁻¹ *ᵥ cov x z u X =
      (i.ann.pocketUnit * x.y.b.q ^ 2) •
        (stretch x.y.b.q⁻¹ *ᵥ kappa x z u X) := by
  have s : ((x.y.b.alpha * i.ann.pocketUnit) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (mul_ne_zero c.alpha.ne_zero c.U_ne))
  have t : IsUnit (x.p.jac z)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (c.jac h.point).ne_zero
  unfold metric cov kappa
  rw [Matrix.mulVec_mulVec, mat_smul_inv _ s, inv_inv, smul_mul_assoc,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    Matrix.nonsing_inv_mul _ t, mul_one, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, c.cart h, Matrix.mulVec_smul, smul_smul]
  rw [c.jac_eq, Matrix.mul_inv_rev, stretch_inv c.q.ne_zero,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (columns x z)⁻¹]
  congr 1
  unfold Roll.q
  field_simp [c.U_ne]

theorem inv_bg (hz : z ∈ x.p.s.D) : (x.p.s.bg z)⁻¹ = mapC (metric x z)⁻¹ := by
  let f := algebraMap K KC
  have e : f.mapMatrix (metric x z) = x.p.s.bg z := (c.bg z).symm
  have unit : IsUnit (metric x z).det := by
    refine isUnit_iff_ne_zero.mpr fun h => (c.scene.ready hz).det ?_
    rw [← e, ← f.map_det, h, map_zero]
  apply Matrix.inv_eq_left_inv
  change f.mapMatrix _ * _ = _
  rw [← e, ← map_mul, Matrix.nonsing_inv_mul _ unit, map_one]

theorem velocity (h : Focus x z u) (X) (j) :
    (slit x z).P z (cov x z u X) j =
      ((i.ann.pocketUnit * x.y.b.q ^ 2 *
        (stretch x.y.b.q⁻¹ *ᵥ kappa x z u X) j : K) : KC) := by
  let f := algebraMap K KC
  change ((x.p.s.bg z)⁻¹ *ᵥ f ∘ cov x z u X) j = _
  rw [c.inv_bg h.point, mapC, ← f.map_mulVec, c.lift h]
  rfl

theorem rho (h : Focus x z u) (X) :
    Pole.Slit.rho (cov x z u X) =
      ((i.ann.pocketUnit * kappa x z u X 0 : K) : KC) := by
  have g (v) : (slit x z).P z v 0 = Pole.Slit.rho v := by
    change ∑ j, (x.p.s.bg z)⁻¹ 0 j * _ = _
    simp [c.row h.point, Pole.Slit.rho, ite_mul]
  rw [← g, c.velocity h]
  apply congrArg
  simp only [stretch, Matrix.mulVec_diagonal, Matrix.cons_val_zero]
  field_simp [c.q.ne_zero]

theorem side (h : Focus x z u) (X) (j) :
    (slit x z).P z (cov x z u X) (Pole.screen j) =
      ((i.ann.pocketUnit * x.y.b.q * kappa x z u X (Pole.screen j) : K) : KC) := by
  rw [c.velocity h]
  apply congrArg
  rw [stretch, Matrix.mulVec_diagonal]
  have e : ![x.y.b.q⁻¹ ^ 2, x.y.b.q⁻¹, x.y.b.q⁻¹, 1] (Pole.screen j) = x.y.b.q⁻¹ := by
    fin_cases j <;> rfl
  rw [e]
  field_simp [c.q.ne_zero]

end Fore

/-! ## Comparison -/

def level (x : Screen i) (z u : K4) (X : Pair) :=
  kappa x z u X 0

def incline (x : Screen i) (z u : K4) (X : Pair) : Pair :=
  fun j => (level x z u X)⁻¹ * kappa x z u X (Pole.screen j)

omit [Pen.Press] [Flute] in
theorem clarity_pos (i : Issue) : 0 < clarity i := by
  unfold clarity
  eprice [i.y.pos]

omit [Pen.Press] [Flute] in
theorem clarity_tip (i : Issue) : clarity i ≤ tip i := by
  unfold clarity tip
  eprice [i.y.pos]

omit [Pen.Press] [Flute] in
theorem cut_clarity (i : Issue) : cut i.y ≤ clarity i := by
  unfold clarity
  eprice [i.y.pos]

/-- Scalar comparison in the accuracy used for recharting. -/
structure Close (i : Issue) (a b : K) : Prop where
  diff : Price (clarity i) (a - b)
  right : Price 0 b

namespace Close
omit [Pen.Press] [Flute]

variable {a a' b b' : K}

theorem left (h : Close i a a') : Price 0 a := by
  simpa only [sub_add_cancel] using
    (h.diff.mono (clarity_pos i).le).add h.right

theorem exact (h : Close i a a') (e : ExactPrice 0 a') : ExactPrice 0 a := by
  simpa only [add_comm a', sub_add_cancel] using e.add (h.diff.high (clarity_pos i))

theorem refl (h : Price 0 a) : Close i a a :=
  ⟨by rw [sub_self]; exact .zero, h⟩

theorem add (h : Close i a a') (g : Close i b b') : Close i (a + b) (a' + b') :=
  ⟨by rw [add_sub_add_comm]; exact h.diff.add g.diff, h.right.add g.right⟩

theorem mul (h : Close i a a') (g : Close i b b') : Close i (a * b) (a' * b') where
  diff := by
    rw [← sub_add_sub_cancel (a * b) (a' * b) (a' * b'), ← sub_mul, ← mul_sub]
    exact ((h.diff.mul g.left).mono (add_zero _).ge).add
      ((h.right.mul g.diff).mono (zero_add _).ge)
  right := (h.right.mul g.right).mono (zero_add _).ge

theorem square (h : Close i a a') : Close i (a ^ 2) (a' ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem inv (h : Close i a a') (e : ExactPrice 0 a') : Close i a⁻¹ a'⁻¹ where
  diff := by
    rw [inv_sub_inv (h.exact e).ne_zero e.ne_zero]
    zprice [h.diff, e, h.exact e]
  right := e.inv.price.mono (neg_zero.ge)

end Close

def numerator (t : K) (X : Pair) := sq X • ![t, 0] - X

section
omit [Request] [Design] [Forecast] [Pen.Press] [Flute]

theorem numerator_high {t : K} (ht : Price 0 t) {X} (hx : X ∈ disc 0 0) :
    High 0 (numerator t X) := by
  have hs := Chart.sq_high hx
  rw [mem_disc, sub_zero] at hx
  unfold numerator
  zprice [hs, hx, ht]

theorem model_long (t : K) (X : Pair) :
    (Roll.mer t *ᵥ ray X) 0 = longitudinal t X := by
  simp [Roll.mer, ray, longitudinal]
  ring

theorem model_side (t : K) (X : Pair) (j) :
    (Roll.mer t *ᵥ ray X) (Pole.screen j) = numerator t X j := by
  fin_cases j <;> simp [Roll.mer, ray, Pole.screen, numerator]
  ring

end

namespace Fore

variable {x : Screen i} {z u : K4} {X : Pair} (c : Fore x) (h : Focus x z u)
include c h

theorem frame :
    Price (clarity i)
      ((columns x z)⁻¹ * x.y.b.meridian i.ann u - Roll.mer (angle x.h)) := by
  rw [angle, ← c.register.angle]
  exact c.well.frame u h.pocket x.h _ (c.reel.lit h.point) h.hit

theorem compare (hx : X ∈ disc 0 0) :
    Price (clarity i) (kappa x z u X - Roll.mer (angle x.h) *ᵥ ray X) := by
  rw [kappa, ← Matrix.sub_mulVec]
  exact ((c.frame h).mulVec (price_ray hx)).mono (add_zero _).ge

theorem close_level (hx : X ∈ disc 0 0) :
    Close i (level x z u X) (longitudinal (angle x.h) X) where
  diff := by
    rw [← model_long]
    exact c.compare h hx 0
  right := (Chart.exact (price_angle _) hx).price

theorem exact_level (hx : X ∈ disc 0 0) :
    ExactPrice 0 (level x z u X) :=
  (c.close_level h hx).exact (Chart.exact (price_angle _) hx)

theorem close_incline (hx : X ∈ disc 0 0) (j) :
    Close i (incline x z u X j) (slant (angle x.h) X j) := by
  have p : Close i (kappa x z u X (Pole.screen j)) (numerator (angle x.h) X j) :=
    ⟨by rw [← model_side]; exact c.compare h hx _, (numerator_high (price_angle _) hx).price j⟩
  exact ((c.close_level h hx).inv (Chart.exact (price_angle _) hx)).mul p

theorem high_incline (hx : X ∈ disc 0 0) : High 0 (incline x z u X) := by
  have g : Price (clarity i) (incline x z u X - slant (angle x.h) X) :=
    fun j => (c.close_incline h hx j).diff
  have k := Chart.mem (price_angle x.h) hx
  rw [mem_disc, sub_zero] at k
  simpa only [sub_add_cancel] using (g.high (clarity_pos i)).add k

theorem Z (hx : X ∈ disc 0 0) (j) :
    (slit x z).Z (cov x z u X) j = incline x z u X j := by
  change (slit x z).P z _ _ / (_ * (x.y.b.q : KC)) = _
  rw [c.side h, c.rho h, ← KC.ofK_mul, ← KC.ofK_div]
  congr 1
  unfold incline
  rw [← level]
  field_simp [c.U_ne, c.q.ne_zero, (c.exact_level h hx).ne_zero]

theorem cov_price (hx : X ∈ disc 0 0) :
    Price (-4 * x.p.s.w) (cov x z u X) ∧
    Price (2 * depth x - 4 * x.p.s.w) (cov x z u X 0) ∧
    ∀ j, Price (depth x - 4 * x.p.s.w) (cov x z u X (Pole.screen j)) := by
  let v := (J x z)ᵀ *ᵥ probe i u X
  have hj : Price (-x.p.s.g) (J x z)ᵀ := fun j k => c.J_price h.point k j
  have hp : Price (-3 * tip i) (probe i u X) := (plain h.setting hx).1
  have hv : Price (-4 * x.p.s.w) v := (hj.mulVec hp).mono (by price [c.chain])
  have e : cov x z u X = stretch x.y.b.alpha *ᵥ v := by
    change (J x z * stretch x.y.b.alpha)ᵀ *ᵥ probe i u X = _
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    unfold stretch
    rw [Matrix.diagonal_transpose]
  rw [e]
  have b : Price 0 (![x.y.b.alpha ^ 2, x.y.b.alpha, x.y.b.alpha, 1] : K4) := by
    zprice [c.alpha, c.chain]
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩ <;> rw [stretch, Matrix.mulVec_diagonal]
  · exact ((b j).mul (hv j)).mono (zero_add _).ge
  · exact ((c.alpha.price.pow 2).mul (hv 0)).mono (by push_cast; linarith only)
  · have m := (c.alpha.price.mul (hv (Pole.screen j))).mono
        (show depth x - 4 * x.p.s.w ≤ _ by linarith only)
    fin_cases j <;> exact m

theorem spot (hx : X ∈ disc 0 0) : (slit x z).Spot (cov x z u X) where
  radial := by
    rw [c.rho h, ← level]
    simpa only [add_zero] using ((c.radial z).mul (c.exact_level h hx)).ofK
  angle := high_pi_iff.mpr fun j => by
    rw [c.Z h hx]
    exact ((c.high_incline h hx).apply j).ofK
  long := (c.cov_price h hx).2.1.mono (by simp only [slit]; price [c.chain])
  sharp := (c.cov_price h hx).2.2
  across j := ((c.cov_price h hx).2.2 j).mono (by simp only [slit]; price [c.chain])

end Fore

end

/-! ## Polarization calibration -/

section

open ZoomCalc Head E.Ark
open scoped Matrix

/-! ## Reference groups -/

abbrev Leg := Fin 24

abbrev left : Finset Leg := Pen.Press.left

theorem card_left : left.card = 12 := by decide +kernel

theorem card_right : leftᶜ.card = 12 := by
  rw [Finset.card_compl, card_left, Fintype.card_fin]

theorem mem_left {j} : j ∈ left ↔ j.val < 12 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem moment_half {A : Type} [CommRing A] (w : Leg → A) :
    Pen.momentH w = ∑ j ∈ left, w j := by
  simp [Pen.momentH, Pen.momentA, Pen.counts, Pen.Voice.half, ite_mul, ← Finset.sum_filter]
  rfl

variable [Pen.Press]

abbrev family := Pen.Press.family true

theorem intercept_eq : Head.intercept = ∑ j ∈ left, family.wt j * family.u j := by
  simp [Head.intercept, Pen.momentT, Pen.Family.velocity,
    Pen.counts, Pen.Voice.half, ite_mul, ← Finset.sum_filter]
  rfl

section
variable [Pen.Press.Rank]

theorem weight_left : ∑ j ∈ left, family.wt j = 0 :=
  Pen.Press.Rank.optical.half

theorem weight_right : ∑ j ∈ leftᶜ, family.wt j = 0 :=
  Pen.Press.Rank.optical.right.incident

/-- Longitudinal separation of all other proper totals. -/
theorem weight_ne {S : Finset Leg} (hs : Pole.Mid S)
    (hl : S ≠ left) (hr : S ≠ leftᶜ) : ∑ j ∈ S, family.wt j ≠ 0 := by
  intro e
  let c : Leg → ℤ := fun j => if j ∈ S then 1 else 0
  have sep := Pen.Press.Rank.optical.longitudinal c (Set.mem_univ _) (by
    simpa [c, ite_mul, ← Finset.sum_filter] using e)
  have side {i j} (hi : i ∈ S) (hj : j ∉ S) : ¬(i ∈ left ↔ j ∈ left) := by
    intro g
    simpa [c, hi, hj] using sep i j g
  obtain ⟨i, hi⟩ := hs.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hs.2 (Finset.eq_univ_of_forall h)
  have key (k) : k ∈ S ↔ (i ∈ left ↔ k ∈ left) := by
    constructor
    · intro g
      apply not_iff_not.mp
      exact (not_iff.mp (side hi hj)).trans (not_iff.mp (side g hj)).symm
    · intro t
      by_contra u
      exact side hi u t
  by_cases p : i ∈ left
  · exact hl (Finset.ext fun k => by simp [key, p])
  · exact hr (Finset.ext fun k => by simp [key, p])

end

variable [Zoom]

def freq (j : Leg) := K.real (family.wt j)

def interceptK := K.real Head.intercept

def shim (j : Leg) := K.real (family.shim j)

theorem price_freq : Price 0 freq := fun _ => .real _

theorem price_shim : Price 0 shim := fun _ => .real _

theorem map_weight (S : Finset Leg) :
    ∑ j ∈ S, freq j = K.real (∑ j ∈ S, family.wt j) := (map_sum ..).symm

theorem freq_incident [Pen.Press.Rank] {S} (hs : S = left ∨ S = leftᶜ) :
    ∑ j ∈ S, freq j = 0 := by
  rw [map_weight]
  rcases hs with rfl | rfl
  · rw [weight_left, map_zero]
  · rw [weight_right, map_zero]

theorem freq_regular [Pen.Press.Rank] {S} (hs : Pole.Mid S)
    (hl : S ≠ left) (hr : S ≠ leftᶜ) : ExactPrice 0 (∑ j ∈ S, freq j) := by
  rw [map_weight]
  exact .real (weight_ne hs hl hr)

variable [Request] [Design] [Forecast] {i : Issue}

section
variable (x : Screen i) (L : Stripe i.menu)

def speed (j : Leg) : Pair :=
  family.velocities (Pen.Print.yaw x.y.b.yaw L.val) j

def drift : Pair :=
  interceptK⁻¹ • ∑ j ∈ left, freq j • speed x L j

theorem speed_yaw (j) :
    speed x L j =
      K.real (family.u j) • course L + K.real (family.f j) • ![0, x.y.b.yaw] := by
  have r (u : ℝ) : algebraMap ℝ K u = K.real u := rfl
  funext k
  fin_cases k <;>
    simp [speed, Pen.Family.velocities, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pen.Print.yaw, Pen.Family.velocity, r, course, mul_comm]

theorem speed_sum (S : Finset Leg) :
    ∑ j ∈ S, freq j • speed x L j =
      K.real (∑ j ∈ S, family.wt j * family.u j) • course L +
      K.real (∑ j ∈ S, family.wt j * family.f j) • ![0, x.y.b.yaw] := by
  simp_rw [speed_yaw, smul_add, smul_smul]
  simp only [Finset.sum_add_distrib, freq, map_sum, map_mul, Finset.sum_smul]

theorem speed_total : ∑ j, freq j • speed x L j = 0 := by
  have e := (Pen.Press.proper true).wt.vector
  have g : ∑ j, family.wt j * family.u j = 0 := congrFun e 0
  have h : ∑ j, family.wt j * family.f j = 0 := congrFun e 1
  rw [speed_sum, g, h, map_zero, zero_smul, zero_smul, add_zero]

end

variable [Flute]

namespace Fore

variable {x : Screen i} (c : Fore x)

include c

theorem intercept_exact : ExactPrice 0 interceptK := .real c.well.ink.intercept_ne

theorem yaw_exact : ExactPrice (yaw i) x.y.b.yaw := by
  rw [c.register.yaw]
  exact .mon _

variable (L : Stripe i.menu)

theorem left_eq :
    ∑ j ∈ left, freq j • speed x L j = interceptK • drift x L :=
  (smul_inv_smul₀ c.intercept_exact.ne_zero _).symm

theorem right_eq :
    ∑ j ∈ leftᶜ, freq j • speed x L j = -interceptK • drift x L := by
  have e := Finset.sum_add_sum_compl left (fun j => freq j • speed x L j)
  rw [speed_total, c.left_eq] at e
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right e

theorem drift_diff : Price (yaw i) (drift x L - course L) := by
  rw [drift, speed_sum, ← intercept_eq, ← interceptK, smul_add,
    inv_smul_smul₀ c.intercept_exact.ne_zero, add_sub_cancel_left]
  zprice [c.yaw_exact, c.intercept_exact]

theorem close_drift (j) : Close i (drift x L j) (course L j) :=
  ⟨(c.drift_diff L j).mono ((clarity_tip i).trans c.chain.2.1), price_course L j⟩

theorem drift_price : Price 0 (drift x L) := fun j => (c.close_drift L j).left

theorem near :
    Dict.Synth.Near (yaw i) family.u family.wt 0 (course L) (speed x L) freq where
  velocity j := by
    rw [speed_yaw, zero_add, add_sub_cancel_left]
    zprice [c.yaw_exact]
  weight j := by
    rw [freq, sub_self]
    exact .zero

end Fore

/-! ## Cheap transverse geometry -/

namespace Fore

variable {x : Screen i} (c : Fore x)
include c

theorem map_gram (z) : x.p.s.G z = mapC (gram x z) := c.bright.pass.upper z

theorem map_gamma (z) : x.p.s.Γ z = mapC (gamma x z) := c.bright.pass.lower z

theorem lens {z} (hz : z ∈ x.p.s.D) (L : Stripe i.menu) :
    Dict.Synth.Lens 0 (yaw i) (gamma x z) (gram x z) (pol x z) 0 (course L) :=
  (c.lustre hz).lens (price_course L) ExactPrice.one.low (by price [c.chain]) .zero

end Fore

def wy (x : Screen i) (z : K4) (L : Stripe i.menu) : Word → K :=
  Pole.Wy left (gamma x z) (gram x z) (pol x z) (speed x L) freq (drift x L)

namespace Fore

variable [Dict.SynthTheory] [Pen.Press.Rank] {x : Screen i}
  (c : Fore x) {z : K4} (hz : z ∈ x.p.s.D)
include c hz

theorem calibrated (L : Stripe i.menu) :
    Dict.Synth.Dual 0 (yaw i) (dual x z L) (wy x z L) := by
  have g := Dict.SynthTheory.optic (σ := Leg) (by rw [Fintype.card_fin]; decide)
    (I := left) (by rw [card_left]; decide) (by rw [card_right]; decide)
    Pen.Press.Rank.optical (r := 1) one_ne_zero (c.lens hz L)
  rw [mul_zero] at g
  exact g.dual (c.near L) (by rw [map_one, one_smul]; exact c.drift_diff L)

theorem price_row (L : Stripe i.menu) : Price 0 (wy x z L) :=
  fun w => ((c.calibrated hz L).price_row w).mono neg_zero.ge

end Fore

/-! ## Freezing the frame after polarization synthesis -/

section

variable (x : Screen i) (z u : K4) (X : Pair)
    (L : Stripe i.menu) (n : Node i.menu)

/-- Meridian shape with actual local inclination. -/
def shape :=
  level x z u X ^ 2 * Cameo.kernel (node n) (drift x L) (incline x z u X)

def frozen :=
  longitudinal (angle x.h) X ^ 2 *
    Cameo.kernel (node n) (course L) (slant (angle x.h) X)

end

namespace Fore

variable {x : Screen i} (c : Fore x) {z u} {X : Pair} (h : Focus x z u)
    (hx : X ∈ disc 0 0) (L : Stripe i.menu) (n : Node i.menu)
include c h hx

theorem close_shape : Close i (shape x z u X L n) (frozen x X L n) := by
  have e := Cameo.exact_pole (node_exact n) (price_course L)
    (Chart.mem (price_angle x.h) hx)
  refine (c.close_level h hx).square.mul
    (((Close.add (.refl (node_exact n).price) ?_).inv e).square)
  simp only [dotProduct, Fin.sum_univ_two]
  exact ((c.close_drift L _).mul (c.close_incline h hx _)).add
    ((c.close_drift L _).mul (c.close_incline h hx _))

theorem price_shape : Price 0 (shape x z u X L n) :=
  (c.close_shape h hx L n).left

variable [Dict.SynthTheory] [Pen.Press.Rank]

theorem synthesis :
    Price (clarity i)
      (shape x z u X L n * (∑ w, wy x z L w * dual x z L w) - frozen x X L n) := by
  have q := (c.calibrated h.point L).price_error
  rw [sub_zero] at q
  have g : Close i (∑ w, wy x z L w * dual x z L w) 1 :=
    ⟨q.mono ((clarity_tip i).trans c.chain.2.1), .one⟩
  simpa only [mul_one] using ((c.close_shape h hx L n).mul g).diff

end Fore

/-- Leading shape, before paying. -/
def leading (x : Screen i) (z u : K4) (X : Pair) (L : Stripe i.menu) (n : Node i.menu)
    (w : Word) : KC :=
  (x.p.s.amp z) ^ 24 * wy x z L w * shape x z u X L n

/-- Enough from a single stencil row. -/
structure Ticketed (x : Screen i) (z u : K4)
    (L : Stripe i.menu) (w : Word)
    (r : Node i.menu → Run) (ink : SkyInk) (a : Node i.menu → K) : Prop where
  energy : Price (200 * pay i.y) (∑ n, a n • (r n).E)
  optic {X : Pair} : Price (step i.y) X →
    Price (clarity i)
      (fee i • factor i.roll • (∑ n, a n • (r n).H (probe i u X)) -
        ∑ n, a n • (billing x z (.pole L n w) ink * leading x z u X L n w))

variable [Dict.SynthTheory] [Pen.Press.Rank]

namespace Fore

variable {x : Screen i} {z u r R inks} (c : Fore x) (h : Show x z u r R inks)
include c h

theorem paid {X : Pair} (hx : X ∈ disc 0 0) (L : Stripe i.menu) (n : Node i.menu)
    (w : Word) :
    Price (clarity i)
      (billing x z (.pole L n w) (inks L w) * leading x z u X L n w -
        (shape x z u X L n * (wy x z L w * dual x z L w)) • r) := by
  have e : Price (24 * (-x.p.s.g)) (leading x z u X L n w) := by
    unfold leading
    zprice [c.price_shape h.focus hx L n, c.price_row h.focus.point L w,
      c.scene.amp.price h.focus.point]
  have p := ((h.pay L n w).mul e).mono
    (show clarity i ≤ _ by price [clarity_tip i, c.chain])
  rw [sub_mul] at p
  have t : (shape x z u X L n * (wy x z L w * dual x z L w)) • r =
      ((x.p.s.amp z) ^ 24)⁻¹ * dual x z L w * r * leading x z u X L n w := by
    rw [KC.smul_def, KC.ofK_mul, KC.ofK_mul, leading]
    field_simp [(c.scene.ready h.focus.point).amp_ne]
  rwa [t]

theorem word_sum {X : Pair} (hx : X ∈ disc 0 0) (L : Stripe i.menu) (n : Node i.menu) :
    Price (clarity i)
      ((∑ w, billing x z (.pole L n w) (inks L w) * leading x z u X L n w)
        - frozen x X L n • r) := by
  have g := (c.synthesis h.focus hx L n).smul h.datum
  rw [add_zero, sub_smul, Finset.mul_sum, Finset.sum_smul] at g
  have e := Price.sum (s := Finset.univ) fun w _ => c.paid h hx L n w
  rw [Finset.sum_sub_distrib] at e
  simpa only [sub_add_sub_cancel] using e.add g

variable {a : Plan i.menu} (ha : ∀ L, Clear (a L))
    (rows : ∀ L w, Ticketed x z u L w (fun n => R L n w) (inks L w) (a L))
include ha rows

theorem stripe {X : Pair} (hx : Price (step i.y) X) (L : Stripe i.menu) :
    Price (clarity i)
      (fee i • factor i.roll •
          (∑ n, ∑ w, a L n • (R L n w).H (probe i u X))
        - (∑ n, a L n * frozen x X L n) • r) := by
  have hm : X ∈ disc 0 0 := by rw [mem_disc, sub_zero]; exact hx.high (step_pos i.y)
  have e := Price.sum (s := Finset.univ) fun w _ => (rows L w).optic hx
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum] at e
  conv at e =>
    arg 2
    rhs
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
  have g := Price.sum (s := Finset.univ) fun n _ => ((ha L).price n).smul (c.word_sum h hm L n)
  simp only [smul_sub, smul_smul, zero_add, Finset.sum_sub_distrib] at g
  rw [Finset.sum_comm, Finset.sum_smul]
  simpa only [sub_add_sub_cancel] using e.add g

/-- Assemble the pose from the per-ticket estimate, via polarization. -/
theorem award : Award i x.h u r R a where
  energy := by
    unfold effect
    refine Price.sum fun L _ => ?_
    rw [Finset.sum_comm]
    exact Price.sum fun w _ => (rows L w).energy
  optic {X} hx := by
    have eq : reward a x.h X = ∑ L, ∑ n, a L n * frozen x X L n := by
      unfold reward Cameo.column
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    simp only [tilt, Finset.sum_apply, Pi.smul_apply]
    have e := Price.sum (s := Finset.univ) fun L _ => c.stripe h ha rows hx L
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul,
      ← eq] at e
    exact e.mono (cut_clarity _)

end Fore

end

/-! # Microscope -/

section

open ZoomCalc Head E.Ark
open scoped Matrix

theorem proper {S : Finset Leg} (h : Pole.Mid S) : Solo.Proper S :=
  ⟨Finset.card_pos.mpr h.1, Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h.2)⟩

variable [Zoom]

/-- Exceptional label flag, here for optical transactions. -/
def exception (S : Finset Leg) :=
  (Label.ofCounts (Ticket.bit S)).pair

theorem half (x : K) :
    Label.half x = Label.ofCounts (fun j => if j ∈ left then x else 0) := by
  funext i
  simp [Label.half, Label.ofCounts, mem_left]

theorem ordinary {S : Finset Leg} (h : Solo.Proper S)
    (g : S ⊂ left ∨ S ⊂ leftᶜ) : exception S = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have e := (Label.pair_iff.mp p).2
  rw [half] at e
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h.1
  rcases g with f | f
  · obtain ⟨i, hi, ne⟩ := (Finset.ssubset_iff_of_subset f.1).mp f
    simpa [Ticket.bit, hj, ne, f.1 hj, hi] using Label.ofCounts_eq e j i
  · obtain ⟨i, hi, ne⟩ := (Finset.ssubset_iff_of_subset f.1).mp f
    simpa [Ticket.bit, hj, ne, Finset.mem_compl.mp (f.1 hj), Finset.mem_compl.mp hi] using
      Label.ofCounts_eq e j i

variable [Request] [Design] [Forecast] {i : Issue}

def pinhole (x : Screen i) := Roll.aperture i.y.f x.h

namespace Fore

variable [Pen.Press] [Flute] {x : Screen i} (c : Fore x)
include c

theorem aperture : pinhole x ≤ x.p.s.g := by
  calc
    _ ≤ i.y.f * (1e7 * db i.menu) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left x.h.band.scale_bounds.2.le (by norm_num)) (by eprice [i.y.pos])
    _ ≤ _ := by
      rw [c.tariff]
      simp only [Lyre.tariff]
      eprice [i.y.pos]

theorem move (z) :
    Set.MapsTo x.p.a (slit x z).room (disc (pinhole x) (x.p.a z)) := by
  let v := x.v
  have e : x.p.a = v.warp := c.bright.warp
  have stretch (j : Fin 3) : Price (depth x) (v.stretch j.castSucc) := by
    fin_cases j
    · exact (c.alpha.price.pow 2).mono (by push_cast; price [c.chain])
    · exact c.alpha.price
    · exact c.alpha.price
  rw [e]
  intro w hw
  rw [mem_disc, high_prod_iff]
  refine ⟨high_pi_iff.mpr fun j => ?_, (hw 3).mono ?_⟩
  · change High _ ((v.warp w).1 j - (v.warp z).1 j)
    rw [v.warp_fst, v.warp_fst, add_sub_add_left_eq_sub, ← mul_sub]
    refine ((stretch j).mul_high (hw _)).mono ?_
    simp only [Pole.Slit.xFee, slit]
    split <;> price [c.aperture, c.chain]
  · change pinhole x ≤ x.p.s.N / 4
    price [c.aperture, c.chain]

end Fore

/-- Playback data at one stripe and polarization. -/
structure Take (x : Screen i) where
  z : K4
  u : K4
  L : Stripe i.menu
  w : Word
  J : SkyInk
  Y : Node i.menu → K → Mount.Track 24

namespace Take

variable {x : Screen i}

section
variable (a : Take x) (n : Node i.menu) (t : K)

def d := slit x a.z

def g := Ticket.pole a.L n a.w

def pool := (a.g n).pool

def band := (a.g n).band x.y.b x.p.s

def lane := x.p.strip i.post (a.g n) a.J (a.Y n)

def line (a : Take x) (t : K) (n : Node i.menu) := (a.lane n).line t

def seed (j) := x.p.color i.post (a.g n) a.J t j a.z

theorem input (j) :
    (a.line t n).input j a.z = Pi.single (a.w j) (a.seed n t j) := by
  change _ • Pi.single (a.w j) 1 = _
  rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

def ref (j) := x.y.b.ref (a.pool n) j

def hz (j) := x.y.b.weight x.h (a.pool n) j 1 (x.p.reel.code t)

def nib (j z) := x.y.b.nib x.h (a.pool n) j 1 (x.p.reel.code t) (x.p.a z)

theorem map_ref (j) : (a.band n).refHz j = a.ref n j :=
  congrArg KC.ofK (one_mul _)

theorem map_hz (j) : (a.line t n).hz j = a.hz n t j :=
  congrArg KC.ofK (one_mul _)

theorem map_k (j z k) : (a.line t n).k j z k = a.nib n t j z k :=
  congrArg KC.ofK (one_mul _)

theorem exc {S} (h : Solo.Proper S) :
    ((a.g n).hard S 0).exc = exception S := by
  rw [Hard.exc, Ticket.hard_pool _ h, Ticket.hard_label _ h, Ticket.knot_full]
  exact Bool.true_and _

theorem longitude (S z) :
    (a.band n).total x.p.s S z 0 = ∑ j ∈ S, (a.band n).refHz j := by
  rw [Solo.Band.total, Tree.mom, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_one _

theorem gauge {S} (h : Solo.Proper S) (z) :
    (a.band n).gauge S z =
      if exception S then
        (a.band n).iq x.p.s S z • (x.p.s.u z *ᵥ (a.band n).total x.p.s S z)
      else SW.Rosen.gauge ((a.band n).total x.p.s S z 0)⁻¹ := by
  rw [← a.exc n h]
  rfl

end

variable [Pen.Press] [Flute]

def cue (a : Take x) (t : K) (n : Node i.menu) : Pole.Cue Leg where
  band := a.band n
  line := a.line t n
  node := node n
  b := KC.ofK ∘ drift x a.L
  unit := interceptK
  freq := KC.ofK ∘ freq
  word := a.w
  seed := a.seed n t

structure Valid (a : Take x) : Prop where
  c : Fore x
  h : Focus x a.z a.u
  proj (n) : x.p.Projected i.post (a.g n) a.J (a.Y n)

def slope (x : Screen i) (j) := (x.y.b.q * interceptK) * shim j

namespace Valid

variable {a : Take x} (v : a.Valid)
include v

theorem ink : x.y.b.Ink i.y.f := v.c.well.ink

theorem lane (n) : (a.lane n).Good x.p.s (a.band n) := (v.proj n).good

theorem line {t} (ht : t ∈ Tape.window x.y.b) (n) :
    (a.line t n).Good x.p.s (a.band n) := (v.lane n).good ht

/-! ## Reference model -/

theorem vel (n) : x.y.b.vel (a.pool n) = speed x a.L := v.ink.printed.vel _

theorem map_vel (n) : (a.band n).v = fun j => KC.ofK ∘ speed x a.L j := by
  rw [← v.vel n]
  rfl

theorem affine (n j) : a.ref n j = freq j + node n * slope x j := by
  rw [ref, v.ink.printed.ref, slope, ← mul_assoc, mul_comm (node n), node_eq]
  rfl

theorem slope_price (j) : Price (depth x - tip i) (slope x j) := by
  unfold slope
  zprice [v.c.q, v.c.intercept_exact, price_shim j]

theorem ref_diff (n j) : Price (x.p.s.h / 2) (a.ref n j - freq j) := by
  rw [v.affine, add_sub_cancel_left]
  exact ((node_exact n).price.mul (v.slope_price j)).mono (by price [v.c.chain])

theorem regular [Pen.Press.Rank] (n) {S} (h : Pole.Mid S)
    (hl : S ≠ left) (hr : S ≠ leftᶜ) :
    ExactPrice 0 (∑ j ∈ S, (a.band n).refHz j) := by
  simp only [a.map_ref, ← KC.ofK_sum]
  have e : Price (x.p.s.h / 2) ((∑ j ∈ S, a.ref n j) - ∑ j ∈ S, freq j) := by
    rw [← Finset.sum_sub_distrib]
    exact .sum fun j _ => v.ref_diff n j
  apply ExactPrice.ofK
  zprice [e, freq_regular h hl hr, v.c.chain]

theorem shift (n) : x.y.b.shift (a.pool n) = 0 := v.ink.printed.shift _

/-! ## Detuning -/

theorem money (n m r) :
    x.y.b.money x.h (a.pool n) 1 r = x.y.b.money x.h (a.pool m) 1 r := by
  unfold Roll.money
  rw [v.shift, v.shift]

theorem hz_const (n m t j) :
    a.hz n t j - a.ref n j = a.hz m t j - a.ref m j := by
  unfold hz ref
  simp only [v.ink.printed.weight, one_mul, add_sub_cancel_left]
  rw [v.money n m]
  rfl

theorem hz_sum (n t) : ∑ j, a.hz n t j = 0 :=
  (v.ink.detuned (a.pool n) rfl x.h 1 (x.p.reel.code t)).scalar

theorem hz_left (n t) : ∑ j ∈ left, a.hz n t j = x.y.b.q * (node n * interceptK) := by
  let p : Leg → Bool := fun j => a.w j == 1
  have e : Pen.momentH (a.hz n t) = 1 * Pen.momentH (x.y.b.ref (.pole a.L n p)) :=
    v.ink.paired_exact _ _ _ _ _ _
  rw [← moment_half, e, one_mul, v.ink.paired, ← interceptK, ← node_eq, mul_assoc,
    mul_comm interceptK]

theorem hz_right (n t) : ∑ j ∈ leftᶜ, a.hz n t j = x.y.b.q * (node n * -interceptK) := by
  rw [mul_neg, mul_neg, ← v.hz_left n t]
  exact eq_neg_of_add_eq_zero_right
    ((Finset.sum_add_sum_compl left (a.hz n t)).trans (v.hz_sum n t))

section
variable {t : K} (ht : t ∈ Tape.window x.y.b)
include ht

theorem hz_diff (n j) : Price (x.p.s.h / 2) (a.hz n t j - freq j) := by
  have p := v.ink.repair x.h (a.pool n) j 1 _ .one (v.c.reel.bill ht)
  rw [one_mul] at p
  rw [← sub_add_sub_cancel (a.hz n t j) (a.ref n j)]
  exact (p.mono (le_trans (by price [v.c.chain]) v.c.reel.cp)).add (v.ref_diff n j)

variable {z : K4} (hz : z ∈ x.p.s.D)
include hz

theorem clean (n j) :
    x.y.b.Clean i.y.f x.h (a.pool n) j 1 (x.p.reel.code t) (x.p.a z) :=
  v.c.reel.script.clean _ _ _ _ _ _ .one (v.c.reel.bill ht) (v.c.reel.lit hz)

theorem long (n j) :
    Price (depth x - tip i + x.p.s.h / 2) (a.nib n t j z 0 - a.hz n t j) :=
  (v.clean ht hz n j).longitude.mono (by
    rw [← depth_eq x, ← pinhole]
    price [v.c.chain, v.c.aperture])

theorem nib_diff (n j) : Price (3 * x.p.s.N)
    (a.nib n t j z - a.hz n t j • Roll.ray (gram x z) (speed x a.L j)) := by
  rw [← v.vel n]
  exact (v.clean ht hz n j).bound.mono (by
    rw [← depth_eq x, ← pinhole]
    price [v.c.chain, v.c.aperture])

theorem side (n j k) : Price (x.p.s.h / 2)
    (a.nib n t j z (Pole.screen k) - freq j * speed x a.L j k) := by
  have p : Price 0 (speed x a.L j) := v.vel n ▸ v.ink.vel (a.pool n) j
  rw [← sub_add_sub_cancel _ (a.hz n t j * speed x a.L j k), ← sub_mul]
  apply Price.add _ (((v.hz_diff ht n j).mul (p k)).mono (add_zero _).ge)
  have g := (v.nib_diff ht hz n j (Pole.screen k)).mono
    (show x.p.s.h / 2 ≤ _ by price [v.c.chain])
  fin_cases k <;> exact g

end

/-! ## Slit estimates -/

variable {t : K}

theorem hol_k (n j) : Hol ((a.line t n).k j) a.d.room := by
  have g : Hol (a.nib n t j) a.d.room :=
    (v.c.reel.script.nib _ _ _ _ _ _ (v.c.reel.lit v.h.point)).comp
      v.c.reel.reg (v.c.move a.z)
  rw [show (a.line t n).k j = fun z k => (a.nib n t j z k : KC) from
    funext fun z => funext fun k => a.map_k n t j z k]
  intro _ hy hm k
  exact ((g hy hm).apply k).ofK

omit v [Flute] in
theorem cue_k (n S z k) :
    (a.cue t n).k S z k = ((∑ j ∈ S, a.nib n t j z k : K) : KC) := by
  change (∑ j ∈ S, (a.line t n).k j z) k = _
  simp only [Finset.sum_apply, a.map_k, KC.ofK_sum]

variable (ht : t ∈ Tape.window x.y.b)
include ht

/-- Agreement at the gliding pole. -/
theorem shifted {n S e}
    (g : ∑ j ∈ S, a.hz n t j = x.y.b.q * (node n * e))
    (f : ∑ j ∈ S, freq j • speed x a.L j = e • drift x a.L) :
    (a.cue t n).Shift a.d S e where
  long {z} hz := by
    rw [cue_k]
    change Price _ (_ - (x.y.b.q : KC) * ((node n : KC) * e))
    rw [← KC.ofK_mul, ← KC.ofK_mul, ← g, ← KC.ofK_sub, ← Finset.sum_sub_distrib]
    exact Price.ofK (.sum fun j _ => v.long ht (v.c.contains v.h.point hz) n j)
  side {z} hz k := by
    have h : ∑ j ∈ S, freq j * speed x a.L j k = e * drift x a.L k := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun f k
    rw [cue_k]
    change Price _ (_ - (e : KC) * (drift x a.L k : KC))
    rw [← KC.ofK_mul, ← h, ← KC.ofK_sub, ← Finset.sum_sub_distrib]
    exact Price.ofK (.sum fun j _ => v.side ht (v.c.contains v.h.point hz) n j k)

theorem good [Pen.Press.Rank] (n) : (a.cue t n).Good x.p.s a.d left where
  slit := v.c.good v.h.point
  line := v.line ht n
  size := Fintype.card_fin _
  half := card_left
  w := rfl
  h := rfl
  N := rfl
  room := v.c.contains v.h.point
  inv _ := rfl
  taper := v.h.taper
  y h := ((v.proj n).width ht _ (proper h) v.h.point).mono v.c.box
  k := v.hol_k n
  gauge {S} h g z _ := by
    change (a.band n).gauge S z = _
    rw [a.gauge n h.proper, ite_eq_right (Bool.eq_false_iff.mp (ordinary h.proper g)), a.longitude]
    rfl
  regular h hl hr := (v.regular n h hl hr).low.mono v.c.scene.tariff.p_pos.le
  node := (node_exact n).ofK
  slope k := (v.c.drift_price a.L k).ofK
  unit := v.c.intercept_exact.ofK
  left := v.shifted ht (v.hz_left n t) (v.c.left_eq _)
  right := by
    change (a.cue t n).Shift _ _ (- (interceptK : KC))
    rw [← KC.ofK_neg]
    exact v.shifted ht (v.hz_right n t) (v.c.right_eq _)
  freq j := by
    change Price _ ((a.band n).refHz j - freq j)
    rw [a.map_ref, ← KC.ofK_sub]
    exact (v.ref_diff n j).ofK
  incidence S h := by
    change ∑ j ∈ S, (freq j : KC) = 0
    rw [← KC.ofK_sum, freq_incident h, KC.ofK_zero]
  seed := a.input n t

end Valid
end Take
end

section

open ZoomCalc Head E.Ark
open scoped Matrix

/-! ## Stencil variation -/

open Solo

variable [Zoom]

section
variable {ι : Type} [Fintype ι] {s : Solo.Swatch ι} {p q : ℝ}

theorem cyan_dot {l : Type} [Fintype l] {f g : ι → l → KC}
    (hf : Cyan s p f) (hg : Cyan s q g) :
    Cyan s (p + q) (fun i => f i ⬝ᵥ g i) :=
  .sum fun _ _ => (hf.apply _).mul (hg.apply _)

theorem cyan_mv {l k : Type} [Fintype l] {M : ι → Matrix k l KC} {g : ι → l → KC}
    (h : Cyan s p M) (hg : Cyan s q g) :
    Cyan s (p + q) (fun i => M i *ᵥ g i) :=
  Cyan.pi_iff.mpr fun j => cyan_dot (Cyan.apply h j) hg

theorem cyan_inv {f : ι → KC}
    (hf : Cyan s 0 f) (e : ∀ i, ExactPrice 0 (f i)) :
    Cyan s 0 (fun i => (f i)⁻¹) :=
  (hf.inv_exact (fun i => (e i).low)).mono neg_zero.ge

theorem cyan_gauge {f : ι → KC}
    (hf : Cyan s p f) :
    Cyan s p (fun i => SW.Rosen.gauge (f i)) := by
  refine Cyan.pi_iff.mpr fun j => ?_
  fin_cases j
  · exact hf
  · exact Cyan.zero
  · exact Cyan.zero
  · exact Cyan.zero

end

variable [Request] [Design] [Forecast] {i : Issue}

def swatch (x : Screen i) : Solo.Swatch (Node i.menu) :=
  ⟨number, number_inj, max 0 x.p.s.h, le_max_left ..⟩

variable {x : Screen i}

def start (i : Issue) : Node i.menu := ⟨0, by unfold Spice.samples; omega⟩
def nextNode (i : Issue) : Node i.menu := ⟨1, by unfold Spice.samples; omega⟩

theorem node_start (i : Issue) : node (start i) = 1 := by simp [node_eq, start]
theorem node_step (i : Issue) : node (nextNode i) - node (start i) = 1 := by
  simp [node_eq, start, nextNode]

theorem cyan_affine {p : ℝ} {f : Node i.menu → K} {a b : K}
    (e : ∀ n, f n = a + node n * b) (hp : ∀ n, Price (p + (swatch x).δ) (f n)) :
    Cyan (swatch x) p f := by
  have hb := (hp (nextNode i)).sub (hp (start i))
  rw [e, e, add_sub_add_left_eq_sub, ← sub_mul, node_step, one_mul] at hb
  have ha := ((hp (start i)).sub hb).mono (le_add_of_nonneg_right (swatch x).nonneg)
  rw [e, node_start, one_mul, add_sub_cancel_right] at ha
  rw [funext e]
  exact .add (.const ha) ((Cyan.node.mul (.const hb)).mono (by linarith only))

variable [Pen.Press] [Flute]

theorem Fore.delta (c : Fore x) : (swatch x).δ = x.p.s.h :=
  max_eq_right (by price [c.chain])

namespace Take.Valid

variable {a : Take x} (v : a.Valid)
include v

theorem cyan_ref (j) : Cyan (swatch x) 0 (fun n => (a.band n).refHz j) := by
  simp only [a.map_ref, v.affine]
  refine Cyan.ofK (.add (.const (price_freq j))
    ((Cyan.node.mul (.const (v.slope_price j))).mono ?_))
  rw [v.c.delta]
  price [v.c.chain]

theorem cyan_ref_inv (j) : Cyan (swatch x) 0 (fun n => ((a.band n).refHz j)⁻¹) :=
  cyan_inv (v.cyan_ref j) (fun n => (a.g n).ref_price v.ink j)

theorem velocity (j) : Price 0 (KC.ofK ∘ speed x a.L j) := by
  rw [← v.vel (start i)]
  exact ((a.g (start i)).v_price v.ink j)

theorem cyan_vel (j) : Cyan (swatch x) 0 (fun n => (a.band n).v j) := by
  simp only [v.map_vel]
  exact .const (v.velocity j)

section

variable {z} (hz : z ∈ x.p.s.D)
include hz

theorem cyan_total (S) :
    Cyan (swatch x) 0 (fun n => (a.band n).total x.p.s S z) := by
  refine Cyan.sum fun j _ => ?_
  simp only [Solo.Band.mom, Scene.mom, v.map_vel, SW.Rosen.mom]
  refine ((v.cyan_ref j).smul (.const (p := 0) ?_)).mono (zero_add _).ge
  simpa only [SW.Rosen.mom, one_smul] using
    (v.c.reel.ready.basis.mom4 (.const _ fun _ => v.velocity j) .one).price trivial hz

theorem cyan_up (S) : Cyan (swatch x) 0
    (fun n => x.p.s.u z *ᵥ (a.band n).total x.p.s S z) :=
  (cyan_mv (.const (v.c.reel.ready.basis.metric4.price trivial hz))
    (v.cyan_total hz S)).mono (zero_add _).ge

variable {S : Finset Leg} (hs : Virtual S)
include hs

theorem cyan_iq : Cyan (swatch x) 0 (fun n => (a.band n).iq x.p.s S z) :=
  cyan_inv ((cyan_dot (v.cyan_total hz S) (v.cyan_up hz S)).mono (zero_add _).ge)
    (fun n => ((a.g n).divisor v.c.reel.ready x.h hs hz).1)

theorem cyan_slice : Cyan (swatch x) 0 (fun n => (a.band n).gauge S z) := by
  simp only [a.gauge _ hs.proper]
  cases e : exception S
  · refine cyan_gauge (cyan_inv ((v.cyan_total hz S).apply 0) fun n => ?_)
    exact ((a.g n).divisor v.c.reel.ready x.h hs hz).2 ((a.exc n hs.proper).trans e)
  · exact ((v.cyan_iq hz hs).smul (v.cyan_up hz S)).mono (zero_add _).ge

end

theorem map_detune (t n j) (z k) :
    (a.line t n).detune x.p.s (a.band n) j z k =
      ((a.hz n t j * Roll.ray (gram x z) (speed x a.L j) k : K) : KC) := by
  rw [Line.detune, a.map_hz, v.map_vel, Scene.mom, v.c.map_gram]
  exact congrFun (Ticket.momCast ..) k

variable {t : K} (ht : t ∈ Tape.window x.y.b)
include ht

theorem cyan_hz (j) : Cyan (swatch x) (x.p.s.N - x.p.s.p)
    (fun n => (a.line t n).hz j - (a.band n).refHz j) := by
  refine (Cyan.const ((v.line ht (start i)).pitch.hz_sub j)).congr fun n => ?_
  rw [a.map_hz, a.map_hz, a.map_ref, a.map_ref, ← KC.ofK_sub, ← KC.ofK_sub,
    v.hz_const (start i) n]

variable {z : K4} (hz : z ∈ x.p.s.D)

include hz in
theorem cyan_detune (j) : Cyan (swatch x) (2 * x.p.s.N)
    (fun n => (a.line t n).k j z - (a.line t n).detune x.p.s (a.band n) j z) := by
  refine Cyan.pi_iff.mpr fun k => ?_
  simp only [Pi.sub_apply, a.map_k, v.map_detune, ← KC.ofK_sub]
  let q := Roll.ray (gram x z) (speed x a.L j) k
  obtain ⟨u, b, e⟩ := v.c.reel.script.family _ j 1 (x.p.reel.code t) _
    (v.c.reel.lit hz) a.L
  obtain ⟨r, s, f⟩ := v.c.well.marks.family_weight x.h j 1 (x.p.reel.code t) a.L
  refine Cyan.ofK (cyan_affine (a := u k - r * q) (b := b k - s * q) ?_ ?_)
  · intro n
    rw [node_eq]
    have nib : a.nib n t j z k = u k + (n.val + 1 : K) * b k :=
      congrFun (e n (fun i => a.w i == 1)) k
    have hz' : a.hz n t j = r + (n.val + 1 : K) * s :=
      f n (fun i => a.w i == 1)
    rw [nib, hz', add_mul r, add_sub_add_comm, mul_assoc, ← mul_sub]
  · intro n
    exact (v.nib_diff ht hz n j k).mono (by rw [v.c.delta]; price [v.c.chain])

omit ht in
include hz in
theorem cyan_payment : Cyan (swatch x) 0 (fun n => (a.line t n).payment z) := by
  have e n : (a.line t n).payment z = KC.phase (x.p.reel.chord (a.g n) t z) :=
    x.p.reel.payment _ _ v.ink.balanced (v.c.reel.here hz)
  have f n : x.p.reel.chord (a.g n) t z = x.p.reel.chord (a.g (start i)) t z :=
    congrArg (contract (x.y.b.packet x.h (x.p.a z)).2.2) (v.money n (start i) _)
  refine (Cyan.const (ExactPrice.phase (x.p.reel.chord (a.g (start i)) t z)).price).congr ?_
  intro n
  rw [e, f n]

theorem inked : Inked (swatch x) x.p.s a.band (a.line t) := by
  have g : -x.p.s.g ≤ 0 := neg_nonpos.mpr v.c.scene.tariff.g_pos.le
  exact {
    good := v.line ht
    v j := (v.cyan_vel j).mono g
    refHz j := (v.cyan_ref j).mono g
    refHz_inv j := (v.cyan_ref_inv j).mono g
    gauge _ _ h e := (v.cyan_slice e h).mono g
    iq _ _ h e := (v.cyan_iq e h).mono g
    hz := v.cyan_hz ht
    tune _ := Cyan.zero.congr fun _ => (sub_self _).symm
    tune_inv j := (v.cyan_ref_inv j).mono g
    detune j _ e := v.cyan_detune ht e j
    payment _ e := v.cyan_payment e
    input j _ e := (Cyan.const ((v.line ht (start i)).input j e)).congr (fun _ => rfl)
  }

theorem staged [Pen.Press.Rank] :
    Pole.Staged (swatch x) x.p.s a.d left (a.cue t) where
  slit := v.c.good v.h.point
  good := v.good ht
  ink := v.inked ht
  width := by
    rw [v.c.delta]
    change 1000 * x.p.s.w ≤ _
    price [v.c.chain]

end Take.Valid

end

section

open ZoomCalc Head E.Ark
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {i : Issue} [Pen.Press] [Flute]

variable {x : Screen i}

/-! ## Budget for clearing moments -/

def rewardFee (i : Issue) := pay i.y

def stopGain (x : Screen i) := (swatch x).δ * Spice.degree i.menu

namespace Fore

variable (c : Fore x)
include c

theorem budget :
    depth x ≤ rewardFee i ∧ 10 ^ 90 * rewardFee i ≤ stopGain x := by
  rw [depth_eq, rewardFee, stopGain, c.delta, c.tariff]
  simp only [Lyre.tariff]
  constructor <;> eprice [i.y.pos]

theorem stop_pays (z) : 4 * (slit x z).fee ≤ stopGain x := by
  simp only [Pole.Slit.fee, slit]
  price [c.budget, c.chain]

/-! ## Undo boost -/

theorem valid {z} (hz : z ∈ x.p.s.D) : (x.p.boost z).Valid where
  ne := mul_ne_zero c.alpha.ne_zero (c.bright.kit_unit.symm ▸ c.U_ne)
  det := (c.jac hz).ne_zero

theorem boost_j {z} (hz : z ∈ x.p.s.D) : Price (-x.p.s.g) (x.p.boost z).j := by
  have e : Price 0 (stretch x.y.b.alpha) := by
    unfold stretch
    have e : Price 0 (![x.y.b.alpha ^ 2, x.y.b.alpha, x.y.b.alpha, 1] : K4) := by
      zprice [c.alpha, c.chain]
    intro j k
    rw [Matrix.diagonal_apply]
    split
    · exact e _
    · exact .zero
  have p := (c.J_price hz).matMul e
  rw [add_zero] at p
  exact fun j k => (p j k).ofK

theorem unboost {z} (hz : z ∈ x.p.s.D) {T}
    (h : Price (500 * rewardFee i) ((x.p.boost z).charge T)) :
    Price (200 * rewardFee i) T := by
  have j := c.boost_j hz
  have det : Low (4 * depth x + x.p.s.g) (x.p.boost z).fee := (c.jac hz).abs.ofK
  rw [← (c.valid hz).refund_charge T, Boost.Frame.refund_apply]
  zprice [j, h, det, c.budget, c.chain]

end Fore

/-! ## Playback of a cleared row -/

abbrev mask (x : Screen i) := boxZ (-(Tape.rad x.y.b)) (Tape.rad x.y.b)

namespace Take

variable (a : Take x)

/-- Integrand in the billing formula. -/
def bill (n) (t) := (a.line t n).payment a.z * ∏ j, a.seed n t j

/-- Integrand of the energy. -/
def joule (n) (t) := (x.p.s.n ^ 2)⁻¹ • (a.line t n).F x.p.s Finset.univ a.z

/-- Boosted probe. -/
def ray (X) := cov x a.z a.u X

def front (X n t) := Pole.quad ((a.line t n).up Finset.univ a.z) (a.ray X)

abbrev Nodes (i : Issue) := Node i.menu

namespace Valid

variable {a} (v : a.Valid)
include v

theorem set : (mask x).set = Tape.window x.y.b := (v.lane (start i)).box_set

theorem average [IntegrationTheory] [GenericTheory]
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {p} {f : K → A}
    (hf : LiftsOn f (Tape.window x.y.b))
    (hp : ∀ t ∈ Tape.window x.y.b, Price p (f t)) :
    Price p (integralZ (mask x) f) := by
  have cheap := (Tape.rad_price v.c.register).price
  have mass : Price 0 (mask x).mass := by
    rw [boxZ_mass_k]
    exact cheap.sub cheap.neg
  rw [← v.set] at hf hp
  simpa only [zero_add] using price_integralZ_finite mass hf hp

theorem in_strip (n) :
    Set.MapsTo (fun t => (t, a.z)) (Tape.window x.y.b) ((a.lane n).strip x.p.s) :=
  fun _ ht => ⟨ht, v.h.point⟩

theorem seed_lifts (n j) : LiftsOn (fun t => a.seed n t j) (Tape.window x.y.b) := by
  have e := ((v.lane n).input j).comp (.pair .id (.const _)) (v.in_strip n)
  change LiftsOn (fun t => (a.line t n).input j a.z) _ at e
  simpa only [a.input, Pi.single_eq_same] using e.apply (a.w j)

omit v [Request] [Design] [Forecast] [Pen.Press] [Flute] in
theorem prod_lifts {U : Set K} {f : K → Leg → KC}
    (h : ∀ j, LiftsOn (fun t => f t j) U) (S : Finset Leg) :
    LiftsOn (fun t => ∏ j ∈ S, f t j) U := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | @insert j _ hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j).mul ih

theorem bill_lifts (n) : LiftsOn (a.bill n) (Tape.window x.y.b) := by
  unfold bill Solo.Line.payment Solo.Line.phase
  refine LiftsOn.mul (prod_lifts ?_ _) (prod_lifts (v.seed_lifts n) _)
  intro j
  have e := ((v.lane n).theta j).comp (.pair .id (.const _)) (v.in_strip n)
  exact e

variable [Solo.Theory]

theorem joule_lifts (n) : LiftsOn (a.joule n) (Tape.window x.y.b) := by
  have e := ((Solo.Theory.lane (v.lane n)).F Finset.univ).comp
    (.pair .id (.const _)) (v.in_strip n)
  exact .smul (.const _) e

theorem regularity {t} (ht : t ∈ Tape.window x.y.b) :
    Solo.Regular (swatch x) x.p.s (a.line t) :=
  Solo.Theory.regular (v.inked ht)

theorem cyan_joule {t} (ht : t ∈ Tape.window x.y.b) :
    Solo.Cyan (swatch x) (-x.p.s.N - 10 ^ 60 * x.p.s.p) (fun n => a.joule n t) := by
  refine ((v.cyan_payment v.h.point (t := t)).smul ((v.regularity ht).top v.h.point)).mono
    (zero_add _).ge |>.congr ?_
  intro n
  rw [joule, ← (v.line ht n).factor_f v.h.point, smul_smul,
    mul_comm _ (x.p.s.n ^ 2), inv_mul_cancel_left₀ (pow_ne_zero _ v.c.scene.n.ne_zero)]
  simp [Solo.Line.payment, Solo.Line.factor, Solo.Scene.enh]

variable {w : Nodes i → K} (clear : Clear w)
include clear

theorem price_joule {t} (ht : t ∈ Tape.window x.y.b) :
    Price (1000 * rewardFee i) (∑ n, w n • a.joule n t) := by
  refine ((v.cyan_joule ht).test _ clear.price clear.moment).mono ?_
  rw [← stopGain]
  price [v.c.chain, v.c.budget]

section

variable [IntegrationTheory] [GenericTheory]

theorem mean :
    Price (1000 * rewardFee i) (∑ n, w n • (a.lane n).mean x.p.s a.z) := by
  have e := v.average (.sum fun n _ => .smul (.const _) (v.joule_lifts n))
    (fun _ => v.price_joule clear)
  rw [integralZ_sum] at e
  simp only [integralZ_smul] at e
  exact e

theorem energy {E : Nodes i → KM}
    (h : ∀ n, (x.p.boost a.z).charge (E n) =
      ((x.y.b.tau : KC) * x.p.s.n ^ 2) • (a.lane n).mean x.p.s a.z) :
    Price (200 * pay i.y) (∑ n, w n • E n) := by
  apply v.c.unboost v.h.point
  rw [map_sum]
  simp_rw [LinearMap.map_smul_of_tower, h, smul_comm _ ((x.y.b.tau : KC) * x.p.s.n ^ 2)]
  rw [← Finset.smul_sum]
  exact ((v.c.tau.ofK.price.mul (v.c.scene.n.price.pow 2)).smul (v.mean clear)).mono
    (by push_cast; price [v.c.chain, v.c.budget])

end

theorem price_front {t} (ht : t ∈ Tape.window x.y.b)
    {X} (hx : X ∈ disc 0 0) :
    Price (x.p.s.h / 16) (∑ n, w n • a.front X n t) := by
  have hr : Solo.Cyan (swatch x) (-4 * x.p.s.w) (fun _ => Pole.vu (a.ray X)) :=
    .const fun j => ((v.c.cov_price v.h hx).1 j).ofK
  refine ((cyan_dot hr (cyan_mv ((v.regularity ht).up_top v.h.point) hr)).test
    _ clear.price clear.moment).mono ?_
  rw [← stopGain]
  price [v.c.chain, v.c.budget]

end Valid

/-- Optical playback of a node at a time. -/
def Record (X : Pair) (n : Nodes i) (t : K) (f : KC) : Prop :=
  ∃ raw : Pole.Raw Leg,
    raw.Tunes a.d (a.ray X) x.p.plate (a.line t n) 1 ∧
    f = a.front X n t + x.p.plate.scale * raw.gain (x.p.phase a.d (a.ray X))

def role (X t n) := (a.cue t n).leading x.p.s a.d left (a.ray X)

namespace Valid

variable {a} (v : a.Valid)
include v

/-- At each time in playback: response after clearing node moments.
This is where we use the pole theorem. -/
theorem role_error [Pen.Press.Rank] [Pole.Theory] [Solo.Theory]
    {w : Nodes i → K} (clear : Clear w)
    {X} (hx : X ∈ disc 0 0) {t} (ht : t ∈ Tape.window x.y.b)
    {f : Nodes i → KC} (h : ∀ n, a.Record X n t (f n)) :
    Price (x.p.s.h / 16)
      (a.d.q ^ 2 * (∑ n, w n • f n) - ∑ n, w n • a.role X t n) := by
  have hu : a.d.Spot (a.ray X) := v.c.spot v.h hx
  obtain ⟨W, V, out⟩ := Pole.Theory.expansion (v.staged ht)
  have e (n) : f n = a.front X n t + W n (a.ray X) := by
    obtain ⟨r, hr, eq⟩ := h n
    have p := (out.output n).exact hu hr
    rw [eq, Podium.phase, p]
    simp
  simp_rw [e, smul_add, Finset.sum_add_distrib]
  rw [mul_add, add_sub_assoc]
  refine Price.add ?_ ((out.test _ (v.c.stop_pays _) clear.price clear.moment
    hu.toThick).mono (zero_add _).ge)
  exact ((v.c.q.ofK.price.pow 2).mul (v.price_front clear ht hx)).mono
    (by push_cast; price [v.c.chain])

end Valid

/-- Expected leading payout. -/
def award (X n) := leading x a.z a.u X a.L n a.w

namespace Valid

variable {a} (v : a.Valid)
include v

theorem inc {X} (hx : X ∈ disc 0 0) (n : Nodes i) :
    a.d.inc (node n) (KC.ofK ∘ drift x a.L) (a.ray X) =
      ((node n + drift x a.L ⬝ᵥ incline x a.z a.u X : K) : KC) := by
  simp only [Pole.Slit.inc, d, ray, dotProduct, Function.comp_apply, v.c.Z v.h hx,
    KC.ofK_add, KC.ofK_sum, KC.ofK_mul]

theorem ratio {X} (hx : X ∈ disc 0 0) (n) :
    Pole.Slit.rho (a.ray X) ^ 2 *
      ((a.d.inc (node n) (KC.ofK ∘ drift x a.L) (a.ray X))⁻¹) ^ 2 =
    (i.ann.pocketUnit : KC) ^ 2 * shape x a.z a.u X a.L n := by
  rw [v.inc hx, ray, v.c.rho v.h, ← level, shape, Cameo.kernel]
  rw [KC.ofK_mul, mul_pow, mul_assoc, KC.ofK_mul, KC.ofK_pow, KC.ofK_pow, KC.ofK_inv]

variable [Tree.Theory]

/-- Row cast. -/
theorem loaded (n) :
    Pole.Wy left (x.p.s.Γ a.z) (x.p.s.G a.z) (x.p.s.pol a.z) (a.band n).v
      (KC.ofK ∘ freq) (KC.ofK ∘ drift x a.L) a.w = wy x a.z a.L a.w := by
  rw [v.c.map_gamma, v.c.map_gram, v.c.pol_eq, v.map_vel]
  change _ = algebraMap K KC _
  rw [wy]
  unfold Pole.Wy
  rw [map_mul, map_mul, map_div₀, map_ofNat, Gen.Functor.map_stretch,
    Gen.Functor.map_opticRow _ _ _ _ _ _ _ _ (by rw [card_left]; decide),
    Gen.Functor.map_opticRow _ _ _ _ _ _ _ _ (by rw [card_right]; decide)]
  rfl

theorem coef (n t) :
    (a.cue t n).coef x.p.s a.d left =
      a.bill n t * (x.p.s.amp a.z ^ 24 * wy x a.z a.L a.w) := by
  rw [Pole.Cue.coef, bill, ← v.loaded n]
  rw [mul_right_comm _ (_ ^ 24), mul_assoc]
  rfl

theorem role_eq {X} (hx : X ∈ disc 0 0) (n t) :
    a.role X t n =
      (i.ann.pocketUnit : KC) ^ 2 * (a.bill n t * a.award X n) := by
  rw [role, Pole.Cue.leading, v.coef, award, leading]
  simp only [cue]
  rw [v.ratio hx, mul_left_comm, mul_assoc]

end Valid

end Take

def exchange (x : Screen i) := (i.ann.pocketUnit ^ 2)⁻¹ * x.y.b.q ^ 2

namespace Take.Valid

variable {a : Take x} (v : a.Valid)
include v

theorem U_ne : (i.ann.pocketUnit : KC) ^ 2 ≠ 0 :=
  pow_ne_zero _ v.c.U_low.ofK.ne_zero

theorem scale (r H : KC) (h : x.p.plate.scale * H = (x.y.b.tau : KC) * r) :
    fee i • factor i.roll • H = exchange x • r := by
  have e : fee i * factor i.roll =
      exchange x * x.y.b.tau⁻¹ * unit x.y ^ 2 := by
    rw [← v.c.b, fee, factor, exchange, unit, v.c.bright.kit_unit, ← v.c.pitch_eq, Roll.q]
    field_simp [v.c.pitch.ne_zero, v.c.U_ne]
  rw [smul_smul, e, KC.smul_def, KC.ofK_mul, KC.ofK_pow, mul_assoc]
  change _ * (x.p.plate.scale * H) = _
  rw [h, KC.ofK_mul, KC.ofK_inv, mul_assoc, inv_mul_cancel_left₀ v.c.tau.ofK.ne_zero]
  rw [KC.smul_def]

variable [Pen.Press.Rank] [Pole.Theory] [Solo.Theory]
    [Tree.Theory] {w : Nodes i → K} (clear : Clear w) {X : Pair}
include clear

theorem cash (hx : X ∈ disc 0 0) {t} (ht : t ∈ Tape.window x.y.b)
    {f : Nodes i → KC} (h : ∀ n, a.Record X n t (f n)) :
    Price (clarity i) (exchange x • (∑ n, w n • f n) -
      ∑ n, w n • (a.bill n t * a.award X n)) := by
  let k := (i.ann.pocketUnit : KC) ^ 2
  have hk : Price (-(2 * x.p.s.g)) k⁻¹ := by
    unfold k
    zprice [v.c.U_low]
  have p := (hk.mul (v.role_error clear hx ht h)).mono
    (show clarity i ≤ _ by price [v.c.chain, clarity_tip i])
  rw [mul_sub, ← mul_assoc] at p
  conv at p => arg 2; rhs; rw [Finset.mul_sum]
  dsimp only [k] at p
  simp only [mul_smul_comm, v.role_eq hx, inv_mul_cancel_left₀ v.U_ne] at p
  rw [KC.smul_def, exchange, KC.ofK_mul, KC.ofK_inv, KC.ofK_pow, KC.ofK_pow]
  exact p

variable [IntegrationTheory] [GenericTheory]

theorem optic (hx : X ∈ disc 0 0) {H : Nodes i → KC}
    (h : ∀ n, x.p.Outlook i.post (a.g n) a.J (a.Y n) a.d (a.ray X) (H n)) :
    Price (clarity i) (fee i • factor i.roll • (∑ n, w n • H n) -
      ∑ n, w n • (billing x a.z (a.g n) a.J * a.award X n)) := by
  choose f lift eq record using h
  have e := v.average (f := fun t => exchange x • (∑ n, w n • f n t) -
      ∑ n, w n • (a.bill n t * a.award X n))
    (.sub (.smul (.const _) (.sum fun n _ => .smul (.const _) (lift n)))
      (.sum fun n _ => .smul (.const _) (.mul (v.bill_lifts n) (.const _))))
    (fun t ht => v.cash clear hx ht (f := fun n => f n t) fun n => record n t ht)
  have p n : exchange x • integralZ (mask x) (f n) = fee i • factor i.roll • H n :=
    (v.scale _ _ (eq n)).symm
  have q n : integralZ (mask x) (fun t => a.bill n t * a.award X n) =
      billing x a.z (a.g n) a.J * a.award X n :=
    (map_integralZ (mask x) (a.bill n) (LinearMap.mulRight K (a.award X n))).symm
  simp only [integralZ_sub, integralZ_sum, integralZ_smul, q] at e
  simp_rw [Finset.smul_sum, smul_comm (exchange x), p] at e
  simp_rw [Finset.smul_sum, smul_comm (factor i.roll), smul_comm (fee i) (w _)]
  exact e

/-- One stripe/polarization cleared. -/
theorem ticketed {r : Nodes i → Run}
    (obs : ∀ n, (r n).Witness x a.z a.u (a.g n) a.J (a.Y n)) :
    Ticketed x a.z a.u a.L a.w r a.J w where
  energy := v.energy clear fun n => (obs n).oE
  optic {X} hx := by
    have hm : X ∈ disc 0 0 := by rw [mem_disc, sub_zero]; exact hx.high (step_pos i.y)
    exact v.optic clear hm (H := fun n => (r n).H (probe i a.u X))
      fun n => (obs n).oH a.d rfl rfl rfl (v.c.good v.h.point).boost _
        (plain v.h.setting hm) (admitted v.h.setting hx)

end Take.Valid

end

/-! ## Conclusion -/

public section

section

open ZoomCalc Head E.Ark

variable [Request] [Design] [Forecast] [Pen.Press] [Flute]

theorem make [Geo.Camera] [Heads]
    [Dict.SynthTheory] [Pen.Press.Rank] [Pole.Theory] [Solo.Theory] [Tree.Theory]
    [Cameo.KnotTheory] [ArcTheory] [RootTheorem] [IntegrationTheory] [GenericTheory] :
    Theory where
  works i := works_of_award i <| by
    intro x z u r R J hs a ha
    have c := Fore.of_bright hs.focus.bright
    refine c.award hs ha fun L w => ?_
    choose Y h using fun n => hs.seen L n w
    let t : Take x := ⟨z, u, L, w, J L w, Y⟩
    have v : t.Valid := ⟨c, hs.focus, fun n => (h n).proj⟩
    exact v.ticketed (ha L) h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Keyway.Ruby.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby
