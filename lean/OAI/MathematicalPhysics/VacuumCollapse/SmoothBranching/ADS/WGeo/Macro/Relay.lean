module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Lyap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroDash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Relay to the Robinson field

We give criteria on model Hamiltonians to obtain a common weight for
all matching real (ultra) geodesic motions. The small parameter and
costs are those of a `Block`; `Performer` and `LeanWidth` are hypotheses;
`Promise` and the theorem `perform` give the output.

A mere identification of Hamiltonian values in the Robinson field
triggers a relay:
* `LensRead`. Moderate real motions with coarse Lipschitz control
  give the directional derivatives of the model automatically; one can
  read the real velocities from them.
* `Coverage`. Inner and outer estimates in K. Clearance and the existence
  of directional derivatives are granted here. We give local Lipschitz
  criteria at the end of the file (`Scenes`).
* Comparing to `DashTheory`, shadows and escape give the near/far
  conditions for the real weight.
* At the pole itself (`LensRead.north`) we keep exact readings.

Part of ADS blue-shift control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Ultra.Grow

section
open scoped FilterAll

open Set Filter
open scoped ContDiff Matrix Topology

open Ultra ZoomCalc
open scoped FastInstances FastInstances.Normed

abbrev Blade [Zoom] := Fin 3 → K
abbrev Deck [Zoom] := Blade × Blade

section Reading

open Ray

variable [Zoom]

/-- A match to the chamber in K, requiring only value readings on
ordinary-sized physical charts. `P` is a rough cost. -/
structure LensRead (b : Bool) (u : Hy ℝ) (f : Hy (Strip → ℝ))
    (V : Hy (Point → Space)) (L : Hy ℝ) (F : Deck → K) (P : ℝ) : Prop where
  motor : Motor b u f V L
  bound : L ≲[thin] stepR (-P)
  listen {z : Hy Strip} {x : Deck} (hz : Wide u z) (hx : Reads x z) :
    Reads (F x) (f z)

def X (F : Deck → K) (x : Deck) : Blade :=
  fun i => difZ F x (Pi.single i 1, 0)
def Pj (F : Deck → K) (x : Deck) : Blade :=
  fun i => difZ F x (0, Pi.single i 1)

variable {b : Bool} {u : Hy ℝ} {f : Hy (Strip → ℝ)}
    {flowV : Hy (Point → Space)} {L : Hy ℝ} {F : Deck → K} {P : ℝ}
    {z v : Hy Strip} {x w : Deck}

lemma reads_single (i : Fin 3) :
    Reads (Pi.single i 1 : Blade) (Pi.single i 1) := by
  intro j
  by_cases e : j = i
  · subst j
    change Reads _ ((Pi.single i 1 : V 3) i)
    simp only [Pi.single_eq_same]
    exact Reads.one
  · change Reads _ ((Pi.single i 1 : V 3) j)
    simp only [Pi.single_eq_of_ne e]
    exact Reads.zero

lemma price_single (i : Fin 3) : Price 0 (Pi.single i 1 : Blade) := by
  intro j
  by_cases he : j = i
  · subst j
    simpa only [Pi.single_eq_same] using (Price.one (A := K))
  · simp only [Pi.single_eq_of_ne he]
    exact Price.zero

namespace LensRead

variable (h : LensRead b u f flowV L F P)
include h

lemma moderate_der (hz : Wide u z) (hv : ‖v‖ ≲ 1) :
    ∃ j : K, Reads j (fderiv ℝ f z v) := by
  refine Moderate.exists_value (Moderate.of_thin (p := -P) ?_)
  vgrow [h.motor.der_bd hz, h.bound, hv]

lemma chord_aux (hz : Wide u z) (hx : Reads x z) (hw : Reads w v) (hv : ‖v‖ ≲ 1)
    {j : K} (hj : Reads j (fderiv ℝ f z v))
    {r : ℝ} (hr : 0 < r) {t : K} (ht : Price r t) (nt : t ≠ 0) :
    Price (r - P) (t⁻¹ • (F (x + t • w) - F x) - j) := by
  obtain ⟨a, ha⟩ := exists_reads t
  have sm : a ≺ 1 := by
    have e : a ≺[thin] 1 := by simpa only [stepR_zero] using ha.high_iff.mp (ht.high hr)
    ugrow [e]
  have dm : ‖z + a • v - z‖ ≺ 1 := by simp_rw [add_sub_cancel_left]; vgrow [sm, hv]
  have d := h.listen (hz.nearby h.motor.u_bd dm) (hx.add (ha.smul hw))
  refine (((ha.inv nt).smul (d.sub (h.listen hz hx))).sub hj).price_iff.mpr ?_
  have e := h.motor.taylor hz dm
  simp_rw [add_sub_cancel_left, map_smul] at e
  have eq : Ev (a⁻¹ • (f (z + a • v) - f z) - fderiv ℝ f z v =
      a⁻¹ • (f (z + a • v) - f z - a • fderiv ℝ f z v)) := by
    filter_upwards [show Ev (a ≠ 0) from ev_not.mpr (fun he => nt (ha.eq .zero he))] with _ hne
    rw [smul_sub _ _ (a • _), inv_smul_smul₀ hne]
  simp_rw [sub_eq_add_neg r, stepR_add]
  vgrow [eq, e, hv, ha.price_iff.mp ht, h.bound]

lemma derivative (hz : Wide u z) (hx : Reads x z) (hw : Reads w v) (hv : ‖v‖ ≲ 1) :
    Reads (difZ F x w) (fderiv ℝ f z v) ∧ HasDifZ F x w (difZ F x w) := by
  obtain ⟨j, hj⟩ := h.moderate_der hz hv
  have hd : HasDifZ F x w j := by
    intro p
    obtain ⟨r, hr⟩ := exists_gt (max 0 (p+P))
    obtain ⟨hp, he⟩ := max_lt_iff.mp hr
    exact ⟨r, fun t ht nt =>
      (h.chord_aux hz hx hw hv hj hp ht nt).mono (by linarith)⟩
  rw [hd.difZ]
  exact ⟨hj, hd⟩

lemma der_x (hz : Wide u z) (hx : Reads x z) (i : Fin 3) :
    Reads (X F x i) (gx f z i) ∧ HasDifZ F x (Pi.single i 1, 0) (X F x i) :=
  h.derivative hz hx ((reads_single _).pair .zero) (by ugrow [])

lemma der_p (hz : Wide u z) (hx : Reads x z) (i : Fin 3) :
    Reads (Pj F x i) (gp f z i) ∧ HasDifZ F x (0, Pi.single i 1) (Pj F x i) :=
  h.derivative hz hx (Reads.zero.pair (reads_single _)) (by ugrow [])

lemma read_x (hz : Wide u z) (hx : Reads x z) :
    Reads (X F x) (gx f z) :=
  fun i => (h.der_x hz hx i).1

lemma read_p (hz : Wide u z) (hx : Reads x z) :
    Reads (Pj F x) (gp f z) :=
  fun i => (h.der_p hz hx i).1

lemma interp {p : Blade} (hz : Wide u z) (hx : Reads ((0 : Blade), p) z)
    (hp : Price 0 p) {a r e : ℝ} (pr : 0 < r) (h₁ : e ≤ a-r) (h₂ : e ≤ r-P)
    (small : ∀ q, Price 0 q → Price a (F (0, q))) :
    Price e (Pj F (0, p)) := by
  intro i
  let w := (Pi.single i 1 : Blade)
  have pm := ExactPrice.mon r
  have delta := h.chord_aux hz hx (Reads.zero.pair (reads_single i))
    (by ugrow []) (h.der_p hz hx i).1 pr pm.price pm.ne_zero
  have pw : Price 0 w := price_single _
  have pa := small (p + mon r • w)
    (hp.add ((pm.price.smul pw).mono (by linarith)))
  have s := (pm.inv.price.smul (pa.sub (small p hp))).mono (show e ≤ -r + a by linarith)
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] at delta
  simpa only [w, sub_sub_cancel] using s.sub (delta.mono h₂)

end LensRead

structure Proper (F : Deck → K) (x : Deck) : Prop where
  dx (i : Fin 3) : HasDifZ F x (Pi.single i 1, 0) (X F x i)
  dp (i : Fin 3) : HasDifZ F x (0, Pi.single i 1) (Pj F x i)

lemma LensRead.proper (h : LensRead b u f flowV L F P) (hz : Wide u z) (hx : Reads x z) :
    Proper F x :=
  ⟨fun i => (h.der_x hz hx i).2, fun i => (h.der_p hz hx i).2⟩
end Reading

open Wave Ray
variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Tests in the Robinson field. `k` is K-width. We allow use of existence of
the directional derivatives, and the sensor bound (clearance).
The inner tests only extend to a region much smaller than a hemisphere.
-/
structure Edge (k : K) (φ : Word) (F : Deck → K) (x : Deck) : Prop where
  slow : High 0 (k • Pj F x)
  outer : ¬Price (-c 68) x.1 → High 0 (X F x)
  value : Price (-c 68) x.1 → High 0 (F x - Dash.f φ x)
  dx : Price (-c 68) x.1 → High 0 (X F x - Dash.fx φ x)
  dp : Price (-c 68) x.1 → High 0 (Pj F x - Dash.fp φ x)

def Coverage (k : K) (φ : Word) (F : Deck → K) : Prop :=
  ∀ x : Deck, krad x.2 = 1 → Price 0 (k • x.1) → Proper F x → Proper F (0, x.2) →
    High 0 (F (0, x.2)) → High 0 (Pj F (0, x.2)) →
    Edge k φ F x

structure Covered (u : Hy ℝ) (k : K) (f : Hy (Strip → ℝ)) where
  F : Deck → K
  φ : Word
  b : Bool
  vel : Hy (Point → Space)
  L : Hy ℝ
  P : ℝ
  read : LensRead b u f vel L F P
  cov : Coverage k φ F
  clear (z : Hy Strip) (p : Blade) (hz : Wide u z)
      (hp : Reads ((0 : Blade), p) z) :
    High 0 (F (0, p)) ∧ High 0 (Pj F (0, p))

variable {u : Hy ℝ} {k : K} {z : Hy Strip} {f : Hy (Strip → ℝ)}
    {x : Deck} {Z : Strip}

/-- Width is positive and much smaller than the inner cutoff scale. -/
structure Thin (u : Hy ℝ) (k : K) : Prop where
  read : Reads k u
  pos : 0 < k
  small : High (c 68) k

omit [Book] [Loom] [Prime] in
lemma Thin.tiny (t : Thin u k) : u ≺ 1 :=
  near_zero_iff.mp (((t.small.mono (by positivity : (0:ℝ) ≤ c 68)).shadows).tendsto t.read)

/-- Couple to chart coordinates in K at a test. -/
structure Probe (u : Hy ℝ) (z : Hy Strip) (x : Deck) : Prop where
  test : Test z
  wide : Wide u z
  read : Reads x z

section
omit [Book] [Loom] [Prime]

lemma Probe.norm (j : Probe u z x) : krad x.2 = 1 :=
  j.read.snd.krad.eq .one j.test

lemma probe_exists (t : Thin u k) (hz : Test z) (hc : ‖cell u z‖ ≲ 1) :
    ∃ x, Probe u z x := by
  have hm := (t.read.inv t.pos.ne').moderate.bound
  have hp : Ev (u ≠ 0) := ev_not.mpr fun he => t.pos.ne' (t.read.eq .zero he)
  have hd : Moderate ‖z.1‖ := by
    unfold cell at hc
    unfold Moderate
    vgrow [hm, hp, hc]
  obtain ⟨y, hy⟩ : ∃ y : Blade, Reads y z.1 := hd.exists_norm_value
  have hs : Moderate ‖z.2‖ := by unfold Moderate; ugrow [hz.bd]
  obtain ⟨p, hr⟩ : ∃ p : Blade, Reads p z.2 := hs.exists_norm_value
  exact ⟨(y, p), hz, ⟨hc, by ugrow [show Ev (rad z.2 = 1) from hz]⟩,
    hy.pair hr⟩

lemma Probe.span (j : Probe u z x) (t : Thin u k) : Price 0 (k • x.1) := by
  apply (t.read.smul j.read.fst).price_norm_iff.mpr
  have hc := j.wide.cell_bd
  unfold cell at hc
  simp only [stepR_zero]
  vgrow [hc]

lemma Probe.axis (j : Probe u z x) : Probe u (0, z.2) (0, x.2) :=
  ⟨j.test, ⟨by simp only [cell, smul_zero]; vgrow [], j.wide.scale⟩, Reads.zero.pair j.read.snd⟩

lemma Probe.inner (j : Probe u z x) (hf : Flo z Z) : Price (-c 68) x.1 :=
  (j.read.fst.shadows hf.fst).price.mono (neg_nonpos.mpr (by positivity))

lemma Probe.unlimited (j : Probe u z x) (hy : 1 ≺ rad z.1) : ¬Limited x.1 := by
  rintro ⟨a, ha⟩
  exact hy ((Flo.rad (ha j.read.fst)).mag)

lemma cross_shadows {x y : Blade} {a b : V 3} (hx : Shadows x a) (hy : Shadows y b) :
    Shadows (cross3 x y) (cross3 a b) :=
  ((Reads.rep x).cross3 (Reads.rep y)).shadows
    (Flo.cross (hx (.rep x)) (hy (.rep y)))

lemma cross_zero {x y : Blade} {a : V 3} (hx : Shadows x a) (hy : Shadows y 0) :
    Shadows (cross3 x y) 0 := by
  have h := cross_shadows hx hy
  have e : cross3 a 0 = 0 := by simpa using cross3_smul a a 0
  rwa [e] at h

end

variable {G : Strip → ℝ} {R : ℝ}

namespace Covered

variable (h : Covered u k f)
include h

lemma edge (t : Thin u k) (j : Probe u z x) : Edge k h.φ h.F x :=
  let i := j.axis
  let high := h.clear _ _ i.wide i.read
  h.cov x j.norm (j.span t) (h.read.proper j.wide j.read)
    (h.read.proper i.wide i.read) high.1 high.2

lemma axial (t : Thin u k) (g : Dash.Test R G) (hz : Test z) (hy : rad z.1 ≲ 1) :
    fderiv ℝ flux z (run f z) ≺ 1 := by
  obtain ⟨Z, hz'⟩ := hz.exists_flo hy
  obtain ⟨x, j⟩ := probe_exists t hz (hz'.cell_zero t.tiny).bd
  have i := j.inner hz'
  have sx := j.read.fst.shadows hz'.fst
  have sp := j.read.snd.shadows hz'.snd
  have e := h.edge t j
  have hd := ((cross_zero sx (e.dx i).shadows).apply 2).add
    ((cross_zero sp (e.dp i).shadows).apply 2)
  have ha := g.axial j.norm i sx.limited h.φ
  have hc : Shadows (cross3 x.1 (X h.F x) 2 + cross3 x.2 (Pj h.F x) 2) 0 := by
    have sum := hd.add ha
    have cadd (x y z : Blade) :
        cross3 x (y - z) 2 + cross3 x z 2 = cross3 x y 2 := by
      change x 0 * (y 1-z 1) - x 1 * (y 0-z 0) + (x 0*z 1-x 1*z 0) =
        x 0*y 1-x 1*y 0
      ring
    rw [Prod.mk.eta, add_add_add_comm, cadd, cadd] at sum
    simpa only [Pi.zero_apply, add_zero] using sum
  refine near_zero_iff.mp (hc ?_)
  have dx := j.read.fst.cross3 (h.read.read_x j.wide j.read)
  have dp := j.read.snd.cross3 (h.read.read_p j.wide j.read)
  refine ((dx.apply 2).add (dp.apply 2)).congr (.of_forall ?_)
  intro
  rw [(tan_flux z (run f z)).eq, run, cross3_swap _ z.2, cross3_neg, neg_neg, add_comm]

lemma far (t : Thin u k) (g : Dash.Test R G) (hz : Test z) (hy : 1 ≺ rad z.1)
    (hc : ‖cell u z‖ ≲ 1) :
    fderiv ℝ (energy u) z (run f z) ≺ 1 := by
  obtain ⟨x, j⟩ := probe_exists t hz hc
  have e := h.edge t j
  have hX : Shadows (X h.F x) 0 := by
    by_cases hi : Price (-c 68) x.1
    · have hd : Shadows (Dash.fx h.φ x) 0 :=
        (g.far j.norm hi (j.unlimited hy) h.φ).2
      simpa only [sub_add_cancel, add_zero] using (e.dx hi).shadows.add hd
    exact (e.outer hi).shadows
  have sx : ‖(run f z).2‖ ≺ 1 := flo_zero.mp (hX (h.read.read_x j.wide j.read))
  have sp : ‖u • gp f z‖ ≺ 1 :=
    flo_zero.mp (e.slow.shadows (t.read.smul (h.read.read_p j.wide j.read)))
  have eq : Ev (fderiv ℝ (energy u) z (run f z) =
      cell u z ⬝ᵥ (u • gp f z) + den (cell u z) * (z.2 ⬝ᵥ (run f z).2)) := by
    filter_upwards [hz] with _ he
    rw [(tan_energy u _ (test_ne he)).eq, he, mul_one, dir_eq he,
      show (run f z).1 = -gp f z from rfl, dotProduct_neg, neg_mul_neg,
      dotProduct_smul, smul_eq_mul]
  ugrow [eq, dot_tiny hz.bd sx, dot_tiny hc sp, den_mag hc]

lemma near (t : Thin u k) (j : Probe u z x) (hf : Flo z Z)
    {a : ℝ} {X₀ P : V 3}
    (dash : ∀ φ, Shadows (Dash.f φ x) a ∧ Shadows (Dash.fx φ x) X₀ ∧ Shadows (Dash.fp φ x) P) :
    Flo (f z) a ∧ Flo (run f z) (-P, X₀) := by
  obtain ⟨da, dx, dp⟩ := dash h.φ
  have e := h.edge t j
  have i := j.inner hf
  have ea : Shadows (h.F x) a := by
    simpa only [sub_add_cancel, zero_add] using (e.value i).shadows.add da
  have ex : Shadows (X h.F x) X₀ := by
    simpa only [sub_add_cancel, zero_add] using (e.dx i).shadows.add dx
  have ep : Shadows (Pj h.F x) P := by
    simpa only [sub_add_cancel, zero_add] using (e.dp i).shadows.add dp
  exact ⟨ea (h.read.listen j.wide j.read),
    (ep (h.read.read_p j.wide j.read)).neg.prodMk_nhds
      (ex (h.read.read_x j.wide j.read))⟩

end Covered

/-! ## Set up the weight -/

def radius [UIdx] : ℝ := stepR (-(c 68 : ℝ))

def aim : ℝ := target / ((c 9 : ℝ) + 1)

section
omit [Book] [Loom] [Prime]

lemma radius_pos : Ev (0 < radius) := .of_forall (stepR_pos _)

lemma radius_big : 1 ≺ radius := by
  have hp : 0 < (c 68 : ℝ) := Nat.cast_pos.mpr (c_pos (by decide))
  have e := stepR_thin_strict_iff.mpr (neg_neg_of_pos hp)
  simp only [stepR_zero] at e
  unfold radius
  ugrow [e]

lemma Thin.cut (t : Thin u k) : u * radius ≺ 1 := by
  have h : u ≺[thin] stepR (c 68) := t.read.high_iff.mp t.small
  unfold radius
  simp_rw [stepR_neg]
  ugrow [h]

lemma cutoff_wide (t : Thin u k) (hb : Ev (rad z.1 ≤ radius)) :
    ‖cell u z‖ ≲ 1 := by
  unfold cell
  vgrow [rad_mag z.1, hb, show Ev (0 ≤ rad z.1) from .of_forall (rad_nonneg _), t.cut]

lemma Probe.cut (j : Probe u z x) (hb : Ev (rad z.1 ≤ radius)) :
    Price (-c 68) x.1 := by
  apply j.read.fst.price_norm_iff.mpr
  unfold radius at hb
  vgrow [rad_mag z.1, hb, show Ev (0 ≤ rad z.1) from .of_forall (rad_nonneg _)]

end

lemma Covered.escape (h : Covered u k f)
    (t : Thin u k) (g : Dash.Test R G) (hz : Test z) (hy : 1 ≺ rad z.1)
    (hb : Ev (rad z.1 ≤ radius)) :
    1 ≺ f z := by
  intro hlim
  obtain ⟨x, j⟩ := probe_exists t hz (cutoff_wide t hb)
  have hi := j.cut hb
  have e := h.edge t j
  obtain ⟨a, ha⟩ := flo_of_bd (x := f z) (by ugrow [hlim])
  have lim := (h.read.listen j.wide j.read).shadows ha
  have d : Shadows (Dash.f h.φ x) a := by
    simpa only [sub_sub_cancel, sub_zero] using lim.sub (e.value hi).shadows
  exact (g.far j.norm hi (j.unlimited hy) h.φ).1 d.limited

section
omit [Book] [Block] [Loom] [Prime]

lemma aim_pos : 0 < aim :=
  div_pos (by unfold target; norm_num) (by positivity)

lemma merit_ok {Z : Strip} {X₀ P : V 3} (hg : ContDiff ℝ 1 G) (hz : rad Z.2 = 1)
    (h : -target / (2 * ((c 9 : ℝ) + 1)) ≤ -(Z.2 ⬝ᵥ X₀) +
      fderiv ℝ G Z (P, -X₀ + (X₀ ⬝ᵥ Z.2) • Z.2)) :
    fderiv ℝ (merit G) Z (-P, X₀) < aim * merit G Z := by
  have half : -target / (2 * ((c 9 : ℝ) + 1)) = -aim/2 := by
    unfold aim; field_simp
  have n : (P, -X₀ + (X₀ ⬝ᵥ Z.2) • Z.2) = -(-P, X₀ - (Z.2 ⬝ᵥ X₀) • Z.2) := by
    rw [Prod.neg_mk, neg_neg, dotProduct_comm]
    congr 1
    abel
  rw [n, half, map_neg] at h
  rw [D_merit hg hz, mul_lt_mul_iff_left₀ (show 0 < merit G Z by
    rw [merit, hz, one_mul]; exact Real.exp_pos _)]
  linarith [aim_pos]

end

def theater (u : Hy ℝ) (R : ℝ) (G : Strip → ℝ) (D : Hy (Strip → ℝ)) : Setup :=
  ⟨R, G, D, u, radius, aim⟩

variable {D : Hy (Strip → ℝ)} (t : Thin u k) (g : Dash.Test R G)
  (hD : Covered u k D)
include t g hD

theorem good_match (h : Covered u k f) : (theater u R G D).Match f where
  laws := h.read.motor.laws
  axial := h.axial t g
  far := h.far t g
  near hz hf seen := by
    obtain ⟨x, j⟩ := probe_exists t hz (hf.cell_zero t.tiny).bd
    obtain ⟨_, _, _, dash, _⟩ := g.near j.norm (j.inner hf)
      (j.read.fst.shadows hf.fst) (j.read.snd.shadows hf.snd) seen
    have e := (h.near t j hf dash).2.sub (hD.near t j hf dash).2
    rw [sub_self] at e
    exact flo_zero.mp e

theorem theater_good : (theater u R G D).Good where
  base := good_match t g hD hD
  R_pos := g.pos
  rate := aim_pos
  smooth := g.smooth
  bounded := g.bounded
  u_pos := Reads.zero.ev_lt t.read t.pos
  small := t.tiny
  big := radius_big
  B_pos := radius_pos
  cut := (ev_lt_of_tiny t.cut one_pos).mono fun he => he.le
  escape := hD.escape t g
  anchor hz hf seen := by
    obtain ⟨x, j⟩ := probe_exists t hz (hf.cell_zero t.tiny).bd
    obtain ⟨_, _, _, dash, merit⟩ := g.near j.norm (j.inner hf)
      (j.read.fst.shadows hf.fst) (j.read.snd.shadows hf.snd) seen
    have q := hD.near t j hf dash
    exact ⟨_, _, q.1, q.2, fun h₁ h₂ =>
      merit_ok g.smooth (hz.lim hf) (merit h₁ h₂)⟩

omit t g hD

/-! ## Putting it together on a block -/

def fee : ℝ := 0.01 * s 600

def loss [UIdx] : ℝ := M ^ (-(0.01:ℝ))

def cost [UIdx] : ℝ := d ^ (-(c 149:ℝ))

def chip [UIdx] (u : ℝ) : ℝ := 2 * book.factor * M / u

open scoped Real

structure LeanWidth (u : Hy ℝ) (k : K) : Prop extends Thin u k where
  room : 1 ≺ u * cost
  factor : 0 < book.factor

/-! Identification of velocity along the marked section.
At the north pole the coordinates read the position motion directly
from `Pj`, and read a covariant momentum motion from `X`.
Small action on the section makes `Pj` small by interpolation. -/

section
omit [Book] [Loom] [Prime]

lemma mass_pos : 0 < (s 600 : ℝ) := by price []

lemma loss_eq [UIdx] : loss = stepR (-fee) := by
  unfold loss M
  rw [← Real.rpow_mul d_pos.le, mul_comm, neg_mul, stepR_eq, Block.zoom_eps]
  rfl

lemma loss_price : loss ≲[thin] stepR (-fee) := by
  simp_rw [loss_eq]
  exact .refl _

def Soft (F : Deck → K) : Prop :=
  ∀ p, Price 0 p → Price (0.27 * s 600) (F (0, p))

section
variable {vel : Hy (Point → Space)} {F : Deck → K}

/-- Section identities. -/
lemma LensRead.north (h : LensRead true u f vel loss F fee)
    {n : Hy (V 3)} {p : Blade} (hn : rad n ≐ 1) (hp : Reads p n) :
    Reads (Pj F (0, p)) (imQ (vel (1, n)).1) ∧
    Reads (X F (0, p)) (u • ((vel (1, n)).2 - cross3 (imQ (vel (1, n)).1) n)) := by
  have hw : Wide u (0, n) := ⟨by simp only [cell, smul_zero]; vgrow [], hn⟩
  have e := h.motor.field_eq hw
  simp_rw [launch_zero, send_zero, Drecoup_one] at e
  refine ⟨(h.read_p hw (Reads.zero.pair hp)).congr ?_,
    (h.read_x hw (Reads.zero.pair hp)).congr (e.mono fun he => congrArg Prod.snd he)⟩
  exact e.mono fun he => neg_injective (congrArg Prod.fst he)

lemma LensRead.clearance {b : Bool} (h : LensRead b u f vel loss F fee)
    (soft : Soft F) {p : Blade} (hz : Wide u z) (hx : Reads ((0 : Blade), p) z) :
    High 0 (F (0, p)) ∧ Price (0.13 * s 600) (Pj F (0, p)) := by
  have hp : Price 0 p := hx.snd.price_norm_iff.mpr (by simp only [stepR_zero]; ugrow [hz.mom])
  have hn := mass_pos
  exact ⟨(soft p hp).high (by positivity),
    h.interp hz hx hp (r := 0.14 * s 600) (by positivity) (by linarith) (by unfold fee; linarith) soft⟩

end
end

def Performer (u : Hy ℝ) (k : K) (vel : Hy (Point → Space)) : Prop :=
  ∀ b, ∃ (f : Hy (Strip → ℝ)) (F : Deck → K) (φ : Word),
    LensRead b u f vel loss F fee ∧ Soft F ∧ Coverage k φ F

lemma Performer.models {vel : Hy (Point → Space)} (hv : Performer u k vel) (b : Bool) :
    ∃ f : Hy (Strip → ℝ), Motor b u f vel loss ∧ Nonempty (Covered u k f) := by
  obtain ⟨f, F, φ, h, soft, cov⟩ := hv b
  refine ⟨_, h.motor, ⟨⟨F, φ, b, vel, loss, fee, h, cov, ?_⟩⟩⟩
  intro z p hz hx
  obtain ⟨e, d⟩ := h.clearance soft hz hx
  exact ⟨e, d.high (mul_pos (by norm_num) mass_pos)⟩

section
omit [Loom] [Prime]

namespace LeanWidth
variable (w : LeanWidth u k)

omit [Book] in
lemma cost_big : 1 ≺ cost := by unfold cost; price []

include w

lemma positive : Ev (0 < u) := Reads.zero.ev_lt w.read w.pos

lemma chip_positive : Ev (0 < chip u) := by
  filter_upwards [w.positive] with _ hu
  exact div_pos (mul_pos (mul_pos (by norm_num) w.factor) M_pos) hu

lemma chip_fast : chip u * loss ^ 2 ≺ 1 := by
  have hr := w.room
  unfold chip loss
  unfold cost at hr
  price [hr]

lemma stride : Ev (u * chip u = 2 * book.factor * M) := by
  filter_upwards [w.positive] with _ hu
  rw [chip, mul_comm, div_mul_cancel₀ _ hu.ne']

lemma slack : M ^ (1.22 : ℝ) ≺ u * chip u := by price [w.stride, w.factor]

lemma rate :
    Ev (aim * chip u ≤ 2 * π * breath u / c 9) := by
  filter_upwards [w.chip_positive] with _ hp
  have hn : 0 < (c 9 : ℝ) := Nat.cast_pos.mpr (c_pos (by decide))
  have e : aim ≤ target / c 9 := div_le_div_of_nonneg_left
    (by unfold target; norm_num) hn (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul_of_nonneg_right e hp.le).trans_eq ?_
  unfold chip breath
  field_simp

end LeanWidth
end

/-- Standard-cost weight and block step certificate for every performing velocity.
The velocity here is normalized and is oriented to step against delay motion. -/
structure Promise (u : Hy ℝ) (k : K) (weight : Hy (Point → ℝ)) : Prop where
  lower : Ev (∀ p : Point, rad p.2 / cost ≤ weight p)
  upper : Ev (∀ p : Point, weight p ≤ rad p.2 * cost)
  degree : Ev (∀ p : Point, ∀ a : ℝ, 0 < a → weight (p.1, a • p.2) = a * weight p)
  lip {p q : Hy Point} : rad p.2 ≐ 1 → rad q.2 ≐ 1 →
    Ev (|weight q - weight p| ≤ cost * ‖pack q - pack p‖)
  step {vel : Hy (Point → Space)} : Performer u k vel →
    Ev (∀ p q : Point, rad p.2 = 1 →
      ‖pack q - pack p - (2 * book.factor * M) • vel p‖ ≤ M ^ (1.22 : ℝ) →
      weight q ≤ Real.exp (2 * π * breath u / c 9) * weight p)

theorem perform [DashTheory] (w : LeanWidth u k)
    (seed : ∃ vel : Hy (Point → Space), Performer u k vel) :
    ∃ weight : Hy (Point → ℝ), Promise u k weight := by
  obtain ⟨R, G, g⟩ := DashTheory.test
  obtain ⟨_, seed⟩ := seed
  obtain ⟨D, _, hD⟩ := seed.models true
  obtain ⟨hD⟩ := hD
  let s := theater u R G D
  have h : s.Good := theater_good w.toThin g hD
  obtain ⟨dial, m₀, t⟩ := h.tune
  have pos : Ev (0 < cost) := .of_forall (Real.rpow_pos_of_pos d_pos _)
  have big := LeanWidth.cost_big
  have low : Ev (cost⁻¹ ≤ m₀/2) := by ugrow [big, t.m_pos]
  have high : Ev (dial.c ≤ cost) := by ugrow [big, pos]
  let wt : Hy (Point → ℝ) := s.lens.shield dial
  have nn : Ev (∀ p, 0 ≤ wt p) :=
    filter_all _ => fun p =>
      le_trans (mul_nonneg (half_pos t.m_pos).le (rad_nonneg _))
        ((¡t.ready).shield_bounds p).1
  refine ⟨wt, ?_, ?_, ?_, ?_, ?_⟩
  · exact filter_all _ => fun p => by
      rw [div_eq_mul_inv, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right ¡low (rad_nonneg _))
        ((¡t.ready).shield_bounds p).1
  · exact filter_all _ => fun p => by
      rw [mul_comm]
      exact le_trans ((¡t.ready).shield_bounds p).2
        (mul_le_mul_of_nonneg_right ¡high (rad_nonneg _))
  · exact filter_all _ => fun p _ ha => (¡t.ready).shield_smul p ha.le
  · intro p q hp hq
    have hl : wt q - wt p ≲ ‖pack q - pack p‖ / u := t.lip h hp hq
    change Ev (|wt q - wt p| ≤ cost * ‖pack q - pack p‖)
    ugrow [hl, w.room, pos]
  · intro vel perf
    have models (b : Bool) :
        ∃ f : Hy (Strip → ℝ), Motor b s.u f vel loss ∧ s.Match f := by
      obtain ⟨f, m, ⟨hf⟩⟩ := perf.models b
      exact ⟨_, m, good_match w.toThin g hD hf⟩
    refine ev_forall.mpr fun p => ev_forall.mpr fun q =>
      ev_imp.mpr fun hp => ev_imp.mpr fun err => ?_
    have hd : Drum p := filter_all _ => by rw [¡hp]; constructor <;> norm_num
    have e : ‖pack q - pack p - (u * chip u) • vel p‖ ≺ u * chip u := by
      refine Bound.trans_strict (Bound.of_le (.of_forall (norm_nonneg _)) ?_) w.slack
      exact filter_all _ => by rw [¡w.stride]; exact ¡err
    have step : Ev (wt q ≤ Real.exp (aim * chip u) * wt p) :=
      t.step h models hd w.chip_positive e w.chip_fast
    exact filter_all _ => (¡step).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ¡w.rate) ((¡nn) p))

/-! ## Costs on close pairs -/

end

open ZoomCalc

/-- A price carried with the same price of the Lipschitz fraction.
The pair distance price is δ. -/
structure Bell {A : Type} [Prices A] [Sub A] (δ p : ℝ) (x y : A) : Prop where
  left : Price p x
  right : Price p y
  step : Price (δ+p) (y-x)

namespace Bell

variable {A : Type} [Prices A] {δ p q : ℝ} {x y x' y' : A}

lemma mono [Sub A] (h : Bell δ p x y) (e : q ≤ p) : Bell δ q x y :=
  ⟨h.left.mono e, h.right.mono e, h.step.mono (by gcongr)⟩

section
variable [AddCommGroup A] [PriceGroup A]

lemma of_step (hp : Price p x) (hd : 0 ≤ δ) (hs : Price (δ+p) (y-x)) :
    Bell δ p x y :=
  ⟨hp, by simpa only [sub_add_cancel] using (hs.mono (by linarith : p ≤ δ+p)).add hp, hs⟩

lemma same (h : Price p x) : Bell δ p x x :=
  ⟨h, h, by rw [sub_self]; exact .zero⟩

lemma zero : Bell δ p (0 : A) 0 := .same .zero

lemma neg (h : Bell δ p x y) : Bell δ p (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [← neg_sub']; exact h.step.neg⟩

lemma add (h : Bell δ p x y) (g : Bell δ p x' y') : Bell δ p (x + x') (y + y') :=
  ⟨h.left.add g.left, h.right.add g.right, by rw [add_sub_add_comm]; exact h.step.add g.step⟩

lemma sub (h : Bell δ p x y) (g : Bell δ p x' y') : Bell δ p (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma smul {R : Type} [Ring R] [Prices R] [Module R A] [PriceSMul R A] {a b : R}
    (h : Bell δ p a b) (g : Bell δ q x y) : Bell δ (p+q) (a • x) (b • y) := by
  refine ⟨h.left.smul g.left, h.right.smul g.right, ?_⟩
  have hl := h.step.smul g.right
  have hr := h.left.smul g.step
  rw [sub_smul, add_assoc] at hl
  rw [smul_sub, add_left_comm] at hr
  exact hl.sub_trans hr

end

lemma mul [Ring A] [PriceGroup A] [PriceMul A]
    (h : Bell δ p x y) (g : Bell δ q x' y') : Bell δ (p+q) (x*x') (y*y') :=
  h.smul g

end Bell

section
variable [Zoom]

/-- Allow growth and Lipschitz testing of the first variable with cost R. -/
structure Tilt (δ R : ℝ) (x y : Deck) : Prop where
  sit : Bell δ (-R) x.1 y.1
  rod : Bell δ 0 x.2 y.2
  test : krad x.2 = 1

/-- Lipschitz certificate at one test, with all sufficiently close
second points, allowing anisotropic scale for the first variable. -/
def Peal (D R p : ℝ) (x : Deck) (F : Deck → K) : Prop :=
  ∀ ⦃δ⦄, D < δ → ∀ {y}, Tilt δ R x y → Bell δ p (F x) (F y)

namespace Peal

open Ultra in
private lemma price_of_unit {x : Blade} (hx : krad x = 1) : Price 0 x := by
  obtain ⟨y, hy⟩ := exists_reads x
  rw [hy.price_norm_iff]
  vgrow [hy.krad.price_iff.mp (by rw [hx]; exact Price.one), rad_mag y]

variable {D R p : ℝ} {x : Deck} {F : Deck → K}
variable (h : Peal D R p x F) (hx : Price (-R) x.1) (hu : krad x.2 = 1)
include h hx hu

lemma value : Price p (F x) := by
  obtain ⟨_, hd⟩ := exists_gt D
  exact (h hd (y := x) ⟨.same hx, .same (price_of_unit hu), hu⟩).left

lemma slope {v : Deck} {a : K} {s : ℝ}
    (vy : Price (s-R) v.1) (vp : Price s v.2)
    (der : HasDifZ F x v a) : Price (p+s) a := by
  obtain ⟨q, hq⟩ := der (p+s)
  obtain ⟨r, hr⟩ := exists_gt (max q (max D 0 - s))
  obtain ⟨rq, rr⟩ := max_lt_iff.mp hr
  obtain ⟨dd, dz⟩ := max_lt_iff.mp (sub_lt_iff_lt_add.mp rr)
  have mt := ExactPrice.mon r

  have tilt : Tilt (r+s) R x (x + mon r • v) := by
    refine ⟨.of_step hx dz.le ?_, .of_step (price_of_unit hu) dz.le ?_, hu⟩
    · rw [Prod.fst_add, add_sub_cancel_left]
      exact (mt.price.smul vy).mono (by linarith)
    · rw [Prod.snd_add, add_sub_cancel_left, add_zero]
      exact mt.price.smul vp
  have d := hq _ (mt.price.mono rq.le) mt.ne_zero
  have f := mt.inv.price.smul (h dd tilt).step
  simpa only [sub_sub_cancel] using (f.mono (by linarith)).sub d

lemma sx (i : Fin 3) {a : K} (der : HasDifZ F x (Pi.single i 1, 0) a) :
    Price (p+R) a :=
  h.slope hx hu (by rw [sub_self]; exact price_single i) Price.zero der

lemma sp (i : Fin 3) {a : K} (der : HasDifZ F x (0, Pi.single i 1) a) :
    Price p a := by
  simpa only [add_zero] using h.slope hx hu Price.zero (price_single i) der

lemma axes (pF : Proper F x) : Price (p+R) (X F x) ∧ Price p (Pj F x) :=
  ⟨fun i => h.sx hx hu i (pF.dx i), fun i => h.sp hx hu i (pF.dp i)⟩

end Peal
end

open Wave Filter
variable [Request] [Design] [Book] [Block] [Loom] [Prime]

def gap (φ : Word) (F : Deck → K) (x : Deck) : K :=
  F x - F (0, x.2) - Dash.f φ x

/-- Main local Lipschitz criteria for coverage. D is a threshold on how
close pairs need to be tested. U is the scale-price of the primary. -/
structure Scenes (D U : ℝ) (φ : Word) (F : Deck → K) : Prop where
  outer {x : Deck} (unit : krad x.2 = 1) (far : ¬Price (-c 68) x.1) :
    Peal D U (1-U) x F
  inner {x : Deck} : Peal D (c 68) 1 x (gap φ F)
  dash {x : Deck} : Peal D (c 68) (1-U) x (Dash.f φ)
  proper {x : Deck} : krad x.2 = 1 → Price (-c 68) x.1 → Proper (Dash.f φ) x

namespace Scenes

variable {D U : ℝ} {φ : Word} {F : Deck → K} (h : Scenes D U φ F)

include h

lemma inner_dx {x : Deck} (pF : Proper F x) (hu : krad x.2 = 1) (hx : Price (-c 68) x.1) :
    Price (1 + c 68) (X F x - Dash.fx φ x) := by
  intro i
  have nd : HasDifZ (fun z : Deck => F (0, z.2)) x (Pi.single i 1, 0) 0 := by
    refine (HasDifZ.dir_zero F (0, x.2)).congr_line (.of_forall ?_)
    intro t
    simp
  have d := ((pF.dx i).sub nd).sub ((h.proper hu hx).dx i)
  rw [sub_zero] at d
  exact h.inner.sx hx hu i d

lemma inner_dp {x : Deck} (pF : Proper F x) (pF0 : Proper F (0, x.2))
    (hu : krad x.2 = 1) (hx : Price (-c 68) x.1) :
    Price 1 (Pj F x - Pj F (0, x.2) - Dash.fp φ x) := by
  intro i
  have nd : HasDifZ (fun z : Deck => F (0, z.2)) x (0, Pi.single i 1) (Pj F (0, x.2) i) := by
    refine (pF0.dp i).congr_line (.of_forall ?_)
    intro t
    simp
  exact h.inner.sp hx hu i (((pF.dp i).sub nd).sub ((h.proper hu hx).dp i))

theorem coverage {k : K} (pU : 0 < U) (pk : ExactPrice U k) :
    Coverage k φ F := by
  intro x hu hx pF pF0 soft softp
  by_cases hnear : Price (-c 68) x.1
  · have hp : High 0 (Pj F x - Dash.fp φ x) := by
      have e := (h.inner_dp pF pF0 hu hnear).high one_pos
      rw [sub_right_comm] at e
      simpa only [sub_add_cancel] using e.add softp
    refine ⟨?_, fun hn => (hn hnear).elim, fun _ => ?_, fun _ =>
      (h.inner_dx pF hu hnear).high (by positivity), fun _ => hp⟩
    · have g : Price (1-U) (Dash.fp φ x) :=
        (h.dash.axes hnear hu (h.proper hu hnear)).2
      have a := (pk.price.smul g).high (show 0 < U + (1-U) by linarith)
      have e := (pk.price.high pU).smul hp
      rw [add_zero, smul_sub] at e
      simpa only [sub_add_cancel] using e.add a
    · have e := (h.inner.value hnear hu).high one_pos
      rw [gap, sub_right_comm] at e
      simpa only [sub_add_cancel] using e.add soft
  have py : Price (-U) x.1 := by
    simpa only [inv_smul_smul₀ pk.ne_zero, add_zero] using pk.inv.price.smul hx
  obtain ⟨a, b⟩ := (h.outer hu hnear).axes py hu pF
  refine ⟨(pk.price.smul b).high (by linarith), fun _ => a.high (by linarith), ?_, ?_, ?_⟩
    <;> exact fun he => (hnear he).elim

end Scenes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
