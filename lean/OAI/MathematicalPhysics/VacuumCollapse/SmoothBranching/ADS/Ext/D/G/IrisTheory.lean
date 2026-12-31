module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic.IrisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Aperture of the transition microscope

We specify our symbolic and raw mask factors and prove their
criteria assuming suitable geometric and numerical bounds.
The mask `χ` cuts off a core in radial size, geometry level and
angle in the meridian frame. We cut off the reciprocal too,
to a slightly bigger zone in the same variables. The radial
cuts cure both inadmissibly huge momenta (which could see
imperceptible variations of the frame) and the problem at
the origin. We make the cuts so generous that they leave us
exactly homogeneous even under macroscopic scaling, in a useful range.

See `Iris` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Mic Geo

variable [Request] [Design] [Forecast]

namespace Mic

def height [Zoom] (i : Issue) (x : K4) := i.h.level x / i.d.Hdiam

def q [Zoom] (i : Issue) := Slit.cov (axesAt i)

end Mic

/-- The two-factor mask for a transition packet. -/
def Issue.haze [Zoom] (i : Issue) : Haze where
  χ z := (Slit.plate K.smoothTransition (mon (radial i)) (mon (2 * aperture i))
    (height i z.1 / 120) (q i z) : K)
  s z := (Slit.reciprocal K.smoothTransition (mon (2 * radial i)) (mon (aperture i))
    (height i z.1 / 256) (q i z) : K)

theorem Issue.canon_haze [Zoom] (i : Issue) : i.canon.haze = i.haze := rfl

/-! ## Rendering prescription -/

namespace Mic

/-- Rendering data. Includes directly the scalar factor to pair
with the local wave period. -/
structure HazeR where
  χ : Vec ℝ × Vec ℝ → ℂ
  s : Vec ℝ × Vec ℝ → ℂ
  factor : Vec ℝ × Vec ℝ → ℂ

structure Printed [Zoom] (i : Issue) (r : Hy HazeR) : Prop where
  χ : Models i.haze.χ r.χ
  s : Models i.haze.s r.s
  factor : Models (Local.factor i i.haze) r.factor

abbrev Forge := Hall ℝ → Almanac ℝ → HazeR

def Prints (r : Forge) : Prop :=
  ∀ [Zoom] (i : Issue), i.Credible → Printed i (r i.h₀ i.y₀)

/-- Universal prescription: uses only the real geometric and
annual inputs to the packet. We leave its formula unspecified. -/
@[no_expose]
def hazeR : Forge :=
  letI : Nonempty HazeR := ⟨⟨0, 0, 0⟩⟩
  Classical.epsilon Prints

end Mic

/-- Aperture theorem for the transition microscope. -/
class Iris : Prop where
  ready [Zoom] {i : Issue} : i.Credible → i.haze.Ready i
  printed [Zoom] {i : Issue} : i.Credible → Printed i (hazeR i.h₀ i.y₀)

namespace Mic

open OpticK (Phase)
open scoped Matrix

variable [Zoom]

/-- Intermediate geometric input.
For rendering see `Backdrop` below. -/
structure Dawn (i : Issue) : Prop extends Light i where
  hol {x} : close i 500 x → Hol (height i) (disc (radial i) x)
  drift {x y} : close i 500 x → y ∈ disc (radial i) x →
    High 0 (height i y - height i x)
  az (a b : K) (x : K4) : height i ((Rotate.Iso.az a b).pos x) = height i x

namespace Dawn

variable {i : Issue}
variable (h : Dawn i)
include h

theorem close_iff {n x} :
    close i n x ↔ ∀ e : ℝ, 0 < e → |height i x| ≤ n + K.real e := by
  simp only [close, height, abs_div, abs_of_pos h.diam_pos, div_le_iff₀ h.diam_pos]

theorem close_of {n x} (hx : |height i x| ≤ n) : close i n x :=
  h.close_iff.mpr fun _ he => hx.trans (le_add_of_nonneg_right
    (by simpa only [map_zero] using (K.real_strictMono he).le))

theorem height_bound {n x} (hx : close i n x) : |height i x| ≤ n + 1 := by
  simpa using h.close_iff.mp hx 1 one_pos

theorem shift_close {n x y} (hx : close i n x) (hn : n ≤ 500)
    (hy : y ∈ disc (radial i) x) : close i n y := by
  refine h.close_iff.mpr fun e he => ?_
  have pos : 0 < e / 2 := half_pos he
  have k := h.close_iff.mp hx _ pos
  have d := ((h.drift (h.close_mono hx hn) hy).abs_lt (ExactPrice.real pos.ne').low).le
  rw [abs_of_pos (show 0 < K.real (e/2) by simpa only [map_zero] using K.real_strictMono pos)] at d
  have s := add_le_add d k
  have t := (abs_add_le _ _).trans s
  rw [sub_add_cancel, add_left_comm, ← map_add, add_halves] at t
  exact t

theorem zone_iff {z : Phase 4} :
    z ∈ zone i ↔ close i 200 z.1 ∧
      ∃ b, |b| ≤ radial i ∧ narrow b (aperture i) (q i z) :=
  h.toLight.zone_iff

theorem wide [ArcTheory] : Avg.Wide (width i) (zone i) := by
  intro z hz y hy
  have d := h.zone_stable hz hy
  change High _ (q i y - q i z) at d
  obtain ⟨hx, b, hb, he, hn⟩ := h.zone_iff.mp hz
  have le : b + aperture i ≤ 10 * radial i := by
    linarith only [(abs_le.mp hb).2, h.aperture_le, h.pitch_le, h.scale_le, h.radial_pos]
  refine h.zone_iff.mpr ⟨h.shift_close hx (by norm_num)
    (mem_disc.mpr ((mem_disc.mp hy).fst.mono h.radial_le)), b, hb, ?_, ?_⟩
  · simpa using he.sub (((high_pi_iff.mp d) 0).mono
      (by linarith only [le, h.aperture_pos])).sub_symm
  · intro j hj
    simpa using (((high_pi_iff.mp d) j).mono le).add (hn j hj)

/-! ### Core and support -/

local notation "θ" => K.smoothTransition

theorem off : Set.EqOn i.haze.χ 0 (zone i)ᶜ := by
  intro z hz
  by_contra ne
  apply hz
  dsimp only [Issue.haze, Pi.zero_apply] at ne
  rw [KC.ofK_eq_zero, Slit.plate, ← ne_eq, mul_ne_zero_iff] at ne
  obtain ⟨b, hb, he, hn⟩ := Slit.mask_support (ExactPrice.mon _) (ExactPrice.mon _) ne.2
  refine h.zone_iff.mpr ⟨h.close_of ?_, b, hb, he, fun j hj => (hn j hj).high ?_⟩
  · have c := Slit.clip_bound ne.1
    rw [abs_div, abs_of_pos (show (0:K) < 120 by norm_num)] at c
    linarith only [c]
  · linarith only [h.aperture_pos]

theorem clip₁ {x} (hx : close i 100 x) : Slit.clip θ (height i x / 120) = 1 := by
  apply Slit.clip_eq_one
  rw [abs_div, abs_of_pos (show (0:K) < 120 by norm_num)]
  linarith only [h.height_bound hx]

theorem clip₂ {x} (hx : close i 200 x) : Slit.clip θ (height i x / 256) = 1 := by
  apply Slit.clip_eq_one
  rw [abs_div, abs_of_pos (show (0:K) < 256 by norm_num)]
  linarith only [h.height_bound hx]

theorem plateau : Set.EqOn i.haze.χ 1 (core i) := by
  rintro z ⟨cl, u, hu, eu, b, hb, he, hn⟩
  dsimp only [Issue.haze, Pi.one_apply]
  rw [Slit.plate, h.clip₁ cl, one_mul, q, Slit.cov,
    h.axes_pocket (h.close_mono cl (by norm_num)) hu eu,
    Slit.mask_core (ExactPrice.mon _) (ExactPrice.mon _) he, KC.ofK_one]
  · linarith only [hb, h.radial_pos]
  · intro j hj; exact (hn j hj).mono (by linarith only [h.aperture_pos])

theorem reciprocal {z u} (hz : z ∈ zone i)
    (hu : u ∈ i.ann.pocketBand) (eu : i.ann.pocketChart u = z.1) :
    i.haze.s z = ((((axes i u)ᵀ *ᵥ z.2) 0 : K) : KC)⁻¹ := by
  obtain ⟨cl, b, hb, he, hn⟩ := h.zone_iff.mp hz
  dsimp only [Issue.haze]
  rw [Slit.reciprocal, h.clip₂ cl, one_mul,
    Slit.mask_core (ExactPrice.mon _) (ExactPrice.mon _) he _ hn, one_div, KC.ofK_inv,
    q, Slit.cov, h.axes_pocket (h.close_mono cl (by norm_num)) hu eu]
  linarith only [hb, h.radial_pos]

/-! ### Angular arcs and holomorphy -/

section
variable [ElemTheory] [ArcTheory]

theorem angular {z : K → Phase 4} {p : K → K4} {b : ℝ}
    (cl : ∀ t ∈ delta, close i 100 (z t).1)
    (rep : ∀ t ∈ delta, ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = (z t).1 ∧
      (axes i u)ᵀ *ᵥ (z t).2 = p t)
    (ha : Arc p)
    (hb : ∀ t ∈ delta, ExactPrice b (p t 0))
    (hd : ∀ t ∈ delta, ∀ j, j ≠ 0 → Price (b + 2 * aperture i) (p t j - p 0 j)) :
    Arc (fun t => i.haze.χ (z t)) ∧ Arc (fun t => i.haze.s (z t)) := by
  have e t (ht : t ∈ delta) : q i (z t) = p t := by
    obtain ⟨u, hu, eu, ep⟩ := rep t ht
    rwa [q, Slit.cov, h.axes_pocket (h.close_mono (cl _ ht) (by norm_num)) hu eu]
  constructor
  · have c : Arc (fun t => Slit.clip θ (height i (z t).1 / 120)) :=
      (Arc.const 1).congr (fun _ ht => (h.clip₁ (cl _ ht)).symm)
    refine (Slit.arc_plate (ExactPrice.mon (radial i)) (ExactPrice.mon _) c ha hb hd).1.ofK.congr ?_
    intro t ht
    dsimp only [Issue.haze]
    rw [e _ ht]
  · have c : Arc (fun t => Slit.clip θ (height i (z t).1 / 256)) :=
      (Arc.const 1).congr (fun _ ht =>
        (h.clip₂ (h.close_mono (cl _ ht) (by norm_num))).symm)
    refine (Slit.arc_plate (ExactPrice.mon (2 * radial i)) (ExactPrice.mon (aperture i))
      c ha hb ?_).2.ofK.congr ?_
    · exact fun _ ht j hj => (hd _ ht j hj).mono (by linarith only [h.aperture_pos])
    intro t ht
    dsimp only [Issue.haze]
    rw [e _ ht]

omit [ElemTheory] [ArcTheory] in
theorem close_div {d : K} (lo : 1 ≤ d) (hi : d ≤ 256)
    (x : K4) (hx : |height i x / d| ≤ 3 / 2) : close i 500 x := by
  have hp : 0 < d := one_pos.trans_le lo
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at hx
  exact h.close_of (by linarith only [hx, hi])

omit [ArcTheory] in
private theorem state {d : K} (lo : 1 ≤ d) (hi : d ≤ 256)
    (x : K4) (hx : |height i x / d| ≤ 3/2) :
    Slit.Scene (radial i) (axesAt i) x ∧
    Hol (fun u => Slit.clip θ (height i u / d)) (disc (radial i) x) := by
  have cl := h.close_div lo hi x hx
  refine ⟨h.scene cl, ?_⟩
  intro f hf hg
  apply Slit.arc_clip
  · simp only [div_eq_mul_inv]
    exact (h.hol cl hf hg).mul (Arc.const d⁻¹)
  intro t ht
  have b : Price 0 (501 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (c := 501) (by norm_num)).price
  have g := h.height_bound (h.shift_close cl le_rfl (hg ht))
  have hp : 0 < d := one_pos.trans_le lo
  apply b.of_abs_le
  rw [abs_div, abs_of_pos hp, abs_of_pos (show (0:K) < 501 by norm_num), div_le_iff₀ hp]
  linarith only [g, lo]

theorem holo (z : Phase 4) :
    Hol i.haze.χ (disc (width i) z) ∧ Hol i.haze.s (disc (width i) z) := by
  have a := h.aperture_le.trans (h.pitch_le.trans h.scale_le)
  have r : radial i ≤ 2 * radial i := by linarith only [h.radial_pos]
  have w : 32 * radial i ≤ width i := by linarith only [h.radial_pos, h.radial_small]
  constructor
  · intro f hf hg
    exact ((Slit.hol_plate (D := fun x => height i x / 120)
      (ExactPrice.mon _) (ExactPrice.mon _) r (mul_nonneg (by norm_num) h.aperture_pos.le)
      (mul_le_mul_of_nonneg_left a (by norm_num)) w
      (h.state (by norm_num) (by norm_num)) z).1 hf hg).ofK
  · intro f hf hg
    exact ((Slit.hol_plate (D := fun x => height i x / 256)
      (ExactPrice.mon _) (ExactPrice.mon _) le_rfl h.aperture_pos.le
      (a.trans r) w (h.state (by norm_num) (by norm_num)) z).2 hf hg).ofK

end

end Dawn

/-! ### Dilation -/

section

omit [Request] [Design] [Forecast]

theorem narrow.smul {b a r} {q : K4} {d : K} (h : narrow b a q) (hd : ExactPrice r d) :
    narrow (r+b) a (d • q) := by
  refine ⟨hd.mul h.1, fun j hj => ?_⟩
  rw [Pi.smul_apply, add_assoc]
  exact hd.price.mul_high (h.2 j hj)

theorem narrow.bound {b a} {q : K4} (h : narrow b a q)
    {v} (hp : Price (-v) q) (hl : Low v q) (ha : 0 ≤ a) : |b| ≤ v :=
  abs_le.mpr ⟨(hp 0).le h.1.low, Price.le (fun j =>
    if hj : j = 0 then hj.symm ▸ h.1.price
    else (h.2 j hj).price.mono (le_add_of_nonneg_right ha)) hl⟩

private theorem cone_smul {q : K4} {d : K} {r a D : ℝ} (ha : 0 ≤ a) (hd : ExactPrice D d)
    (size : D = 0 ∨ ∃ v, Price (-v) q ∧ Low v q ∧ |D| + v ≤ r) :
    (∃ b, |b| ≤ r ∧ narrow b a (d • q)) ↔
    (∃ b, |b| ≤ r ∧ narrow b a q) := by
  constructor
  · rintro ⟨b, hb, hn⟩
    have g := hn.smul hd.inv
    rw [inv_smul_smul₀ hd.ne_zero] at g
    refine ⟨_, ?_, g⟩
    rcases size with rfl|⟨v, hp, hl, hv⟩
    · simpa
    · linarith only [g.bound hp hl ha, abs_nonneg D, hv]
  · rintro ⟨b, hb, hn⟩
    refine ⟨_, ?_, hn.smul hd⟩
    rcases size with rfl|⟨v, hp, hl, hv⟩
    · simpa
    · linarith only [abs_add_le D b, hn.bound hp hl ha, hv]

end

namespace Dawn

local notation "θ" => K.smoothTransition

variable {i : Issue} (h : Dawn i) {φ : Rotate.Map}
include h

theorem height_lift (haz : ∃ a b, φ.iso = .az a b) (z : Phase 4) (d : K) :
    height i (φ.lift d z).1 = height i z.1 := by
  obtain ⟨a, b, e⟩ := haz
  dsimp only [Rotate.Map.lift]
  rw [e, h.az]

theorem q_lift (haz : ∃ a b, φ.iso = .az a b)
    {z : Phase 4} (cl : close i 500 z.1) (d : K) :
    q i (φ.lift d z) = d • q i z := by
  obtain ⟨a, b, e⟩ := haz
  unfold q Slit.cov
  dsimp only [Rotate.Map.lift]
  rw [e, h.axes_az a b cl, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.transpose_mul, Matrix.mul_assoc, (Rotate.Iso.az a b).orth, Matrix.mul_one]

private theorem q_price {z : Phase 4} (cl : close i 500 z.1)
    (hp : Price (-scale i) z.2) (hl : Low (scale i) z.2) :
    Price (-(4*scale i)) (q i z) ∧ Low (4*scale i) (q i z) := by
  have f := h.fit cl
  constructor
  · exact (f.price.transposeZ.mulVec hp).mono (by linarith only [h.pitch_le, h.scale_pos])
  · rintro ⟨r, hr, hq⟩
    exact hl ((f.price_covector hq).high (by linarith only [h.pitch_le, hr]))

theorem move (haz : ∃ a b, φ.iso = .az a b)
    {z : Phase 4} {d} (hd : Dilation i d z.2) :
    φ.lift d z ∈ zone i ↔ z ∈ zone i := by
  have ec : close i 200 (φ.lift d z).1 ↔ close i 200 z.1 := by
    rw [h.close_iff, h.close_iff, h.height_lift haz]
  rw [h.zone_iff, h.zone_iff, ec]
  by_cases cl : close i 200 z.1
  · have cl' := h.close_mono cl (show (200:K) ≤ 500 by norm_num)
    rw [and_iff_right cl, and_iff_right cl, h.q_lift haz cl']
    rcases hd with rfl|rfl|⟨hp, hl, D, hd, hD⟩
    · rw [one_smul]
    · exact cone_smul h.aperture_pos.le ExactPrice.one.neg (.inl rfl)
    · have p := h.q_price cl' hp hl
      exact cone_smul h.aperture_pos.le hd (.inr ⟨_, p.1, p.2,
        by linarith only [h.scale_pos, h.scale_small, hD]⟩)
  · simp [cl]

private theorem dilution (haz : ∃ a b, φ.iso = .az a b)
    {z : Phase 4} {d} (hd : Dilation i d z.2)
    {R S : ℝ} (hr : radial i ≤ R) (hs : 0 ≤ S)
    {n : K} (lo : 1 ≤ n) (hi : n ≤ 256) :
    let x := height i z.1 / n
    let y := q i z
    let v := q i (φ.lift d z)
    Slit.plate θ (mon R) (mon S) x v = Slit.plate θ (mon R) (mon S) x y ∧
    Slit.reciprocal θ (mon R) (mon S) x v =
      d⁻¹ * Slit.reciprocal θ (mon R) (mon S) x y := by
  dsimp only
  by_cases e : Slit.clip θ (height i z.1 / n) = 0
  · simp only [Slit.plate, Slit.reciprocal, e, zero_mul, mul_zero, and_self]
  have cl := h.close_div lo hi _ (Slit.clip_bound e)
  rw [h.q_lift haz cl]
  rcases hd with rfl|rfl|⟨hp, hl, D, hd, hD⟩
  · simp
  · simp [Slit.plate_neg, Slit.reciprocal_neg]
  · have p := h.q_price cl hp hl
    exact Slit.plate_smul _ (ExactPrice.mon _) (ExactPrice.mon _) p.1 p.2 hs hd
      (by linarith only [h.scale_pos, h.scale_small, hD, hr])

theorem covariance (haz : ∃ a b, φ.iso = .az a b)
    {z : Phase 4} {d} (hd : Dilation i d z.2) :
    i.haze.χ (φ.lift d z) = i.haze.χ z ∧
      i.haze.s (φ.lift d z) = d⁻¹ • i.haze.s z := by
  dsimp only [Issue.haze]
  rw [h.height_lift haz, KC.smul_def, ← KC.ofK_mul]
  have hp := h.aperture_pos.le
  exact ⟨congrArg _ (h.dilution haz hd le_rfl
      (mul_nonneg (by norm_num) hp) (by norm_num) (by norm_num)).1,
    congrArg _ (h.dilution haz hd (by linarith only [h.radial_pos])
      hp (by norm_num) (by norm_num)).2⟩

/-- Putting it together; we need printed data also for liftability. -/
theorem ready [ElemTheory] [ArcTheory] {r} (p : Printed i r) : i.haze.Ready i where
  toLight := h.toLight
  wide := h.wide
  move e hd := h.move e hd
  width_χ := ⟨p.χ.lifts, fun z => (h.holo z).1⟩
  width_s := ⟨p.s.lifts, fun z => (h.holo z).2⟩
  real_χ := funext fun _ => KC.conj_ofK _
  real_s := funext fun _ => KC.conj_ofK _
  price_χ _ := (Slit.price_plate ..).ofK
  price_s _ := by
    rw [neg_mul]
    exact (Slit.price_reciprocal (ExactPrice.mon _) ..).ofK
  off := h.off
  plateau := h.plateau
  reciprocal := h.reciprocal
  covariance e hd := h.covariance e hd
  arc := h.angular

end Dawn

/-! ## Rendering from a real geometric calculation -/

structure Backdrop where
  height : Vec ℝ → ℝ
  axes : Vec ℝ → Geo.Mat ℝ
  gram : ℝ
  r : ℝ
  s : ℝ

def Backdrop.q (b : Backdrop) (z : Vec ℝ × Vec ℝ) := (b.axes z.1)ᵀ *ᵥ z.2

def Backdrop.haze (b : Backdrop) : HazeR :=
  let u (z : Vec ℝ × Vec ℝ) : ℂ := (Slit.reciprocal Real.smoothTransition
    (b.r * b.r) b.s (b.height z.1 / 256) (b.q z) : ℝ)
  { χ := fun z => (Slit.plate Real.smoothTransition b.r (b.s * b.s)
      (b.height z.1 / 120) (b.q z) : ℝ)
    s := u
    factor := fun z => Complex.I * ↑(b.gram / 2) * u z }

structure Clear (i : Issue) (b : Hy Backdrop) : Prop where
  height : Models (height i) b.height
  axes : ModelsOn (axesAt i) b.axes {x | close i 500 x}
  gram : Reads (gram i) b.gram
  r : Reads (mon (radial i)) b.r
  s : Reads (mon (aperture i)) b.s

theorem clear_q {i : Issue} {b} (p : Clear i b) {z : Phase 4} {zr : Hy (Vec ℝ × Vec ℝ)}
    (hz : Reads z zr) (hx : close i 500 z.1) : Reads (q i z) (b.q zr) := by
  have m : Reads (axesAt i z.1)ᵀ (b.axes zr.1)ᵀ :=
    fun k j => p.axes hx hz.fst j k
  exact m.mulVec hz.snd

theorem printed {i : Issue} {b} (h : Dawn i) (p : Clear i b) : Printed i b.haze := by
  have r : Reads (mon (2 * radial i)) (b.r * b.r) := by
    rw [two_mul, mon_add]; exact p.r.mul p.r
  have s : Reads (mon (2 * aperture i)) (b.s * b.s) := by
    rw [two_mul, mon_add]; exact p.s.mul p.s
  have t : Models i.haze.s b.haze.s := by
    intro z hz zr hr
    exact (Slit.reads_plate r p.s (mon_pos _).ne' (mon_pos _).ne'
      ((p.height (Set.mem_univ _) hr.fst).div (Reads.ofNat 256) (by norm_num))
      (fun hc => clear_q p hr (h.close_div (by norm_num) le_rfl _ hc))).2.ofK
  refine ⟨?_, t, ?_⟩
  · intro z hz zr hr
    exact (Slit.reads_plate p.r s (mon_pos _).ne' (mon_pos _).ne'
      ((p.height (Set.mem_univ _) hr.fst).div (Reads.ofNat 120) (by norm_num))
      (fun hc => clear_q p hr (h.close_div (by norm_num) (by norm_num) _ hc))).1.ofK
  · intro z hz zr hr
    exact (Reads.I.mul ((p.gram.div (Reads.ofNat 2) two_ne_zero).ofK)).mul (t hz hr)

end Mic

theorem iris_of_dawn [ArcTheory] [ElemTheory]
    (b : Hall ℝ → Almanac ℝ → Backdrop)
    (hb : ∀ [Zoom] (i : Issue), i.Credible → Dawn i ∧ Clear i (b i.h₀ i.y₀)) : Iris := by
  have prints : Prints hazeR :=
    Classical.epsilon_spec (p := Prints) ⟨fun h y => (b h y).haze,
      fun i hc => printed (hb i hc).1 (hb i hc).2⟩
  exact ⟨fun hc => (hb _ hc).1.ready (prints _ hc), fun hc => prints _ hc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
