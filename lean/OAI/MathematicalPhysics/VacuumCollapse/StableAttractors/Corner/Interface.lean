module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Planet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI

-- internal

/-!
# Interface with unit scaling

Compare the outer face pencils, through any tick, to lab-frame
formulas with unit scale. Off the axis; allows translation in case
of echo. [V] §K. Results: `OuterSmooth.wave`, `OuterSmooth.eik`.
Also: some API for reading off the fields, smoothness and estimates.

We check the coefficient change of scale on each pencil slot, via
`Look` in `Plate` (through scaled derivatives). That is, at a point,
as a series through this tick, we get the abstract `Pencil.scale`
transformation with factor the spatial radius. Then use the abstract
pencil homogeneity for both equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

noncomputable section

open ER Veil Focus Focus.Rows Topology

variable {h : Hub}

section

variable {x : Pt}

public theorem Hub.Good.home_lab (hh : h.Good) (hx : x ∈ h.dom) (p : Pt) :
    h.home p (h.ax.lab x + p) = x := /-impl-/
  hh.home_there p hx

public theorem Hub.Good.home_germ (hh : h.Good) (hx : x ∈ h.dom) (p : Pt) :
    CAt ⊤ (h.home p) (h.ax.lab x + p) ∧
      ∀ᶠ y in 𝓝 (h.ax.lab x + p), h.ax.lab (h.home p y) + p = y := /-impl-/
  ⟨hh.home_reg p hx, hh.there_home p hx⟩

public theorem Coil.coef_mix (h : Hub) (c : Coil) (f : Face) (i : Tone) (x : Pt) :
    coef i (c.mix h f) x =
      f.cut h x • coef i (c.chi f .incoming) x +
        (1 - f.cut h x) • coef i (c.chi f .outgoing) x := /-impl-/ by
  simp [Coil.mix, sub_mul, Face.const, coef_C_mul, sub_smul]

public theorem Hub.Good.mix_ray (hh : h.Good) (hx : x ∈ h.punct) {B : Branch}
    (hc : h.label B x ∈ h.cap (1/4)) (c : Coil) (i : Tone) :
    coef i (c.mix h .outer) =ᶠ[𝓝 x] coef i (c.chi .outer B) := /-impl-/ by
  have s := hh.selector_germ B hx.2 ((hh.small_ap hx hc).trans (by norm_num))
  filter_upwards [s] with y hy
  rw [Coil.coef_mix, Face.cut, hy]
  cases B <;> simp

public theorem Hub.Good.lab_ray (hh : h.Good) (hx : x ∈ h.punct) {B : Branch}
    (hc : h.label B x ∈ h.cap (1/4)) (c : Coil) (p : Pt) (i : Tone) :
    coef i (c.labΦ h p none) =ᶠ[𝓝 (h.ax.lab x + p)] coef i (c.labΦ h p (some B)) := /-impl-/ by
  have t : Filter.Tendsto (h.home p) (𝓝 (h.ax.lab x + p)) (𝓝 x) := by
    have := (hh.home_germ hx.1 p).1.continuousAt
    rwa [ContinuousAt, hh.home_lab hx.1] at this
  filter_upwards [t.eventually (hh.mix_ray hx hc c i)] with y e
  simp [Coil.labΦ, Coil.choice, e]

end

public theorem Coil.Spec.outerSmooth {r s : Set Tick} {K : Scale} {c : ℋ Coil} {z : Tick}
    (hc : Spec h K c r s) (hz : ∀ i, i ≤ z → i ∈ r) :
    Ev (OuterSmooth h c z) := /-impl-/ by
  have s : Set.Finite {i : Tone | i.tick ≤ z} :=
    (Tone.through z.n).finite_toSet.subset fun _ hi => Tone.mem_through.mpr hi.1
  have g : Ev (∀ l i, i.tick ≤ z → COn ⊤ (coef i (c (.bg l))) h.dom) :=
    Filter.eventually_all.mpr fun l => (Filter.eventually_all_finite s).mpr fun i hi =>
      ((hc.bg i (hz _ hi)).regular l).cOn
  have f : Ev (∀ l i, i.tick ≤ z → COn ⊤ (coef i (c (.front .outer l))) h.punct) :=
    Filter.eventually_all.mpr fun l => (Filter.eventually_all_finite s).mpr fun i hi =>
      ((hc.outer i (hz _ hi)).ph l).smooth
  evt [g, f]
  exact ⟨fun l i hi x hx => g l i hi x hx.1, f⟩

-- begin internal

namespace Conversion
open scoped Accelerate

variable (hh : h.Good)

/-! ## Comparing unit-scaled and axial pencils -/

theorem coef_D (i : Tone) (s : Fin 4) (u : Sheet) :
    coef i (Face.outer.D h s u) = h.brush.d s (coef i u) := by
  simp only [Face.D, Face.scale, Face.B, Face.ofSmooth, id_eq, Face.const,
    coef_add, coef_sum, coef_C_mul, apply_ite (coef i), coef_zero, coef_sdiff,
    Brush.d, Z_time, Z_space]
  rfl

theorem ds (s : Fin 4) :
    Face.outer.ds h s = C (h.brush.ds s) := by
  simp only [Face.ds, Face.B, Face.ofSmooth, Face.const,
    Brush.ds, id_eq, map_sum, map_mul]; rfl

variable {c : Coil} {z : Tick} (hc : OuterSmooth h c z)
variable {i : Tone} (hi : i.tick ≤ z)

include hc hi in
theorem smooth_choice (B : Option Branch) :
    COn ⊤ (coef i (c.choice h B)) h.punct := by
  have χ (b) : COn ⊤ (coef i (c.chi .outer b)) h.punct := hc.field _ i hi
  cases B with
  | some b => exact χ b
  | none =>
    rw [Coil.choice, funext (Coil.coef_mix h c .outer i)]
    intro x hx
    have s : CAt ⊤ (Face.outer.cut h) x := cat_selector hx.2
    exact (s.smul (χ _ x hx)).add ((contDiffAt_const.sub s).smul (χ _ x hx))

/-- Corresponding coefficients through a frame translation. -/
def Pair (h : Hub) (p : Pt) (i : Tone) (m : ℕ) (u v : Sheet) : Prop :=
  Look h p m (coef i u) (coef i v)

namespace Pair
variable {p : Pt} {u v : Sheet}
include hh

theorem D (hu : Pair h p i 0 u v) (s : Fin 4) :
    Pair h p i 1 (Face.outer.D h s u) (Focus.sdiff s v) := by
  rw [Pair, coef_D]
  exact Look.step0 hh hu s

theorem two (hu : Pair h p i 1 u v) (s : Fin 4) :
    Pair h p i 2 (Face.outer.D h s u - Face.outer.ds h s * u) (Focus.sdiff s v - 0 * v) := by
  rw [Pair, coef_sub, coef_D, ds, coef_C_mul, zero_mul, sub_zero]
  exact Look.step1 hh hu s

theorem three (hu : Pair h p i 2 u v) (s : Fin 4) :
    Pair h p i 3
      (Face.outer.D h s u - 2 * Face.outer.ds h s * u) (Focus.sdiff s v - 2 * 0 * v) := by
  rw [Pair, coef_sub, coef_D, ds, ← map_ofNat C 2, ← map_mul, coef_C_mul,
    mul_zero, zero_mul, sub_zero]
  exact Look.step2 hh hu s

omit hh in
theorem ang {m : ℕ} (hu : Pair h p i m u v) : Pair h p i m (angDer u) (angDer v) := by
  rw [Pair, coef_angDer, coef_angDer]
  refine ⟨fun x hx => contDiffAt_const.smul (hu.lab x hx), fun x hx => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, hu.eq x hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

end Pair

variable (p : Pt) (B : Option Branch)

def axial (c : Coil) (h : Hub) (B : Option Branch) : Pencil Sheet :=
  c.ink h .outer (c.choice h B)

include hh hc hi

theorem q (s : Fin 4) :
    Pair h p i 0
      (axisQ (Face.outer.D h) (Face.outer.ds h) (c.choice h B) s)
      (Focus.sdiff s (c.labΦ h p B)) := by
  rw [Pair, axisQ, coef_add, coef_add, ds, coef_C_mul, coef_D, coef_sdiff]
  have u := smooth_choice hc hi B
  have e : coef i (c.labΦ h p B) = fun y =>
      (if i = 0 then ((h.home p y) 0 : ℂ) else 0) +
      (rad (h.home p y) : ℂ) * coef i (c.choice h B) (h.home p y) := rfl
  rw [e, apply_ite (coef i)]
  by_cases hz : i = 0
  · simpa [coef_one, hz] using Look.phase hh p u s
  · simpa [coef_one, hz] using Look.radial hh p u s

theorem port (j : Port) :
    Pair h p i j.weight ((axial c h B) (.port j)) ((c.labPen h p B) (.port j)) := by
  change Pair _ _ _ _ ((C (complexify rad)) ^ j.weight * c.port j) (c.labPort h p j)
  rw [Pair, ← map_pow, coef_C_mul]
  have look := Look.home hh p (hc.bg (.port j) i hi)
  refine ⟨look.lab, fun x hx => ?_⟩
  change (rad x : ℂ) ^ _ * _ = (rad x : ℂ) ^ _ * _
  exact congrArg (_ * ·) (look.same hx)

theorem slots (j : Slot) (hj : j ≠ .p) :
    Pair h p i j.weight (axial c h B j) (c.labPen h p B j) := by
  have G (l) : Pair h p i 0 (c.slow .outer l) (c.labG h p l) :=
    Look.home hh p (u := coef i (c.slow .outer l)) fun x hx =>
      (hc.bg (.bulk l) i hi x hx).add (hc.field (.sing l) i hi x hx)
  have A (l) : Pair h p i 1 (c.amp .outer l) (c.labA h p l) :=
    Look.amp hh p (hc.field (.amp l) i hi)
  cases j with
  | p => contradiction
  | port j => exact port hh hc hi p B j
  | G l => exact G l
  | G1 s l => exact (G l).D hh s
  | G2 s t l => exact ((G l).D hh t).two hh s
  | q s => exact q hh hc hi p B s
  | q1 s t => exact (q hh hc hi p B t).D hh s
  | A l => exact A l
  | A1 s l => exact (A l).two hh s
  | A2 s t l => exact ((A l).two hh t).three hh s
  | dot l => exact (A l).ang
  | ddot l => exact (A l).ang.ang
  | dot1 s l => exact ((A l).two hh s).ang

variable {x : Pt} (hx : x ∈ h.punct)

def zoom (x : Pt) (P : Pencil (Rows ℂ)) :=
  P.scale (C (rad x : ℂ)) (C ((rad x : ℂ)⁻¹))

omit hi
include hx

theorem match_zoom (j : Slot) :
    EqThrough z ((axial c h B).map (atPtHom x) j)
      (zoom x ((c.labPen h p B).map (atPtHom (h.there p x))) j) := by
  intro i hi
  rw [zoom, Pencil.scale]
  split
  · subst j
    change coef i ((period : Sheet) * C (fun x => (↑((rad x)⁻¹) : ℂ))) x =
      coef i (C ((rad x : ℂ)⁻¹) * atPtHom (h.there p x) period)
    rw [mul_comm, coef_C_mul, coef_C_mul, coef_atPtHom, Pi.mul_apply]
    rw [Complex.ofReal_inv]
    simp only [period, coef_oneAt]
    split <;> rfl
  · rw [← map_pow, coef_C_mul]
    exact Look.eq (slots hh hc hi p B _ ‹_›) x hx

end Conversion
open Conversion

-- end internal

section
variable {c : Coil} {z : Tick} {x : Pt} {i : Tone}

/-- The outer wave residual on the diamond is the lab one times radius
squared, through the tick in question. -/
public theorem OuterSmooth.wave (hh : h.Good) (hc : OuterSmooth h c z)
    (hi : i.tick ≤ z) (hx : x ∈ h.punct) (p : Pt) (l : IdS) :
    coef i (c.outerWave h l) x =
      rad x ^ 2 • coef i ((c.labPen h p none).wave l) (h.ax.lab x + p) := /-impl-/ by
  have e := Pencil.wave.polyrel (EqThrough.poly z)
    (fun _ => (axial c h none).map (atPtHom x))
    _ (match_zoom hh hc p none hx) l i hi
  have u : C (rad x : ℂ) * C ((rad x : ℂ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.2.ne'), map_one]
  rw [← Pencil.map_wave, zoom, Pencil.scale_wave _ u,
    Pi.smul_apply, smul_eq_mul, ← map_pow, coef_C_mul, ← Pencil.map_wave,
    coef_atPtHom, coef_atPtHom] at e
  rw [Complex.real_smul, Complex.ofReal_pow]
  exact e

/-- No scaling for eikonal. -/
public theorem OuterSmooth.eik (hh : h.Good) (hc : OuterSmooth h c z)
    (hi : i.tick ≤ z) (hx : x ∈ h.punct) (p : Pt) (B : Branch) :
    coef i (c.eik h .outer B) x =
      coef i ((c.labPen h p (some B)).eik) (h.ax.lab x + p) := /-impl-/ by
  have e := Pencil.eik.polyrel (EqThrough.poly z)
    (fun _ => (axial c h (some B)).map (atPtHom x))
    _ (match_zoom hh hc p (some B) hx) i hi
  rw [← Pencil.map_eik, zoom, Pencil.scale_eik, ← Pencil.map_eik, coef_atPtHom, coef_atPtHom] at e
  exact e

end

/-! ### Outer coefficient estimates -/

variable {G : Gauge} {n : ℕ} {u : ℋ W}

public theorem PH.outer_cn (hu : PH G h .outer n u) (hh : h.Good) (ε : ℝ) (he : 0 < ε) :
    CN G h.punct (fun x => rad x ^ (-(n:ℝ)/4-ε)) u := /-impl-/
  hu.expansion.outer_cn' hh he

public theorem PH.outer_cn_full (hu : PH G h .outer n u) (hh : h.Good) (ε : ℝ) (he : 0 < ε) :
    Ev ((fun v : W => CN ordinary h.punct (fun x => rad x ^ (-(n:ℝ)/4-ε)) v) u) := /-impl-/
  hu.full.mono fun s => Expansion.outer_cn' s hh he

public theorem PH.away (hu : PH G h .outer n u) (hh : h.Good) {e : ℝ} (he : 0 < e) :
    Regular G {x ∈ h.punct | e ≤ rad x} u := /-impl-/
  ⟨hu.expansion.away' hh he, hu.full.mono fun s => Expansion.away' s hh he⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
