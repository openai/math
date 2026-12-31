module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

section

/-!
# Fixed coefficients and diagonal operators

Part of the corner recursion ([V] K3).

* **Background.** Smooth coefficients from the given lab (aligned)
  background solution, expressed in axis coordinates.
* **Axis derivative frame.** Convert scaled lab derivatives
  (also allowing translation).
* **Fixed rows and slots.** Define stationary data and diagonal
  operators on each face.

See `Ray` for transport and fixed phase. See `Pinion` for identification
of operators (indicial part, and outer ray transport); `Motion` for
their role in the recursion.
-/

/-! ## Background -/

open Veil ER
open scoped Accelerate Matrix.Norms.Elementwise

variable {h : Hub} {x : Pt} {G : Gauge} {t : ℝ}

namespace Hub
section
variable (h : Hub)

/-- Compact set of times in diamond closure. -/
def clocks : Set ℝ := {t | |t-h.t| ≤ h.R}

abbrev stone : Set Pt := diamond h.t h.R

end

theorem compact_clocks (h : Hub) : IsCompact h.clocks := isCompact_closedBall h.t h.R

theorem clocks_of_times (ht : t ∈ h.times) : t ∈ h.clocks :=
  (show |t-h.t| < h.R from ht).le

theorem stone_axial (ht : t ∈ h.clocks) : X.cons t 0 ∈ h.stone := by
  simpa [stone, diamond, radius, clocks] using ht

def phase (h : Hub) (B : Branch) : W := fun x => (h.chi B x : ℂ)

def toAxis (h : Hub) (x : Pt) : Mat 4 :=
  jac h.ax.localize (h.ax.lab x)

def jacField (h : Hub) (i s : Fin 4) : W := fun x => (h.toAxis x i s : ℂ)

namespace Good
open scoped Price

variable (hh : h.Good)
include hh

theorem pos : 0 < h.R := by price only [hh.b_nonneg, hh.b_small]

theorem ax_clock (ht : t ∈ h.clocks) : h.ax.GoodAt h.G t :=
  hh.heart.axis_short ht

theorem ax_lab (hx : x 0 ∈ h.clocks) :
    h.ax.GoodAt h.G (h.ax.lab x 0) := by rw [Axis.lab_time]; exact hh.ax_clock hx

theorem lab_reg (hx : x ∈ h.stone) : CAt ⊤ h.ax.lab x :=
  (hh.heart.axis_diamond hx).lab_reg

theorem toAxis_reg (hx : x ∈ h.stone) : CAt ⊤ h.toAxis x := by
  have s := (hh.ax_lab (diamond_time hx)).localize_reg
  apply CAt.mat_iff.mpr
  intro i j
  change CAt ⊤ (fun y => pd j h.ax.localize (h.ax.lab y) i) x
  exact contDiffAt_pi.mp
    (CAt.chain (s.pd j le_top) (hh.lab_reg hx)) i

theorem jac_reg (i s : Fin 4) : Regular G h.dom (h.jacField i s) :=
  Regular.inside h.dom_sub h.compact_diamond fun _ hx =>
    CAt.clm ((hh.toAxis_reg hx).entry i s) Complex.ofRealCLM

theorem bg_lab_reg (hx : x ∈ h.stone) (l : BG) :
    CAt ⊤ (fun y => h.bg y l) (h.ax.lab x) := by
  obtain ⟨_, g, a, t, f, _⟩ := (hh.base _ hx).self_of_nhds
  cases l with
  | bulk i => exact contDiffAt_pi.mp g i
  | port p =>
    cases p with
    | drive _ => exact CAt.const _
    | setting d =>
      cases d
      all_goals simp only [bg, Frozen.data, Data.mk]
      · exact contDiffAt_pi.mp a _
      · rename_i k i; exact contDiffAt_pi.mp (a.pd k le_top) i
      · exact t
      · exact contDiffAt_pi.mp f _

end Good

def backField (h : Hub) (l : BG) : W :=
  fun x => (h.bg (h.ax.lab x) l : ℂ)

theorem Good.back_reg (hh : h.Good) (l : BG) : Regular G h.dom (h.backField l) :=
  Regular.inside h.dom_sub h.compact_diamond fun _ hx =>
    CAt.clm (CAt.chain (hh.bg_lab_reg hx l) (hh.lab_reg hx)) Complex.ofRealCLM

end Hub

end

section

/-! ## Axis derivative frame

The same combinations occur in taking a leading term of a pencil,
in the diagonal operator on a new coefficient, and in comparing
with unit-scale fields in translated lab coordinates. We collect
the derivative geometry here.
-/

open ER Veil Filter Topology
open scoped Accelerate

def complexify (u : Pt → ℝ) : W := fun x => (u x : ℂ)

/-- Data encoding scaled lab differentiation. In `h.brush`, for
outer face: scale = radius, B the spatial rows of lab-to-axis Jacobian. -/
structure Brush where
  radius : Pt → ℝ
  scale : W
  B : Fin 3 → Fin 4 → W

/-- Scaled lab derivative. -/
def Brush.d (a : Brush) (s : Fin 4) (u : W) : W :=
  (if s = 0 then a.scale * Z a.radius 0 u else 0) +
    ∑ i, a.B i s * Z a.radius i.succ u

/-- Lab derivative-of-scale slot, via radial dependence (even when
scale itself vanishes at leading order). -/
def Brush.ds (a : Brush) (s : Fin 4) : W :=
  ∑ i, a.B i s * complexify (pd i.succ a.radius)

def Brush.qVar (a : Brush) (dχ : W) : Four W :=
  fun s => a.ds s * dχ + a.d s dχ

def Hub.brush (h : Hub) : Brush where
  radius := rad
  scale := complexify rad
  B i := h.jacField i.succ

def Hub.there (h : Hub) (p : Pt) (x : Pt) := h.ax.lab x + p

variable {h : Hub} {p x : Pt} {m : ℕ} {s : Fin 4} {u v : W}

/-- Correspondence with a possibly translated lab field. -/
structure Look (h : Hub) (p : Pt) (m : ℕ) (u v : W) : Prop where
  lab : ∀ x ∈ h.punct, CAt ⊤ v (h.there p x)
  eq : ∀ x ∈ h.punct, u x = (rad x : ℂ) ^ m * v (h.there p x)

namespace Hub.Good
variable (hh : h.Good) (p : Pt)
include hh

theorem home_there (hx : x ∈ h.dom) :
    h.home p (h.there p x) = x := by
  rw [Hub.home, Hub.there, add_sub_cancel_right]
  exact (hh.heart.axis_diamond (h.dom_sub hx)).localize_lab

theorem around (hx : x ∈ h.dom) : h.ax.GoodAt h.G ((h.there p x - p) 0) := by
  rw [Hub.there, add_sub_cancel_right]
  exact hh.ax_lab (diamond_time (h.dom_sub hx))

theorem there_home (hx : x ∈ h.dom) :
    ∀ᶠ y in 𝓝 (h.there p x), h.there p (h.home p y) = y := by
  have c : Continuous (fun y => (y - p) 0) := by fun_prop
  filter_upwards [c.continuousAt.eventually (hh.around p hx).near] with y hy
  rw [Hub.there, Hub.home, hy.lab_localize, sub_add_cancel]

theorem home_reg (hx : x ∈ h.dom) : CAt ⊤ (h.home p) (h.there p x) :=
  ContDiffAt.comp _ (f := fun y => y - p)
    (hh.around p hx).localize_reg (contDiffAt_id.sub contDiffAt_const)

theorem there_reg (hx : x ∈ h.dom) : CAt ⊤ (h.there p) x :=
  (hh.lab_reg (h.dom_sub hx)).add contDiffAt_const

theorem at_home {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Pt → F}
    (hx : x ∈ h.dom) (hu : CAt ⊤ u x) :
    CAt ⊤ (fun y => u (h.home p y)) (h.there p x) :=
  CAt.chain (by rwa [hh.home_there p hx]) (hh.home_reg p hx)

theorem via_home {S : Set Pt} (op : IsOpen S) (hx : x ∈ h.dom) (sx : x ∈ S) :
    ∀ᶠ y in 𝓝 (h.there p x), h.home p y ∈ S :=
  (hh.home_reg p hx).continuousAt.eventually
    (eventually_mem_set.mpr (op.mem_nhds (by rwa [hh.home_there p hx])))

theorem home_punct (hx : x ∈ h.punct) :
    ∀ᶠ y in 𝓝 (h.there p x), h.home p y ∈ h.punct :=
  hh.via_home p h.open_punct hx.1 hx

omit hh in
theorem home_clock (y : Pt) :
    pd s (fun z => h.home p z 0) y = if s = 0 then 1 else 0 := by
  let c := Axes.coord (E := Pt) 0
  have e : (fun z => h.home p z 0) = fun z => c (z + -p) := by
    funext z; rw [Hub.home, Axis.localize_time, sub_eq_add_neg]; rfl
  rw [e, pd, fderiv_comp_add_right, c.fderiv]
  exact (axis_apply s 0).trans (by simp [eq_comm])

omit hh in
private theorem home_jac (i : Fin 4) :
    pd s (h.home p) (h.there p x) i = h.toAxis x i s := by
  unfold Hub.there Hub.home
  simp only [sub_eq_add_neg, pd_comp_add_right, add_neg_cancel_right]
  rfl

theorem toAxis_clock (hx : x ∈ h.dom) (s : Fin 4) :
    h.toAxis x 0 s = if s = 0 then 1 else 0 := by
  rw [← home_jac 0, ← pd_apply s ((hh.home_reg 0 hx).diff le_top), home_clock]

theorem home_chain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Pt → F}
    (hx : x ∈ h.dom) (hu : CAt ⊤ u x) :
    pd s (fun y => u (h.home p y)) (h.there p x) =
      (if s = 0 then pd 0 u x else 0) + ∑ i : Fin 3, h.toAxis x i.succ s • pd i.succ u x := by
  have d := (hh.home_reg p hx).diff le_top
  rw [pd_comp s (by rw [hh.home_there p hx]; exact hu.diff le_top) d,
      hh.home_there p hx, Fin.sum_univ_succ]
  simp only [Axes.coord_pi, home_jac p, hh.toAxis_clock hx]
  split <;> simp

theorem home_scaled (hx : x ∈ h.dom) (hu : CAt ⊤ u x) :
    h.brush.d s u x =
      (rad x : ℂ) * pd s (fun y => u (h.home p y)) (h.there p x) := by
  rw [hh.home_chain p hx hu, mul_add, Finset.mul_sum]
  simp only [Brush.d, Hub.brush, Z_time, Z_space, Pi.add_apply, Finset.sum_apply]
  apply congrArg₂ (·+·)
  · split <;> simp [complexify]
  · apply Finset.sum_congr rfl; intro i _
    simp [Hub.jacField, mul_left_comm]

theorem home_rad (hx : x ∈ h.punct) :
    pd s (fun y => (rad (h.home p y) : ℂ)) (h.there p x) = h.brush.ds s x := by
  simp only [pd_ofReal, hh.home_chain p hx.1 (cat_rad hx.2), pd_rad_time]
  simp [Brush.ds, Hub.brush, Hub.jacField, complexify]

theorem at_home_rad (hx : x ∈ h.punct) :
    CAt ⊤ (fun y => (rad (h.home p y) : ℂ)) (h.there p x) :=
  (hh.at_home p hx.1 (cat_rad hx.2)).clm Complex.ofRealCLM

end Hub.Good

namespace Look

theorem cat (hh : h.Good) (l : Look h p m u v) (hx : x ∈ h.punct) : CAt ⊤ u x :=
  ((((cat_rad hx.2).clm Complex.ofRealCLM).pow m).mul
    (CAt.chain (l.lab x hx) (hh.there_reg p hx.1))).congr_of_eventuallyEq
    (by filter_upwards [h.open_punct.mem_nhds hx] with y hy using l.eq y hy)

theorem lab_germ (hh : h.Good) (l : Look h p m u v) (hx : x ∈ h.punct) :
    (fun y => u (h.home p y)) =ᶠ[𝓝 (h.there p x)]
      (fun y => (rad (h.home p y) : ℂ) ^ m * v y) := by
  filter_upwards [hh.home_punct p hx, hh.there_home p hx.1] with y hy e
  rw [l.eq _ hy, e]

theorem step (hh : h.Good) (l : Look h p m u v) (s : Fin 4) :
    Look h p (m+1) (h.brush.d s u - (m : W) * h.brush.ds s * u) (pd s v) where
  lab x hx := (l.lab x hx).pd s le_top
  eq x hx := by
    have dr := (hh.at_home_rad p hx).diff le_top
    rw [Pi.sub_apply, hh.home_scaled p hx.1 (l.cat hh hx), pd_congr s (l.lab_germ hh hx),
      pd_mul (f := fun y => (rad (h.home p y) : ℂ) ^ m) s (dr.pow m) ((l.lab x hx).diff le_top)]
    rw [pd_scalar s (hasDerivAt_pow m _) dr]
    rw [hh.home_rad p hx, hh.home_there p hx.1, Pi.mul_apply, Pi.mul_apply, l.eq x hx]
    cases m with
    | zero => simp
    | succ => rw [Pi.natCast_apply, Nat.add_sub_cancel]; ring

theorem step0 (hh : h.Good) (l : Look h p 0 u v) (s : Fin 4) :
    Look h p 1 (h.brush.d s u) (pd s v) := by simpa using l.step hh s
theorem step1 (hh : h.Good) (l : Look h p 1 u v) (s : Fin 4) :
    Look h p 2 (h.brush.d s u - h.brush.ds s * u) (pd s v) := by simpa using l.step hh s
theorem step2 (hh : h.Good) (l : Look h p 2 u v) (s : Fin 4) :
    Look h p 3 (h.brush.d s u - 2 * h.brush.ds s * u) (pd s v) := by simpa using l.step hh s

theorem same (l : Look h p 0 u v) (hx : x ∈ h.punct) : u x = v (h.there p x) := by
  simpa using l.eq x hx

theorem home (hh : h.Good) (p : Pt) (hu : COn ⊤ u h.punct) :
    Look h p 0 u (fun y => u (h.home p y)) :=
  ⟨fun x hx => hh.at_home p hx.1 (hu x hx), fun x hx => by simp [hh.home_there p hx.1]⟩

theorem amp (hh : h.Good) (p : Pt) (hu : COn ⊤ u h.punct) :
    Look h p 1 u (fun y => (rad (h.home p y))⁻¹ • u (h.home p y)) where
  lab x hx := hh.at_home p hx.1 (((cat_rad hx.2).inv hx.2.ne').smul (hu x hx))
  eq x hx := by
    have r : (rad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.2.ne'
    simp [hh.home_there p hx.1, mul_inv_cancel_left₀ r]

theorem replace_lab (l : Look h p m u v) {w : W}
    (ew : ∀ x ∈ h.punct, w =ᶠ[𝓝 (h.there p x)] v) : Look h p m u w :=
  ⟨fun x hx => (l.lab x hx).congr_of_eventuallyEq (ew x hx),
    fun x hx => by rw [(ew x hx).self_of_nhds]; exact l.eq x hx⟩

theorem radial (hh : h.Good) (p : Pt) (hu : COn ⊤ u h.punct) (s : Fin 4) :
    Look h p 0 (h.brush.ds s * u + h.brush.d s u)
      (pd s (fun y => (rad (h.home p y) : ℂ) * u (h.home p y))) := by
  have a x hx := hh.at_home_rad (x := x) p hx
  have b := (home hh p hu).lab
  refine ⟨fun x hx => CAt.pd ((a x hx).mul (b x hx)) s le_top, fun x hx => ?_⟩
  rw [pow_zero, one_mul, pd_mul s ((a x hx).diff le_top) ((b x hx).diff le_top),
    hh.home_rad p hx, hh.home_there p hx.1,
    Pi.add_apply, Pi.mul_apply, hh.home_scaled p hx.1 (hu x hx)]

theorem phase (hh : h.Good) (p : Pt) (hu : COn ⊤ u h.punct) (s : Fin 4) :
    Look h p 0 ((if s = 0 then 1 else 0) + h.brush.ds s * u + h.brush.d s u)
      (pd s (fun y => (h.home p y 0 : ℂ) + (rad (h.home p y) : ℂ) * u (h.home p y))) := by
  have a x (hx : x ∈ h.punct) :
      CAt ⊤ (fun y => h.home p y 0) (h.there p x) :=
    contDiffAt_pi.mp (hh.home_reg p hx.1) _
  have b x (hx : x ∈ h.punct) :
      CAt ⊤ (fun y => (rad (h.home p y) : ℂ) * u (h.home p y)) (h.there p x) :=
    (hh.at_home_rad p hx).mul ((home hh p hu).lab x hx)
  have c x (hx : x ∈ h.punct) :
      CAt ⊤ (fun y => (h.home p y 0 : ℂ)) (h.there p x) :=
    (a x hx).clm Complex.ofRealCLM
  refine ⟨fun x hx => CAt.pd ((c x hx).add (b x hx)) s le_top, fun x hx => ?_⟩
  rw [pow_zero, one_mul, pd_add s ((c x hx).diff le_top) ((b x hx).diff le_top),
    ← (radial hh p hu s).same hx, add_assoc]
  simp only [pd_ofReal, Hub.Good.home_clock]
  split <;> simp

end Look

end

/-! ## Fixed rows and slots for the indicial operators

`Plate` and its ink (background pencil): stationary data from
primal order zero. On the inner face, freeze geometry at axis;
the scale slot s is zero (positive-order scale), but p remains;
only spatial derivatives contribute to scaled lab derivatives in d.

Evaluate the pencil also on dual numbers (see `Face.paint`):
add single-harmonic perturbations at this background. `meanOp`,
`ampOp`, `phaseOp` read dual parts of the equations in the three
diagonal cases, varying respectively slow metric, amplitude, phase.
-/

open ER Veil Focus
open scoped Accelerate

namespace Face

def anchor : Face → Pt → Pt
  | .outer => id
  | .inner => fun x => X.cons (x 0) 0

def static (f : Face) (h : Hub) : Brush where
  radius := f.radius
  scale := match f with
    | .outer => complexify rad
    | .inner => 0
  B i s := h.jacField i.succ s ∘ f.anchor

def staticP : Face → W
  | .outer => 0
  | .inner => complexify (fun x => (rho x)⁻¹)

def staticBG (f : Face) (h : Hub) (l : BG) : W := h.backField l ∘ f.anchor

/-- Base phase coefficient to use in indicial solves.
On inner face need only match anchor branch near infinity. -/
def staticPhase (f : Face) (h : Hub) (B : Branch) : W :=
  match f with
  | .outer => h.phase B
  | .inner => fun _ => -B.sgn

end Face

/-- Static data. -/
structure Plate where
  brush : Brush
  p : W
  bg : BG → W

def Face.plate (f : Face) (h : Hub) : Plate :=
  ⟨f.static h, f.staticP, f.staticBG h⟩

def spinK (k : ℤ) (u : W) : W := (Complex.I * k) • u

namespace Plate

def bgBulk (P : Plate) : Ten W := fun l => P.bg (.bulk l)

def ink (P : Plate) (χ : W) : Pencil W :=
  pencil P.brush.d P.brush.ds (spinK 0) P.p
    (Ports.scale P.brush.scale (fun l => P.bg (.port l)))
    P.bgBulk (axisQ P.brush.d P.brush.ds χ) 0

end Plate

theorem quiet_pencil {R : Type*} [CommRing R] (D : Four (R → R)) (ds : Four R) (δ : R → R)
    (p : R) (port : Ports R) (G : Ten R) (q : Four R)
    (d : ∀ s, D s 0 = 0) (z : δ 0 = 0) :
    Pencil.Quiet (pencil D ds δ p port G q 0) := by
  constructor <;> funext <;>
    simp [Pencil.A, Pencil.A1, Pencil.A2, Pencil.dot, Pencil.ddot, Pencil.dot1, pencil, d, z]

theorem Brush.d_zero (b : Brush) (s : Fin 4) : b.d s 0 = 0 := by
  simp [Brush.d, Z_zero]

theorem Plate.quiet (P : Plate) (χ : W) : Pencil.Quiet (P.ink χ) :=
  quiet_pencil _ _ _ _ _ _ _ P.brush.d_zero (by simp [spinK])

def Brush.stroke (a : Brush) (k : ℤ)
    (port : Ports W) (G : Ten W) (dχ : W) (A : Ten W) : Pencil W :=
  pencil a.d a.ds (spinK k) 0 port G (a.qVar dχ) A

/- The pencil API over dual numbers would otherwise resynthesize
these ring and algebra instances quite often (and they are expensive).
Cache for the specific coefficient space here. -/

namespace FieldCache
@[reducible] scoped instance (priority := high) : CommRing (DualNumber W) := inferInstance
@[reducible] scoped instance (priority := high) : Algebra ℚ (DualNumber W) := inferInstance
end FieldCache

open scoped FieldCache

namespace Face

variable (f : Face) (h : Hub)

def paint (χ : W) (k : ℤ) (G : Ten W) (dχ : W) (A : Ten W) :
    Pencil (DualNumber W) :=
  withVar ((f.plate h).ink χ) ((f.static h).stroke k 0 G dχ A)

def meanOp (u : Ten W) : Ten W := fun l =>
  (Pencil.wave (f.paint h (f.staticPhase h .incoming) 0 u 0 0) l).snd

def ampOp (B : Branch) (k : ℤ) (u : Ten W) : Ten W := fun l =>
  (Pencil.wave (f.paint h (f.staticPhase h B) k 0 0 u) l).snd

def phaseOp (B : Branch) (u : W) : W :=
  (Pencil.eik (f.paint h (f.staticPhase h B) 0 0 u 0)).snd

end Face

namespace Hub

def innerMetric (h : Hub) : Ten W := (Face.inner.plate h).bgBulk

def innerDet (h : Hub) : W := fun x => Raw.det (fun l => h.innerMetric l x)

/-- Diagonal natural lab derivative at a harmonic. -/
def light (h : Hub) (k : ℤ) (s : Fin 4) (u : W) : W :=
  (if s = 0 then spinK k u else 0) + ∑ i, (Face.inner.static h).B i s * pd i.succ u

def lightInput (h : Hub) (k : ℤ) (u : Ten W) : Inp W :=
  Inp.mk u (fun s i => h.light k s (u i))
    (fun s t i => h.light k s (h.light k t (u i))) 0

end Hub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
