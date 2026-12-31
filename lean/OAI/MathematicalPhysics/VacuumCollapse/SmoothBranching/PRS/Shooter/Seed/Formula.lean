module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksShooterSeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo

/-!
# Volterra reduction for primary shots

PRS I.B/C, primary interior upgrade.

Using the potential coordinate x=−q (cf. `Launch.yin`), we can reduce
to an integral equation, locally away from the horizon x=0. Transport
from the turn gives the exact root-brightness formula. In the radial system
we use a primitive of bounded density, and the lock momentum constraint,
the latter transformed to an energy integral. This avoids an unbounded
turn kernel in the energy integrand, which is useful also in the thin-pulse
limit.

Write the formulas already in complexified form. We will use holomorphicity
on amplitude slices; the energy tests and turn points can stay real.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Function
open scoped Topology FastInstances FastInstances.Normed

open scoped RealArith
open Sphere Sphere.Shooting

/-! ## Holomorphic families with auxiliary continuous parameters -/

section

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

abbrev Domain := TopologicalSpace.Opens ℂ

structure Fam (A : Domain) (s : Set X) (f : ℂ → X → E) : Prop where
  cont : ContinuousOn (uncurry f) ((A : Set ℂ) ×ˢ s)
  diff : ∀ x ∈ s, DifferentiableOn ℂ (fun a => f a x) A

variable {A : Domain} {s : Set X}

namespace Fam

lemma row {f : ℂ → X → E} (hf : Fam A s f) {a : ℂ} (ha : a ∈ A) : ContinuousOn (f a) s :=
  hf.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ha, hx⟩)

lemma fixed {g : X → E} (hg : ContinuousOn g s) : Fam A s (fun _ => g) :=
  ⟨hg.comp continuousOn_snd (fun _ h => h.2), fun _ _ => differentiableOn_const _⟩

lemma real {g : X → ℝ} (hg : ContinuousOn g s) : Fam A s (fun _ x => (g x : ℂ)) :=
  fixed (Complex.continuous_ofReal.comp_continuousOn hg)

lemma const {c : E} : Fam A s (fun _ _ => c) := fixed continuousOn_const

lemma over {f : ℂ → E} (hf : DifferentiableOn ℂ f A) : Fam A s (fun a _ => f a) :=
  ⟨hf.continuousOn.comp continuousOn_fst (fun _ h => h.1), fun _ _ => hf⟩

lemma prod {f : ℂ → X → E} {g : ℂ → X → F} (hf : Fam A s f) (hg : Fam A s g) :
    Fam A s (fun a x => (f a x, g a x)) :=
  ⟨hf.cont.prodMk hg.cont, fun x hx => (hf.diff x hx).prodMk (hg.diff x hx)⟩

lemma fst {f : ℂ → X → E × F} (hf : Fam A s f) :
    Fam A s (fun a x => (f a x).1) :=
  ⟨hf.cont.fst, fun x hx => (hf.diff x hx).fst⟩

lemma snd {f : ℂ → X → E × F} (hf : Fam A s f) :
    Fam A s (fun a x => (f a x).2) :=
  ⟨hf.cont.snd, fun x hx => (hf.diff x hx).snd⟩

lemma comp {f : ℂ → Y → E} {g : X → Y} {t : Set Y} (hf : Fam A t f)
    (hg : ContinuousOn g s) (ht : MapsTo g s t) :
    Fam A s (fun a x => f a (g x)) :=
  ⟨hf.cont.comp (continuousOn_fst.prodMk (hg.comp continuousOn_snd (fun _ h => h.2)))
    (fun _ h => ⟨h.1, ht h.2⟩), fun _ hx => hf.diff _ (ht hx)⟩

lemma eval {f : ℂ → Y → E} {g : X → Y} (hf : Fam A univ f) (hg : ContinuousOn g s) :
    Fam A s (fun a x => f a (g x)) :=
  hf.comp hg (mapsTo_univ _ _)

variable {f g : ℂ → X → ℂ}

lemma add (hf : Fam A s f) (hg : Fam A s g) :
    Fam A s (fun a x => f a x + g a x) :=
  ⟨hf.cont.add hg.cont, fun x hx => (hf.diff x hx).add (hg.diff x hx)⟩

lemma sub (hf : Fam A s f) (hg : Fam A s g) :
    Fam A s (fun a x => f a x - g a x) :=
  ⟨hf.cont.sub hg.cont, fun x hx => (hf.diff x hx).sub (hg.diff x hx)⟩

lemma mul (hf : Fam A s f) (hg : Fam A s g) :
    Fam A s (fun a x => f a x * g a x) :=
  ⟨hf.cont.mul hg.cont, fun x hx => (hf.diff x hx).mul (hg.diff x hx)⟩

lemma neg (hf : Fam A s f) :
    Fam A s (fun a x => - f a x) :=
  ⟨hf.cont.neg, fun x hx => (hf.diff x hx).neg⟩

lemma inv (hf : Fam A s f) (hn : ∀ a ∈ A, ∀ x ∈ s, f a x ≠ 0) :
    Fam A s (fun a x => (f a x)⁻¹) :=
  ⟨hf.cont.inv₀ (fun _ h => hn _ h.1 _ h.2), fun x hx =>
    (hf.diff x hx).inv (fun _ ha => hn _ ha _ hx)⟩

lemma exp (hf : Fam A s f) :
    Fam A s (fun a x => Complex.exp (f a x)) :=
  ⟨hf.cont.cexp, fun x hx => (hf.diff x hx).cexp⟩

lemma sq (hf : Fam A s f) :
    Fam A s (fun a x => f a x ^ 2) :=
  ⟨hf.cont.pow 2, fun x hx => (hf.diff x hx).pow 2⟩

open Metric intervalIntegral

private lemma cont_integral {l r : ℝ} {k : X → ℝ → ℂ}
    (hk : ContinuousOn (uncurry k) (s ×ˢ uIcc l r)) :
    ContinuousOn (fun x => ∫ t in l..r, k x t) s := by
  have i (x : X) (hx : x ∈ s) : IntervalIntegrable (k x) volume l r :=
    (hk.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable
  intro x hx
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let δ := ε / (|r-l| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v, hv, h⟩ := isCompact_uIcc.mem_uniformity_of_prod hk hx (dist_mem_uniformity hδ)
  filter_upwards [self_mem_nhdsWithin, hv] with y hy hy'
  rw [dist_eq_norm, ← integral_sub (i _ hy) (i _ hx)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans_lt ?_
  · intro t ht
    rw [← dist_eq_norm]
    exact le_of_lt (h y hy' _ (uIoc_subset_uIcc ht))
  · unfold δ
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    rarith [hε]

lemma integral {l r : ℝ} {k : ℂ → X → ℝ → ℂ} (h : l ≤ r)
    (hk : Fam A (s ×ˢ Icc l r) (fun a p => k a p.1 p.2)) :
    Fam A s (fun a x => ∫ t in l..r, k a x t) := by
  rw [← uIcc_of_le h] at hk
  constructor
  · apply cont_integral (k := fun p : ℂ × X => k p.1 p.2)
    exact hk.cont.comp (continuousOn_fst.fst.prodMk
      (continuousOn_fst.snd.prodMk continuousOn_snd)) (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  · intro x hx
    apply Holo.interval A.isOpen _ (fun t ht => hk.diff (x, t) ⟨hx, ht⟩)
    exact hk.cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      (fun _ h => ⟨h.1, hx, h.2⟩)

end Fam
end

/-! ## Ray primitive -/

abbrev Vec := ℂ × ℂ
/-- Trial pair k, l as a function of x. -/
abbrev Trail := ℝ → Vec

structure Clear (g : Trail) : Prop where
  cont : Continuous g
  ne : ∀ x, (g x).1 ≠ 0

structure Hol (A : Domain) (g : ℂ → Trail) : Prop where
  fam : Fam A univ g
  ne : ∀ a ∈ A, ∀ x, (g a x).1 ≠ 0

lemma Clear.hol {g : Trail} (h : Clear g) : Hol ⊤ (fun _ => g) :=
  ⟨.fixed h.cont.continuousOn, fun _ _ => h.ne⟩

abbrev unit := Icc (0:ℝ) 1

/-- Ray from an observation (x, u) back towards the turn. Use a quadratic
parametrization at the observation, convenient for weight estimates. -/
def rayX (x u t : ℝ) := x + u^2 * (t^2 * (2-t^2)) / 2
def rayZ (e u t : ℝ) := e + (1-t^2)*u

def coeff (e u t : ℝ) := -(2*t*u) / rayZ e u t
def clock (g : Trail) (x e u t : ℝ) : ℂ :=
  (coeff e u t : ℂ) * (g (rayX x u t)).1⁻¹

/-- Multiplier *from turn to observation*. This uses the ray parametrization
in the reverse direction; the log derivative in t of the root brightness is
−clock. -/
def factor (g : Trail) (x e u : ℝ) : ℂ :=
  Complex.exp (∫ t in (0:ℝ)..1, clock g x e u t)

def Live (e u : ℝ) := 0 < e ∧ 0 < e+u

variable {x z u e t : ℝ}

lemma tsq (ht : t ∈ unit) : 0 ≤ 1-t^2 := by rarith [ht.1*ht.2, ht.2]

lemma rayX_gain (ht : t ∈ unit) : x + u^2*t^2/2 ≤ rayX x u t := by
  unfold rayX
  rarith [sq_nonneg (u*t) * tsq ht]

lemma rayX_ge (ht : t ∈ unit) : x ≤ rayX x u t :=
  le_trans (by rarith [sq_nonneg (u*t)]) (rayX_gain ht)

lemma Live.pos (h : Live e u) (ht : t ∈ unit) : 0 < rayZ e u t := by
  unfold rayZ
  rcases le_total 0 u with hu|hu
  · rarith [h.1, tsq ht*hu]
  · rarith [h.2, sq_nonneg t*hu]

variable {X : Type} [TopologicalSpace X] {s : Set X} {A : Domain}

lemma top_mem : (0 : ℂ) ∈ (⊤ : Domain) := trivial

section
variable {g : ℂ → Trail} {x e u t : X → ℝ}

lemma cont_rayX (hx : ContinuousOn x s) (hu : ContinuousOn u s)
    (ht : ContinuousOn t s) : ContinuousOn (fun i => rayX (x i) (u i) (t i)) s :=
  hx.add (((hu.pow 2).mul ((ht.pow 2).mul (continuousOn_const.sub (ht.pow 2)))).div_const _)

lemma cont_rayZ (he : ContinuousOn e s) (hu : ContinuousOn u s)
    (ht : ContinuousOn t s) : ContinuousOn (fun i => rayZ (e i) (u i) (t i)) s :=
  he.add ((continuousOn_const.sub (ht.pow 2)).mul hu)

lemma cont_coeff (he : ContinuousOn e s) (hu : ContinuousOn u s)
    (ht : ContinuousOn t s) (h : ∀ i ∈ s, 0 < rayZ (e i) (u i) (t i)) :
    ContinuousOn (fun i => coeff (e i) (u i) (t i)) s :=
  ((continuousOn_const.mul ht).mul hu).neg.div (cont_rayZ he hu ht)
    (fun i hi => (h i hi).ne')

lemma Hol.inv (hg : Hol A g) (hx : ContinuousOn x s) :
    Fam A s (fun a i => (g a (x i)).1⁻¹) :=
  (hg.fam.fst.eval hx).inv (fun _ ha _ _ => hg.ne _ ha _)

lemma Hol.clock (hg : Hol A g) (hx : ContinuousOn x s) (he : ContinuousOn e s)
    (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (h : ∀ i ∈ s, 0 < rayZ (e i) (u i) (t i)) :
    Fam A s (fun a i => clock (g a) (x i) (e i) (u i) (t i)) :=
  (Fam.real (cont_coeff he hu ht h)).mul (hg.inv (cont_rayX hx hu ht))

lemma front {Y : Type} [TopologicalSpace Y] {q : Set Y} (h : ContinuousOn x s) :
    ContinuousOn (fun p => x p.1) (s ×ˢ q) :=
  h.comp continuousOn_fst (fun _ hi => hi.1)

lemma Hol.factor (hg : Hol A g) (hx : ContinuousOn x s) (he : ContinuousOn e s)
    (hu : ContinuousOn u s) (h : ∀ i ∈ s, Live (e i) (u i)) :
    Fam A s (fun a i => factor (g a) (x i) (e i) (u i)) := by
  unfold Seed.factor
  exact Fam.exp (Fam.integral zero_le_one <|
    hg.clock (front hx) (front he) (front hu) continuousOn_snd
      (fun _ hi => (h _ hi.1).pos hi.2))

end

lemma Clear.clock {g : Trail} (hg : Clear g) (h : Live e u) :
    ContinuousOn (clock g x e u) unit :=
  (hg.hol.clock continuousOn_const continuousOn_const continuousOn_const continuousOn_id
    (fun _ ht => h.pos ht)).row top_mem

/-! ## Column primitives -/

-- Retrace from x to 4, again quadratically.

def past (x t : ℝ) := x + (4-x)*t^2

def kernel (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (((x-4)*(2*t) : ℝ) : ℂ) * f (past x t)

def primitive (b : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  b + ∫ t in (0:ℝ)..1, kernel f x t

def geom (g : Trail) (x : ℝ) : ℂ :=
  2 * (g x).2 * (1 + x * (g x).2)

def dh (g : Trail) (x : ℝ) := (1 - 3*geom g x) * (g x).1⁻¹
def dr (g : Trail) (x : ℝ) := -(g x).2 * (g x).1⁻¹

-- Integrate H=k−6ql, log radius and y, respectively.

def combo (g : Trail) : ℝ → ℂ := primitive 3 (dh g)
def radius (g : Trail) : ℝ → ℂ := primitive (Real.log 4) (dr g)
def time (g : Trail) : ℝ → ℂ := primitive (-4) (fun x => (g x).1⁻¹)

lemma fam_primitive {f : ℂ → ℝ → ℂ} (hf : Fam A univ f) {b : ℂ} :
    Fam A univ (fun a => primitive b (f a)) := by
  unfold primitive kernel
  refine Fam.add .const (Fam.integral zero_le_one ((Fam.real ?_).mul (hf.eval ?_)))
  · exact (continuousOn_fst.sub continuousOn_const).mul (continuousOn_const.mul continuousOn_snd)
  · exact continuousOn_fst.add ((continuousOn_const.sub continuousOn_fst).mul
      (continuousOn_snd.pow 2))

section
variable {g : ℂ → Trail} (hg : Hol A g)
include hg

lemma Hol.geom : Fam A univ (fun a => geom (g a)) :=
  (Fam.const.mul hg.fam.snd).mul (.add .const ((Fam.real continuousOn_id).mul hg.fam.snd))

lemma Hol.dh : Fam A univ (fun a => dh (g a)) :=
  (Fam.const.sub (.mul .const hg.geom)).mul (hg.inv continuousOn_id)

lemma Hol.dr : Fam A univ (fun a => dr (g a)) :=
  hg.fam.snd.neg.mul (hg.inv continuousOn_id)

lemma Hol.combo : Fam A univ (fun a => combo (g a)) := fam_primitive hg.dh
lemma Hol.radius : Fam A univ (fun a => radius (g a)) := fam_primitive hg.dr
lemma Hol.time : Fam A univ (fun a => time (g a)) := fam_primitive (hg.inv continuousOn_id)

end

lemma cont_kernel {f : ℝ → ℂ} (hf : ContinuousOn f univ) :
    Continuous (kernel f x) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.mul continuous_id))).mul <|
      (continuousOn_univ.mp hf).comp (continuous_const.add
        (continuous_const.mul (continuous_id.pow 2)))

/-! ## Update -/

/-- Signed branch velocity; zero below the trigger. -/
def speed (j : Bool) (x e : ℝ) :=
  (if j then 1 else -1) * √(e^2 - 2*x)

def test (g : Trail) (j : Bool) (x e : ℝ) :=
  factor g x e (speed j x e) ^ 2

def gap (g : Trail) (x e : ℝ) :=
  test g true x e - test g false x e

lemma speed_zero (j : Bool) (h : e^2 ≤ 2*x) : speed j x e = 0 := by
  rw [speed, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

lemma speed_sq (j : Bool) (h : 2*x ≤ e^2) : speed j x e ^ 2 = e^2 - 2*x := by
  rw [speed, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
  split <;> rarith

lemma speed_live (j : Bool) (hx : 0 < x) (he : 0 < e) : Live e (speed j x e) := by
  refine ⟨he, ?_⟩
  rcases le_total (e^2) (2*x) with h|h
  · rwa [speed_zero j h, add_zero]
  · by_contra! hn
    rarith [hx, speed_sq j h, hn*he, sq_nonneg (e + speed j x e)]

lemma Hol.test {g : ℂ → Trail} (hg : Hol A g) (j : Bool) {x e : X → ℝ}
    (hx : ContinuousOn x s) (he : ContinuousOn e s)
    (h : ∀ i ∈ s, 0 < x i ∧ 0 < e i) :
    Fam A s (fun a i => test (g a) j (x i) (e i)) :=
  (hg.factor hx he (continuousOn_const.mul ((he.pow 2).sub
    (continuousOn_const.mul hx)).sqrt) (fun i hi => speed_live j (h i hi).1 (h i hi).2)).sq

abbrev stage := Icc (1:ℝ) 2

lemma stage_sqrt : √3 ∈ stage :=
  ⟨Real.le_sqrt_of_sq_le (by rarith), Real.sqrt_le_iff.mpr ⟨by rarith, by rarith⟩⟩

lemma stage_pos (he : e ∈ stage) : 0 < e := zero_lt_one.trans_le he.1

lemma Hol.gap {g : ℂ → Trail} (hg : Hol A g) :
    Fam A (Ioi 0 ×ˢ stage) (fun a p => gap (g a) p.1 p.2) :=
  (hg.test _ continuousOn_fst continuousOn_snd (fun _ h => ⟨h.1, stage_pos h.2⟩)).sub
    (hg.test _ continuousOn_fst continuousOn_snd (fun _ h => ⟨h.1, stage_pos h.2⟩))

def density (p : Plane) (e : ℝ) := e * Primary.H p e ^ 2

lemma smooth_H (p : Plane) : ContDiff ℝ 1 (Primary.H p) :=
  contDiff_iff_contDiffAt.mpr (fun _ => Primary.H_cd contDiffAt_const contDiffAt_id)

lemma cont_density (p : Plane) : Continuous (density p) :=
  continuous_id.mul ((smooth_H p).continuous.pow 2)

lemma density_zero {p : Plane} (h : e ∉ Primary.prim p) : density p e = 0 := by
  have : Primary.H p e = 0 := not_ne_iff.mp h
  simp [density, this]

/-- Pulse or unit atom at √3. We keep the overall complex multiplier separate. -/
abbrev Law := Option Plane

def testLaw (m : Law) (f : ℝ → ℂ) : ℂ :=
  match m with
  | some p => ∫ e in (1:ℝ)..2, (density p e : ℂ) * f e
  | none => f (√3)

def flux (m : Law) (g : Trail) (x : ℝ) :=
  Complex.exp (radius g x) ^ 2 * testLaw m (gap g x)

-- Solve H = k+6xl and k = -1-2xl+n.

def decode (x : ℝ) (h n : ℂ) : Vec :=
  let l := (((4*x)⁻¹ : ℝ) : ℂ) * (h + 1 - n)
  (h - 6 * x * l, l)

def update (m : Law) (c : ℂ) (g : Trail) (x : ℝ) : Vec :=
  decode x (combo g x) (c * flux m g x)

lemma one_two : (1:ℝ) ≤ 2 := by rarith

lemma Hol.flux {g : ℂ → Trail} (hg : Hol A g) (m : Law) :
    Fam A (Ioi 0) (fun a => flux m (g a)) := by
  refine (hg.radius.eval continuousOn_id).exp.sq.mul ?_
  cases m with
  | none =>
    simp only [testLaw]
    exact hg.gap.comp (g := fun x => (x, √3)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨h, stage_sqrt⟩)
  | some p =>
    simp only [testLaw]
    exact Fam.integral one_two ((Fam.real
      ((cont_density p).comp_continuousOn continuousOn_snd)).mul hg.gap)

lemma Hol.update {g : ℂ → Trail} (hg : Hol A g) (m : Law) {c : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c A) : Fam A (Ioi 0) (fun a => update m (c a) (g a)) := by
  have hh := hg.combo.eval (s := Ioi 0) continuousOn_id
  have hl := (Fam.real ((continuousOn_const (c := (4:ℝ)) (s := Ioi (0:ℝ))).mul continuousOn_id |>.inv₀
    (fun x hx => mul_ne_zero (by norm_num) (show 0 < x from hx).ne'))).mul
      ((hh.add (.const (c := 1))).sub ((Fam.over hc).mul (hg.flux m)))
  exact (hh.sub (((Fam.const (c := 6)).mul (.real continuousOn_id)).mul hl)).prod hl

/-! ## The successful shot -/

structure Run where
  L : Launch
  p : Plane
  ok : L.Success p

namespace Run

variable (r : Run)

abbrev P := r.L.incoming r.p
abbrev y := r.L.yin r.p

abbrev atX (x : ℝ) := r.P (r.y x)
def vec (x : ℝ) : Vec := ((r.atX x).k, (r.atX x).l)

/-- Combination k−6ql = k + 6p − 6 in shot notations. -/
def H (x : ℝ) := (r.atX x).k + 6 * (r.atX x).p - 6

lemma yle (hx : 0 ≤ x) : r.y x ≤ r.L.c r.p := (r.ok.yin_spec hx).1
lemma q (hx : 0 ≤ x) : (r.atX x).q = -x := (r.ok.yin_spec hx).2
lemma point (hx : 0 ≤ x) : (r.atX x).Incoming r.p := r.ok.point (r.yle hx)
lemma run (hx : 0 ≤ x) : Point.Run r.P (r.y x) := r.ok.run (r.yle hx)
lemma dy (hx : 0 < x) : HasDerivAt r.y (r.atX x).k⁻¹ x := r.ok.yin_deriv hx

lemma dH (hx : 0 < x) :
    HasDerivAt r.H ((1 - 3*(r.atX x).G) * (r.atX x).k⁻¹) x := by
  have hy := r.run hx.le
  have h : HasDerivAt (fun y => (r.P y).k + 6 * (r.P y).p - 6) (1-3*(r.atX x).G) (r.y x) :=
    ((hy.dk.add (hy.dp.const_mul _)).sub_const _).congr_deriv (by
      rw [(r.point hx.le).lock.dp, Point.dk]
      rarith)
  exact h.comp x (r.dy hx)

lemma dR (hx : 0 < x) : HasDerivAt (fun t => (r.atX t).r)
    (-(r.atX x).l * (r.atX x).k⁻¹) x :=
  (r.run hx.le).dr.comp x (r.dy hx)

lemma dK (hx : 0 < x) : HasDerivAt (fun t => (r.atX t).k)
    ((r.atX x).dk * (r.atX x).k⁻¹) x :=
  (r.run hx.le).dk.comp x (r.dy hx)

lemma four : r.y 4 = -4 := by
  have h := r.ok.yin_q r.ok.inbound.lt.le
  rwa [r.ok.inbound.core.q, show -(-((-4:ℝ)^2 + 2 * -4)/2) = 4 by rarith] at h

lemma core : (r.atX 4).Core (-4) := by
  rw [atX, r.four]
  exact r.ok.inbound.core

lemma start : r.H 4 = 3 := by rw [H, r.core.k, r.core.p]; rarith

lemma H_eq (hx : 0 ≤ x) : r.H x = (r.atX x).k + 6*x*(r.atX x).l := by
  rw [H, Point.p, r.q hx]
  rarith

lemma seg (hx : x ∈ Icc 0 4) : r.y x ∈ Icc (-4) (r.L.c r.p) := by
  refine ⟨?_, r.yle hx.1⟩
  rw [← r.four]
  exact (r.ok.q_mono.le_iff_le (r.yle (by rarith)) (r.yle hx.1)).mp (by
    rw [r.q (x := 4) (by rarith), r.q hx.1]; exact neg_le_neg hx.2)

lemma inside (hx : x ∈ Icc 0 4) : (r.atX x).Interior r.p :=
  r.ok.inbound.interior (r.seg hx)

/-- Turn data on the entire potential range. -/
lemma turn (he : 0 < e) : (r.atX (e^2/2)).f e = Primary.H r.p e := by
  have hx : 0 ≤ e^2/2 := by positivity
  have eg : Radial.energy (r.atX (e^2/2)).q e = e := by
    rw [r.q hx, Radial.energy, div_eq_iff he.ne']
    rarith
  by_cases h : e ∈ Primary.prim r.p
  · have hy : r.y (e^2/2) ≤ r.L.base r.p :=
      (r.ok.q_mono.le_iff_le (r.yle hx) r.ok.lt.le).mp (by
        rw [r.q hx, r.ok.point_eq le_rfl, r.ok.ready.initial_q]
        rarith [(Primary.prim_sq _ h).1])
    rw [atX, P, Launch.incoming, ite_eq_left hy, Launch.front, Launch.slice] at eg ⊢
    dsimp only at eg ⊢
    rw [Launch.f, ite_eq_left he, eg, sub_self, Launch.stream, Launch.drift,
      intervalIntegral.integral_same, Real.exp_zero, mul_one]
  rw [show Primary.H r.p e = 0 from not_ne_iff.mp h]
  by_contra hn
  exact h (eg ▸ (r.point hx).prim _ hn)

end Run

/-! ## Exact formulas -/

/-- Global trail, exact starting at d. (Later extended from [d, 4] by an
explicit vacuum scaling.) -/
structure Tracks (r : Run) (d : ℝ) (g : Trail) : Prop where
  pos : 0 < d
  small : d ≤ 1
  clear : Clear g
  eqn : ∀ x, d ≤ x → g x = r.vec x

open intervalIntegral

variable {r : Run} {d : ℝ} {g : Trail}

lemma past_lower (hd : d ≤ 4) (hx : d ≤ x) (ht : t ∈ unit) : d ≤ past x t := by
  unfold past
  rarith [hd*sq_nonneg t, hx*tsq ht]

lemma d_past : HasDerivAt (past x) (-((x-4)*(2*t))) t :=
  ((((hasDerivAt_id' t).pow 2).const_mul _).const_add _).congr_deriv (by norm_num; rarith)

private lemma read_primitive {b : ℂ} {f : ℝ → ℂ} {h : ℝ → ℝ}
    (hd : d ≤ 4) (hx : d ≤ x) (hb : b = h 4) (cf : ContinuousOn f univ)
    (hh : ∀ u, d ≤ u → HasDerivAt (fun v => (h v : ℂ)) (f u) u) :
    primitive b f x = h x := by
  rw [primitive, integral_eq_sub_of_hasDerivAt
    (f := fun t => -(h (past x t) : ℂ)) _ ((cont_kernel cf).intervalIntegrable ..)]
  · rw [show past x 1 = 4 by unfold past; rarith, show past x 0 = x by simp [past], hb]
    abel
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact ((hh _ (past_lower hd hx ht)).scomp _ d_past).neg.congr_deriv (by
    rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, neg_neg]
    rfl)

section

variable (h : Tracks r d g)
include h

lemma Tracks.four : d ≤ 4 := h.small.trans (by rarith)

lemma Tracks.geom (hx : d ≤ x) : geom g x = (r.atX x).G := by
  rw [Seed.geom, h.eqn _ hx, Point.G, Point.p, r.q (h.pos.le.trans hx), neg_mul, sub_neg_eq_add]
  push_cast
  rfl

lemma Tracks.combo (hx : d ≤ x) : combo g x = r.H x :=
  read_primitive h.four hx (by rw [r.start]; norm_num)
    (h.clear.hol.dh.row top_mem) fun _ hu =>
      (r.dH (h.pos.trans_le hu)).ofReal_comp.congr_deriv (by
        rw [dh, h.geom hu, h.eqn _ hu]; push_cast; rfl)

lemma Tracks.radius (hx : d ≤ x) : radius g x = (r.atX x).r :=
  read_primitive (h := fun u => (r.atX u).r) h.four hx (by rw [r.core.r, neg_neg])
    (h.clear.hol.dr.row top_mem) fun _ hu =>
      (r.dR (h.pos.trans_le hu)).ofReal_comp.congr_deriv (by
        rw [dr, h.eqn _ hu]; push_cast; rfl)

lemma Tracks.time (hx : d ≤ x) : time g x = r.y x :=
  read_primitive h.four hx (by rw [r.four]; norm_num)
    ((h.clear.hol.inv continuousOn_id).row top_mem) fun _ hu =>
      (r.dy (h.pos.trans_le hu)).ofReal_comp.congr_deriv (by
        rw [h.eqn _ hu]; push_cast; rfl)

end

lemma d_rayX : HasDerivAt (rayX x u) ((2*t*u) * ((1-t^2)*u)) t :=
  let a := (hasDerivAt_id' t).pow 2
  ((((a.mul (a.const_sub _)).const_mul _).div_const _).const_add _).congr_deriv (by norm_num; rarith)

lemma d_rayZ : HasDerivAt (rayZ e u) (-(2*t*u)) t :=
  (((((hasDerivAt_id' t).pow 2).const_sub _).mul_const _).const_add _).congr_deriv (by norm_num)

/-- Signed ray, in complex notation to avoid a separate real definition of
the factor. -/
lemma d_ray (h : Tracks r d g) (hx : d ≤ x) (hu : Live e u)
    (he : e^2 = 2*x + u^2) (ht : t ∈ unit) :
    let F := fun s => ((r.atX (rayX x u s)).f (rayZ e u s) : ℂ)
    HasDerivAt F (-(clock g x e u t) * F t) t := by
  let a := rayX x u t
  let b := rayZ e u t
  have da : d ≤ a := hx.trans (rayX_ge ht)
  have ha := h.pos.trans_le da
  have hb : 0 < b := hu.pos ht
  let w := -(coeff e u t * (r.atX a).k⁻¹)
  have v :
      ((r.atX a).k⁻¹ * ((2*t*u) * ((1-t^2)*u)), -(2*t*u)) =
        w • (b^2/2 + (r.atX a).q, -(r.atX a).k * b) := by
    have eq : b^2/2 + (r.atX a).q = b*((1-t^2)*u) := by
      rw [r.q ha.le]; unfold b a rayZ rayX; rarith [he]
    rw [eq]
    have hk := (r.point ha.le).k.ne
    change _ = (w * (b*_), w * _)
    unfold w
    rw [show coeff e u t = -(2*t*u)/b from rfl]
    congr 1 <;> field_simp
  have hy := (r.run ha.le).ray
  refine (dir_pair (hy.diff b hb)
    ((r.dy ha).comp_of_eq _ d_rayX rfl) d_rayZ).ofReal_comp.congr_deriv ?_
  rw [v, map_smul, comp_apply, hy.trans b hb, smul_eq_mul, clock, h.eqn _ da]
  unfold w
  push_cast
  rfl

private lemma evolve {f k : ℝ → ℂ} (c : ContinuousOn k unit)
    (h : ∀ t ∈ unit, HasDerivAt f (-k t * f t) t) :
    f 0 = f 1 * Complex.exp (∫ t in (0:ℝ)..1, k t) := by
  let g (t : ℝ) := k (projIcc 0 1 zero_le_one t)
  have eq (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : g t = k t := by
    rw [uIcc_of_le zero_le_one] at ht
    unfold g
    rw [projIcc_of_mem _ ht]
  have cg : Continuous g := c.domRestrict.comp continuous_projIcc
  let F (t : ℝ) := f t * Complex.exp (∫ u in (0:ℝ)..t, g u)
  have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F 0 t := by
    refine ((h _ (by rwa [uIcc_of_le zero_le_one] at ht)).mul
      (integral_hasDerivAt_right (cg.intervalIntegrable ..)
        (cg.stronglyMeasurableAtFilter ..) cg.continuousAt).cexp).congr_deriv ?_
    rw [eq t ht]
    ring
  have a := integral_eq_sub_of_hasDerivAt d (continuous_const.intervalIntegrable ..)
  unfold F at a
  rw [intervalIntegral.integral_zero, intervalIntegral.integral_same, Complex.exp_zero,
    mul_one, intervalIntegral.integral_congr eq] at a
  exact (sub_eq_zero.mp a.symm).symm

def ene (x z : ℝ) := (z^2 / 2 + x) / z

lemma ene_pos (hx : 0 < x) (hz : 0 < z) : 0 < ene x z := by
  unfold ene; positivity

lemma ene_live (hx : 0 < x) (hz : 0 < z) :
    Live (ene x z) (z - ene x z) :=
  ⟨ene_pos hx hz, by rwa [add_sub_cancel]⟩

lemma ene_mul (hz : 0 < z) : ene x z * z = z^2/2 + x := div_mul_cancel₀ _ hz.ne'

lemma ene_sq (hz : 0 < z) : ene x z ^ 2 = 2*x + (z-ene x z)^2 := by rarith [ene_mul (x := x) hz]

lemma Tracks.gas (h : Tracks r d g) (hx : d ≤ x) (hz : 0 < z) :
    ((r.atX x).f z : ℂ) =
      Primary.H r.p (ene x z) * factor g x (ene x z) (z - ene x z) := by
  let e := ene x z
  let u := z-e
  have hu : Live e u := ene_live (h.pos.trans_le hx) hz
  have he : e^2 = 2*x + u^2 := ene_sq hz
  have a := evolve (h.clear.clock hu) (fun _ ht => d_ray h hx hu he ht)
  rwa [show rayX x u 0 = x by simp [rayX],
    show rayZ e u 0 = z by unfold rayZ u; rarith,
    show rayX x u 1 = e^2/2 by unfold rayX; rarith [he],
    show rayZ e u 1 = e by simp [rayZ],
    r.turn hu.1] at a

/-! ## Momentum integral

`angular`: angular integrand giving N (up to the cutoff given by support).
By `angular_eq` and the gas formula, it is the pullback under z ↦ e of
R² times the energy integrand `primand` for the appropriate branch.
Use the two energy primitives `potential` (which agree at the branch point
because the tests agree for lower energies). Integrating via these primitives
on each branch gives `N_flux`.
-/

lemma Run.cut (r : Run) (hx : 0 ≤ x) (hn : (r.atX x).f z ≠ 0) : z ∈ Ioo (x/4) 5 := by
  have hz := ((r.point hx).good.support _ hn).1
  have he := (Primary.prim_lo _ ((r.point hx).prim _ hn)).2
  rw [Radial.energy, r.q hx, div_lt_iff₀ hz] at he
  exact ⟨by rarith [he, sq_nonneg z, hz], by rarith [he, hx, sq_nonneg (z-4)]⟩

lemma Run.moment (r : Run) (hd : 0 < d) (h1 : d ≤ 1) (hx : d ≤ x) (w : ℝ → ℝ) :
    (r.atX x).moment w = ∫ z in d/4..5, w z * (r.atX x).den z := by
  rw [integral_of_le (by rarith [h1])]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun z hz => (by rarith [hd, hz.1] : 0 < z)) (fun z hz => ?_)
  rw [Point.den_zero, mul_zero]
  by_contra hn
  have c := r.cut (hd.le.trans hx) hn
  exact hz.2 ⟨by rarith [c.1, hx], c.2.le⟩

namespace Momentum

def angular (s : Point) (z : ℝ) := (z^4/4 - s.q^2) * s.den z

lemma cont_angular (r : Run) (hx : 0 ≤ x) :
    Continuous (fun z => (angular (r.atX x) z : ℂ)) :=
  Complex.continuous_ofReal.comp ((((continuous_id.pow 4).div_const 4).sub
    continuous_const).mul (r.point hx).good.cont)

lemma N_angular (h : Tracks r d g) (hx : d ≤ x) :
    ((r.atX x).N : ℂ) = ∫ z in d/4..5, (angular (r.atX x) z : ℂ) := by
  have c := (r.point (h.pos.le.trans hx)).good.cont
  rw [intervalIntegral.integral_ofReal]
  congr 1
  rw [Point.N, Point.J, ← Point.moment_U, ← Point.moment_D,
    r.moment h.pos h.small hx, r.moment h.pos h.small hx,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr (fun z _ => ?_)
    unfold angular
    rarith
  · exact (((continuous_id.pow 4).mul c).div_const _).intervalIntegrable ..
  · exact (continuous_const.mul (continuous_const.mul c)).intervalIntegrable ..

def slopeE (x z : ℝ) := (z^2/2 - x) / z^2

lemma d_ene (hz : 0 < z) : HasDerivAt (ene x) (slopeE x z) z :=
  (((((hasDerivAt_id' z).pow 2).div_const _).add_const _).div (hasDerivAt_id' z) hz.ne').congr_deriv
    (by unfold slopeE; norm_num; congr 1; rarith)

lemma angular_eq (r : Run) (hx : 0 ≤ x) (hz : 0 < z) :
    angular (r.atX x) z =
      (r.atX x).R^2 * (slopeE x z * (ene x z * (r.atX x).f z ^ 2)) := by
  rw [angular, r.q hx, Point.den, slopeE, ene]
  field_simp
  rarith

lemma branch (j : Bool) (hz : 0 < z) (hj : if j then 2*x ≤ z^2 else z^2 ≤ 2*x) :
    speed j x (ene x z) = z - ene x z := by
  rw [speed, ene_sq hz, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  split
  · rw [one_mul, abs_of_nonneg]
    unfold ene
    rw [sub_nonneg, div_le_iff₀ hz]
    rename_i b
    rarith [ite_eq_left b ▸ hj]
  · rw [neg_one_mul, abs_of_nonpos, neg_neg]
    unfold ene
    rw [sub_nonpos, le_div_iff₀ hz]
    rename_i b
    rarith [ite_eq_right b ▸ hj]

def primand (p : Plane) (g : Trail) (x : ℝ) (j : Bool) (e : ℝ) : ℂ :=
  (density p e : ℂ) * test g j x e

def potential (p : Plane) (g : Trail) (x : ℝ) (j : Bool) (e : ℝ) : ℂ :=
  ∫ u in (1:ℝ)..e, primand p g x j u

lemma meet {p : Plane} (he : e^2 = 2*x) :
    potential p g x true e = potential p g x false e := by
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rcases le_or_gt u 1 with h|h
  · have hn : u ∉ Primary.prim p := fun hum => by rarith [h, (Primary.prim_lo _ hum).1]
    simp only [primand, density_zero hn, Complex.ofReal_zero, zero_mul]
  · have ue := (le_max_iff.mp hu.2).resolve_left h.not_ge
    have hs : u^2 ≤ 2*x :=
      (pow_le_pow_left₀ (by rarith [h]) ue 2).trans_eq he
    simp only [primand, test, speed_zero _ hs]

variable (h : Tracks r d g) (hx : d ≤ x)
include h hx

lemma cont (j : Bool) : ContinuousOn (primand r.p g x j) (Ioi 0) :=
  (Complex.continuous_ofReal.comp (cont_density _)).continuousOn.mul
    ((h.clear.hol.test j continuousOn_const continuousOn_id
      (fun _ he => ⟨h.pos.trans_le hx, he⟩)).row top_mem)

lemma ii (j : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (primand r.p g x j) volume a b :=
  ((cont h hx j).mono (ordConnected_Ioi.uIcc_subset ha hb)).intervalIntegrable

lemma high (j : Bool) (he : 2 ≤ e) :
    potential r.p g x j e = potential r.p g x j 2 := by
  unfold potential
  have h2 : (0:ℝ) < 2 := by rarith
  rw [← integral_add_adjacent_intervals (ii h hx j zero_lt_one h2) (ii h hx j h2 (h2.trans_le he))]
  have hz : ∀ u ∈ uIcc 2 e, primand r.p g x j u = 0 := by
    rw [uIcc_of_le he]
    intro u hu
    have hn : u ∉ Primary.prim r.p := fun hum => by rarith [hu.1, (Primary.prim_lo _ hum).2]
    simp [primand, density_zero hn]
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, add_zero]

lemma deriv (j : Bool) (hz : 0 < z) (hj : if j then 2*x ≤ z^2 else z^2 ≤ 2*x) :
    HasDerivAt (fun t => ((r.atX x).R : ℂ)^2 * potential r.p g x j (ene x t))
      (angular (r.atX x) z : ℂ) z := by
  have h0 := h.pos.trans_le hx
  have he := ene_pos h0 hz
  have c := cont h hx j
  have hp : HasDerivAt (potential r.p g x j) (primand r.p g x j (ene x z)) (ene x z) :=
    integral_hasDerivAt_right (ii h hx j zero_lt_one he)
      (c.stronglyMeasurableAtFilter isOpen_Ioi _ he) (c.continuousAt (Ioi_mem_nhds he))
  refine ((hp.scomp _ (d_ene hz)).const_mul _).congr_deriv ?_
  rw [Complex.real_smul, primand, density, test, branch j hz hj, angular_eq r h0.le hz]
  push_cast
  rw [h.gas hx hz, mul_pow, mul_assoc (ene x z : ℂ)]

lemma N_flux (h4 : x ≤ 4) : flux (some r.p) g x = (r.atX x).N := by
  have xp := h.pos.trans_le hx
  let a := √(2*x)
  have asq : a^2 = 2*x := Real.sq_sqrt (by rarith [xp])
  have ap : 0 < a := Real.sqrt_pos.mpr (by rarith [xp])
  have ea : ene x a = a := (div_eq_iff ap.ne').mpr (by rarith [asq])
  let b := d/4
  have bp : 0 < b := by unfold b; rarith [h.pos]
  have ba : b ≤ a := le_of_sq_le_sq (by unfold b; rarith [asq, hx, h.pos, h.small*h.pos]) ap.le
  have a5 : a ≤ 5 := le_of_sq_le_sq (by rarith [asq, h4]) (by rarith)
  have eb : 2 ≤ ene x b :=
    (le_div_iff₀ bp).mpr (by unfold b; rarith [hx, h.pos, sq_nonneg d])
  have e5 : 2 ≤ ene x 5 := (le_div_iff₀ (by rarith)).mpr (by rarith [xp])
  have law : testLaw (some r.p) (gap g x) =
      potential r.p g x true 2 - potential r.p g x false 2 := by
    have i := fun j => ii h hx j zero_lt_one (show (0:ℝ) < 2 by rarith)
    rw [potential, potential, ← intervalIntegral.integral_sub (i _) (i _)]
    exact intervalIntegral.integral_congr (fun _ _ => mul_sub ..)
  have c := cont_angular r xp.le
  have i := c.intervalIntegrable (μ := volume) b a
  have k := c.intervalIntegrable (μ := volume) a 5
  rw [flux, h.radius hx, ← Complex.ofReal_exp, ← Point.R, law, N_angular h hx,
    ← integral_add_adjacent_intervals i k,
    integral_eq_sub_of_hasDerivAt (fun z hz =>
      have hz' : z ∈ Icc b a := (uIcc_of_le ba) ▸ hz
      deriv h hx false (bp.trans_le hz'.1)
        ((pow_le_pow_left₀ (bp.le.trans hz'.1) hz'.2 2).trans_eq asq)) i,
    integral_eq_sub_of_hasDerivAt (fun z hz =>
      have hz' : z ∈ Icc a 5 := (uIcc_of_le a5) ▸ hz
      deriv h hx true (ap.trans_le hz'.1)
        (asq ▸ pow_le_pow_left₀ ap.le hz'.1 2)) k,
    ea, meet asq, high h hx _ eb, high h hx _ e5, mul_sub]
  abel

end Momentum

/-- The shot satisfies the Volterra system. -/
lemma Tracks.update (h : Tracks r d g) (hx : x ∈ Icc d 4) :
    update (some r.p) 1 g x = r.vec x := by
  have hp := h.pos.trans_le hx.1
  have lock := (r.point hp.le).lock.stride
  rw [Point.x_eq, r.q hp.le] at lock
  have l : (4*x)⁻¹ * (r.H x + 1 - (r.atX x).N) = (r.atX x).l := by
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity), r.H_eq hp.le]
    rarith [lock]
  rw [Seed.update, one_mul, h.combo hx.1, Momentum.N_flux h hx.1 hx.2, decode]
  norm_cast
  rw [l, r.H_eq hp.le, add_sub_cancel_right]
  rfl

/-! ## Energy test lemmas -/

def charge : Law → ℝ
  | some p => mass 0 (Primary.pulse p)
  | none => 1

lemma charge_nn (m : Law) : 0 ≤ charge m := by
  cases m
  · exact zero_le_one
  · exact mass_nn ..

lemma prim_stage (p : Plane) : Primary.prim p ⊆ stage := by
  intro e he
  obtain ⟨lo, hi⟩ := Primary.prim_lo _ he
  exact ⟨by rarith [lo], by rarith [hi]⟩

lemma charge_some (p : Plane) :
    charge (some p) = ∫ e in (1:ℝ)..2, density p e := by
  rw [charge, mass, band.int_eq' (g := density p), integral_of_le one_two,
    ← integral_Icc_eq_integral_Ioc]
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun e he => density_zero ?_)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun e he => density_zero ?_)).symm
    · intro hm
      obtain ⟨lo, hi⟩ := Primary.prim_lo _ hm
      exact he (show e ∈ Icc (8/5) 2100 from ⟨by rarith [lo], by rarith [hi]⟩)
    · exact fun hm => he (prim_stage _ hm)
  · intro e
    rw [dens_eval, density, Primary.H_band, Real.exp_zero, one_pow, mul_one]

lemma testLaw_const (m : Law) (c : ℂ) :
    testLaw m (fun _ => c) = charge m * c := by
  cases m
  · simp [testLaw, charge]
  · rw [testLaw, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, charge_some]

lemma testLaw_sub (m : Law) {f k : ℝ → ℂ} (hf : ContinuousOn f stage) (hk : ContinuousOn k stage) :
    testLaw m f - testLaw m k = testLaw m (fun e => f e - k e) := by
  cases m with
  | none => rfl
  | some p =>
    have h := (Complex.continuous_ofReal.comp (cont_density p)).continuousOn (s := stage)
    exact (intervalIntegral.integral_sub
      ((h.mul hf).intervalIntegrable_of_Icc one_two)
      ((h.mul hk).intervalIntegrable_of_Icc one_two)).symm.trans
        (intervalIntegral.integral_congr (fun _ _ => (mul_sub ..).symm))

lemma testLaw_some_le {p : Plane} {f : ℝ → ℂ} {c : ℝ} (h : ∀ e ∈ Primary.prim p, ‖f e‖ ≤ c) :
    ‖testLaw (some p) f‖ ≤ charge (some p) * c := by
  rw [charge_some, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le one_two (Eventually.of_forall fun e _ => ?_)
    (((cont_density p).mul continuous_const).intervalIntegrable ..)
  by_cases he : e ∈ Primary.prim p
  · have hd : 0 ≤ density p e := mul_nonneg (Primary.prim_pos _ he).le (sq_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (h e he) hd
  · simp [density_zero he]

lemma testLaw_le (m : Law) {f : ℝ → ℂ} {c : ℝ} (h : ∀ e ∈ stage, ‖f e‖ ≤ c) :
    ‖testLaw m f‖ ≤ charge m * c := by
  cases m
  · rw [charge, one_mul]
    exact h _ stage_sqrt
  · exact testLaw_some_le (fun _ he => h _ (prim_stage _ he))

lemma Clear.gap (h : Clear g) (hx : 0 < x) : ContinuousOn (gap g x) stage :=
  (h.hol.gap.row top_mem).comp (f := fun e => (x, e)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ he => ⟨hx, he⟩)

/-! ### Concentration -/

section

variable {ι : Type} {l : Filter ι} {p : ι → Plane} {b : ℝ} {xn : ι → ℝ}
    (h : Clear g) (hx : 0 < x) (ht : Tendsto xn l (𝓝 x))
    (hw : Tendsto (fun n => Primary.scale (p n)) l (𝓝 0))
    (hb : Tendsto (fun n => charge (some (p n))) l (𝓝 b))
include h hx ht hw hb

lemma gap_limit : Tendsto (fun n => testLaw (some (p n)) (gap g (xn n))) l
    (𝓝 (b * gap g x (√3))) := by
  let v := gap g x (√3)
  have hc : ContinuousAt (uncurry (gap g)) (x, √3) :=
    (h.hol.gap.row top_mem).continuousAt (prod_mem_nhds (Ioi_mem_nhds hx)
      (Icc_mem_nhds (by rarith [Primary.sqrt_lo])
        ((Real.sqrt_lt (by rarith) (by rarith)).mpr (by rarith))))
  suffices Tendsto (fun n => testLaw (some (p n)) (gap g (xn n)) -
      charge (some (p n)) * v) l (𝓝 0) by
    have c : Tendsto (fun n => charge (some (p n)) * v) l (𝓝 (b * v)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul_const v
    simpa only [sub_add_cancel, zero_add] using this.add c
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨M, hM⟩ := exists_gt (max b 0)
  obtain ⟨hm, hpos⟩ := max_lt_iff.mp hM
  have hu : Tendsto (fun n => Primary.upper (p n)) l (𝓝 (√3)) := by
    simpa [Primary.upper] using ((hw.pow 2).const_add 3).sqrt
  have hd := div_pos hε hpos
  obtain ⟨δ, hδ, c⟩ := Metric.continuousAt_iff.mp hc _ hd
  filter_upwards [Metric.tendsto_nhds.mp ht δ hδ, ht.eventually (eventually_gt_nhds hx),
    Metric.tendsto_nhds.mp hu δ hδ, hb.eventually (eventually_lt_nhds hm)] with n ht hx hu hb
  rw [dist_zero_right, ← testLaw_const, testLaw_sub _ (h.gap hx) continuousOn_const]
  refine (testLaw_some_le ?_).trans_lt ((mul_lt_mul_of_pos_right hb hd).trans_eq
    (mul_div_cancel₀ _ hpos.ne'))
  intro e he
  rw [← dist_eq_norm]
  refine (c (x := (xn n, e)) ?_).le
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨ht, ?_⟩
  obtain ⟨lo, hi⟩ := Primary.prim_sub _ he
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lo.trans hi))] at hu
  change dist e (√3) < δ
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr lo)]
  rarith [hu, hi]

lemma update_limit :
    Tendsto (fun n => update (some (p n)) 1 g (xn n)) l (𝓝 (update none b g x)) := by
  have r := ((continuousOn_univ.mp (h.hol.radius.row top_mem)).tendsto _).comp ht
  have q := ((continuousOn_univ.mp (h.hol.combo.row top_mem)).tendsto _).comp ht
  have f : Tendsto (fun n => flux (some (p n)) g (xn n)) l (𝓝 (b * flux none g x)) := by
    unfold flux
    rw [mul_left_comm (b : ℂ)]
    exact (r.cexp.pow 2).mul (gap_limit h hx ht hw hb)
  simp only [update, one_mul]
  have u := ((Complex.continuous_ofReal.tendsto _).comp
    ((ht.const_mul 4).inv₀ (by positivity))).mul ((q.add_const 1).sub f)
  exact (q.sub ((((Complex.continuous_ofReal.tendsto _).comp ht).const_mul _).mul u)).prodMk_nhds u

end

/-! ### Varying amplitude -/

lemma H_scale (v m a e : ℝ) :
    Primary.H (v, m*a) e = a^2 * Primary.H (v, m) e := by
  have s : Primary.amp (v, m*a) = a^2 * Primary.amp (v, m) := by
    change (m*a)^2 * Real.exp (10^12 / Primary.scale (v, m)) /
      √(mass 0 (Primary.raw (v, m))) = _
    rw [Primary.amp]
    ring
  unfold Primary.H Primary.pulse
  rw [s]
  exact mul_assoc _ _ _

lemma update_scale (v m a : ℝ) (g : Trail) (x : ℝ) :
    update (some (v, m)) ((a:ℂ)^4) g x =
      update (some (v, m*a)) 1 g x := by
  rw [update, update, one_mul, flux, flux, mul_left_comm]
  have q : ∀ e, (a:ℂ)^4 * density (v, m) e = (density (v, m*a) e : ℂ) := by
    intro e
    norm_cast
    rw [density, density, H_scale]
    rarith
  rw [testLaw, testLaw, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (fun e _ => (mul_assoc _ _ _).symm.trans
      (congrArg (· * gap g x e) (q e)))]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Seed
