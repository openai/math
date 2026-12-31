module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyCartanBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomIcon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas

/-!
# Lag kernels for the retarded homotopy

For ADS.

A kernel consists of

* a near term described by a smooth density in time lag and velocity;
* a far term described by an ordinary smooth density with positive
  delay.

Two contracts:

* `LagChartAPI` — kernel geometry, including representation in charts;
* `LagPathAPI` — existence of an initial de Rham homotopy made with
  kernels of this type.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open CEFE
open scoped Topology ContDiff Matrix FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option genSizeOf false in
set_option genInjectivity false in
/-- Data for the lag integral operator, in real fibers. -/
structure Lag (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  near : S3 → ℝ → V 3 → E →L[ℝ] F
  far : S3 → ℝ → S3 → E →L[ℝ] F

namespace Lag

/-- Stereographic parametrization near the group unit, scaled to
have derivative identity on the spatial components. -/
def stereo (v : V 3) : S3 :=
  (sph.stereo true).symm ((1 / 2 : ℝ) • v)

/-- Sampling point on the sphere in the near term. -/
def sample (q : S3) (l : ℝ) (v : V 3) : S3 := stereo (-l • v) * q

/-- Near and far terms, separately. -/
def nearAct (L : Lag E F) (f : ESU → E) (p : ESU) : F :=
  ∫ l in Ioi (0 : ℝ), ∫ v, L.near p.2 l v (f (p.1 - l, sample p.2 l v))

def farAct (L : Lag E F) (f : ESU → E) (p : ESU) : F :=
  ∫ l in Ioi (0 : ℝ), ∫ r, L.far p.2 l r (f (p.1 - l, r)) ∂prob3

/-- The lag integral. -/
def act (L : Lag E F) (f : ESU → E) (p : ESU) : F :=
  L.nearAct f p + L.farAct f p

attribute [irreducible] nearAct farAct

/-- Velocity distance bound used in the short kernel and to compute
homotopy symbols in the characteristic region. -/
def slow (v : V 3) : Prop := rad v ≤ 1 / 16

structure Valid (L : Lag E F) : Prop where
  near_smooth (q : S3) (l v) :
    ContDiffAt ℝ ∞ (fun w : V 4 × ℝ × V 3 =>
      L.near (sph.toSph w.1) w.2.1 w.2.2) (q.1, l, v)
  near_supp {q l v} : L.near q l v ≠ 0 → |l| ≤ 1 / 4 ∧ slow v
  /-- At the wall only transverse velocities are used, uniformly so
  at small lag. -/
  transverse :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q l v, |S3.z q| < δ → |l| < δ →
      |S3.xyz q ⬝ᵥ v| < δ → L.near q l v = 0
  far_smooth (q : S3) (l) (r : S3) :
    ContDiffAt ℝ ∞ (fun w : V 4 × ℝ × V 4 =>
      L.far (sph.toSph w.1) w.2.1 (sph.toSph w.2.2)) (q.1, l, r.1)
  far_supp : ∃ δ : ℝ, 0 < δ ∧ ∀ {q l r}, L.far q l r ≠ 0 → l ∈ Icc δ (1 / 4)

/-! ## Lag geometry -/

/-- Smooth chart amplitude changing the near integral into
straight-line form. -/
structure NearChart (L : Lag E F) (pt : V 3 → S3) (s : Set (V 3)) (δ : ℝ)
    (A : V 3 × ℝ × V 3 → E →L[ℝ] F) : Prop where
  smooth : ContDiff ℝ ∞ A
  compact : HasCompactSupport A
  formula {x l} (hx : x ∈ s) (hl : 0 < l) (hl' : l ≤ δ) (f : S3 → E) :
    (∫ v, L.near (pt x) l v (f (sample (pt x) l v))) =
      ∫ u, A (x, l, u) (f (pt (x - l • u)))

/-- Chart behavior of a valid kernel. -/
structure Geometry (L : Lag E F) : Prop where
  atlas (s : SPatch) : ∃ δ : ℝ, 0 < δ ∧ ∃ A,
    NearChart L s.pt {x | ‖x‖ ≤ 1 / 3} δ A ∧
    ∀ x u, ‖x‖ ≤ 1 / 3 →
      A (x, 0, u) = |(s.cot x).det| • L.near (s.pt x) 0 ((s.cot x)ᵀ *ᵥ u)
  center : ∃ δ : ℝ, 0 < δ ∧ ∃ A,
    NearChart L S3.exp {x | rad x ≤ δ} δ A ∧
    ∀ x l u, 1 / 2 < rad u → A (x, l, u) = 0
  /-- Convert the near term to a far term after cutting out lag zero. -/
  move (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ) (h0 : χ =ᶠ[𝓝 0] 0) :
    ∃ K : Lag E F, Valid K ∧ K.near = 0 ∧
    ∀ q l, 0 < l → ∀ f : S3 → E,
      χ l • (∫ v, L.near q l v (f (sample q l v))) =
        ∫ r, K.far q l r (f r) ∂prob3

/-! ## Initial path homotopy -/

/-- Averaging the spatial mean over lag. -/
def mean (φ : ℝ → ℝ) (f : ESU → E) (t : ℝ) : E :=
  ∫ l in Ioi (0 : ℝ), φ l • (∫ r, f (t - l, r) ∂prob3)

attribute [irreducible] mean

set_option genSizeOf false in
set_option genInjectivity false in
/-- Initial path homotopy data. -/
structure Seed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  h₁ : Lag (Frm E) E
  h₂ : Lag (Two E) (Frm E)
  h₃ : Lag (Tri E) (Two E)
  φ : ℝ → ℝ
  b : ℝ → ℝ
  μ : S3 → V 3 → ℝ

/-- Density for the leading short-lag term. -/
structure Density (μ : S3 → V 3 → ℝ) : Prop where
  smooth (q : S3) (v) :
    ContDiffAt ℝ ∞ (fun w : V 4 × V 3 => μ (sph.toSph w.1) w.2) (q.1, v)
  nonneg (q v) : 0 ≤ μ q v
  supp {q v} : μ q v ≠ 0 → slow v
  mass (q) : ∫ v, μ q v = 1

/-- The lag-only data: `b` cutoff on the positive half-line;
`φ` will be minus its derivative there. -/
structure Cutoff (φ b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  supp {l} : φ l ≠ 0 → l ∈ Icc (1 / 16) (1 / 4)
  nonneg (l) : 0 ≤ φ l
  pos {l} : l ∈ Ioo (1 / 16) (1 / 4) → 0 < φ l
  mass : (∫ l in Ioi (0 : ℝ), φ l) = 1
  b_cont : Continuous b
  b_supp {l} : b l ≠ 0 → l ≤ 1 / 4
  b_mass : (∫ l in Ioi (0 : ℝ), b l) ≠ 0

structure Seed.OK (s : Seed E) : Prop where
  valid₁ : Valid s.h₁
  valid₂ : Valid s.h₂
  valid₃ : Valid s.h₃
  cutoff : Cutoff s.φ s.b

  cartan₀ {f} (hf : Cm ESU ∞ f) (p) :
    s.h₁.act (Ed f) p = f p - mean s.φ f p.1
  cartan₁ {f} (hf : Cm ESU ∞ f) (p) :
    Ed (s.h₁.act f) p + s.h₂.act (Ed₁ f) p =
      f p - Icon.w₀ (ESU.leg 0) (mean s.φ (fun q => f q 0) p.1)
  cartan₂ {f} (hf : Cm ESU ∞ f) (p) :
    Ed₁ (s.h₂.act f) p + s.h₃.act (Ed₂ f) p = f p
  temporal {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (p) :
    s.h₁.act (fun q => Icon.w₀ (ESU.leg 0) (f q.1)) p =
      ∫ l in Ioi (0 : ℝ), s.b l • f (p.1 - l)
  maps₁ (L : E →ₗ[ℝ] E) {f : ESU → Frm E} (hf : Cm ESU ∞ f) (p) :
    s.h₁.act (fun q i => L (f q i)) p = L (s.h₁.act f p)
  maps₂ (L : E →ₗ[ℝ] E) {f} (hf : Cm ESU ∞ f) (p) :
    s.h₂.act (fun q => map₂ L (f q)) p = fun i => L (s.h₂.act f p i)
  maps₃ (L : E →ₗ[ℝ] E) {f : ESU → Tri E} (hf : Cm ESU ∞ f) (p) :
    s.h₃.act (fun q i => L (f q i)) p = map₂ L (s.h₃.act f p)

  density : Density s.μ
  edge₁ (q v x) : s.h₁.near q 0 v x = s.μ q v • Icon.i₁ (vecT 1 v) x
  edge₂ (q v x) : s.h₂.near q 0 v x = s.μ q v • Icon.i₂ (vecT 1 v) x
  edge₃ (q v x) : s.h₃.near q 0 v x = s.μ q v • Icon.i₃ (vecT 1 v) x

end Lag

class LagChartAPI : Prop where
  geometry {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {L : Lag E F} : L.Valid → L.Geometry

class LagPathAPI : Prop where
  seed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Lag.Seed E, s.OK

namespace Lag.Valid
export LagChartAPI (geometry)
end Lag.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
