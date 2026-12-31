module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Line

/-!
# Conclusions of the one-packet analysis

Contract `Solo.Theory`. The assumptions for the line (and various
kinds of families of lines) are in `Line`. The families for studying
stencils and averaging are treated separately.

* Prices are for the stripped fields as normalized in `Line`: in
  particular we get good prices already in the enhanced channels.
  Leading terms in these channels involve the chord integral.
* For the (possibly very precise) conclusions about solving actual
  vacuum equations, see recovery, not just the leading terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

section
variable [Zoom] {σ : Type} [Fintype σ]

namespace Line

variable (l : Line σ) (c : Scene) (b : Band σ)

/-- General estimates. -/
structure Bounds : Prop where
  y : ∀ I, Quality c.D c.R c.w (-(10^40 * c.p)) (l.y c I)
  f : ∀ ⦃I⦄, I ≠ Finset.univ → Quality c.D c.R c.w (-(10^40 * c.p)) (l.f c I)
  top : Quality c.D c.R c.w (-c.N - 10^60 * c.p) (l.f c Finset.univ)
  u : ∀ ⦃I⦄, I ≠ Finset.univ → Quality c.D c.R c.w (-(10^60 * c.p)) (l.u c I)
  up_top : Quality c.D c.R c.w (-c.N - 10^60 * c.p) (l.up Finset.univ)
  vanish : ∀ i, (∀ z ∈ c.D, l.input i z = 0) →
    ∀ ⦃I z⦄, i ∈ I → z ∈ c.D → l.Y I z = 0 ∧ l.F c I z = 0

/-- Exact slices and driving equation. -/
structure Playback : Prop where
  virtual : ∀ ⦃I z⦄, Virtual I → z ∈ c.D → SW.Slice (b.gauge I z) (l.y c I z)
  single : ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    SW.Slice (SW.Rosen.gauge ((l.tune i)⁻¹)) (l.y c {i} z)
  opp : Fintype.card σ = 24 → ∀ i, ∀ ⦃z⦄, z ∈ c.D →
    SW.Slice (SW.Rosen.gauge ((-l.tune i)⁻¹)) (l.yOpp c i z)
  drive : ∀ i, ∀ ⦃z⦄, z ∈ c.D → NearZ z {x | c.taper x = 1} →
    HasDifZ (l.input i) z (Pi.single 3 1)
      (c.drive (b.v i) (l.tune i) (l.f c {i}) z)

/-- Leading solutions (see `build` and `echo`).
No chord requirement except for the enhanced channel. -/
structure Leading : Prop where
  shell : ∀ ⦃z⦄, z ∈ c.D →
    Tree.Shell (c.m z) (b.mom c z) (l.seed c b z) Finset.univ
  build : ∀ ⦃I z⦄, I ≠ Finset.univ → I.card ≠ 23 → z ∈ c.D → c.taper z = 1 →
    Price (c.h / 2) (l.y c I z - l.build c b z I)
  echo : Fintype.card σ = 24 → ∀ i, ∀ ⦃z⦄, z ∈ c.D → c.clean z →
    Price (c.h / 2) (l.yOpp c i z - l.echo c b i z)
  long_build : ∀ ⦃z⦄, z ∈ c.D → (∀ i, Long c.p z (l.input i)) →
    ∀ I, Long c.p z (fun x => l.build c b x I)
  long_echo : ∀ ⦃z⦄, z ∈ c.D → (∀ i, Long c.p z (l.input i)) →
    ∀ i, Long c.p z (l.echo c b i)

/-- Recovery: proper density coefficients vanish up to an error
controlled by background accuracy. At the full degree we conclude
only about divergence. -/
structure Recovered (A : Set K4) (q : ℝ) : Prop where
  proper : ∀ ⦃I z⦄, Proper I → z ∈ A →
    Price (q - 10^6 * c.N) (l.F c I z)
  div : ∀ ⦃z⦄, z ∈ A →
    Price (q - 10^6 * c.N) (EE.Spot.divDen c.bg (l.F c Finset.univ) z)

end Line

/-- Cyan estimates. -/
structure Regular {ι : Type} [Fintype ι] (s : Swatch ι) (c : Scene)
    (l : ι → Line σ) : Prop where
  y : ∀ I, ∀ ⦃z⦄, z ∈ c.D → Cyan s (-(10^40 * c.p)) (fun t => (l t).y c I z)
  f : ∀ ⦃I z⦄, I ≠ Finset.univ → z ∈ c.D →
    Cyan s (-(10^40 * c.p)) (fun t => (l t).f c I z)
  top : ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (-c.N - 10^60 * c.p) (fun t => (l t).f c Finset.univ z)
  u : ∀ ⦃I z⦄, I ≠ Finset.univ → z ∈ c.D →
    Cyan s (-(10^60 * c.p)) (fun t => (l t).u c I z)
  up_top : ∀ ⦃z⦄, z ∈ c.D →
    Cyan s (-c.N - 10^60 * c.p) (fun t => (l t).up Finset.univ z)

namespace Lane

variable (L : Lane σ) (c : Scene) (b : Band σ)

structure Bounds : Prop where
  y : ∀ I, LiftsOn (fun x => (L.line x.1).y c I x.2) (L.strip c)
  f : ∀ I, LiftsOn (fun x => (L.line x.1).f c I x.2) (L.strip c)
  F : ∀ I, LiftsOn (fun x => (L.line x.1).F c I x.2) (L.strip c)
  mean : Quality c.D c.R c.w (-c.N - 10^61 * c.p) (L.mean c)
  symm : ∀ ⦃z⦄, z ∈ c.D → (L.mean c z).IsSymm
  build : ∀ I, LiftsOn (fun x => (L.line x.1).build c b x.2 I) (L.strip c)
  call : ∀ i, LiftsOn (fun x => (L.line x.1).call c b i x.2) (L.strip c)
  div {A : Set K4} {q : ℝ} : c.Quiet A q →
    (∀ t ∈ L.window, (L.line t).Flat A) →
    ∀ ⦃z⦄, z ∈ A → Price (q - 10^6 * c.N) (EE.Spot.divDen c.bg (L.mean c) z)

end Lane

end

class Theory : Prop where
  bounds [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {l : Line σ} :
    l.Good c b → l.Bounds c
  playback [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {l : Line σ} :
    l.Good c b → l.Playback c b
  leading [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {l : Line σ} :
    l.Good c b → l.Leading c b
  recover [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {l : Line σ}
      {A : Set K4} {q : ℝ} :
    l.Good c b → c.Quiet A q → l.Flat A → l.Recovered c A q
  regular [Zoom] {σ : Type} [Fintype σ] {c : Scene}
      {ι : Type} [Fintype ι] {s : Swatch ι} {b : ι → Band σ} {l : ι → Line σ} :
    Inked s c b l → Regular s c l
  lane [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {L : Lane σ} :
    L.Good c b → L.Bounds c b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
