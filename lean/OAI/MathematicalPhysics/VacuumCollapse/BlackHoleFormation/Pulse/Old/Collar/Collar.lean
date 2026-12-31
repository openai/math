module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.APPhysicalBondi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Reconstructing AP coordinates

In the coordinates of the incoming seam of the old slab, the radially
compactified coordinate `Kerr.x` is the inverse physical affine radius at the
reference solution. Under perturbation this normalization may be lost. We
recover it on an open collar and solve for the corresponding change of
coordinates, starting with given Bondi labeling at past null infinity.
Perturbations require controlled dependence. To allow the rough chopped
approximation we state this in a ramified topology.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Kerr (x ang polar)
open AP (depthVec BondiChart)
open SmoothBranching.Cartan Set Filter

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-- Fields tangent to the screen spheres. -/
def screen (i : Fin 3) (z : V 4) : V 4 :=
  tx 0 ((2 - x z) • ((Pi.single i 1 : V 3) - ang z i • ang z))

/-- Condition on the additive constant of affine radius. -/
def TraceZero (g : V 4 → Mat 4 4) (z : V 4) : Prop :=
  fderiv ℝ (fun y => ∑ i : Fin 3, bil (g y) (screen i y) (screen i y)) z (depthVec z) = 0

/-- Physical side, including the scri face. -/
def side : Set (V 4) := {z | 0 ≤ x z}

/-- Segment under a point, starting at past null infinity. -/
def seg (z : V 4) : Set (V 4) := (fun t => polar (z 0) t (ang z)) '' Icc 0 (x z)

abbrev fields (c : Cap) := fun q => (c.g q, c.Ω q, c.d q)

/-- Physical vacuum and divided-curvature equation. -/
structure Law (c : Cap) (z : V 4) : Prop where
  pos : 0 < c.Ω z
  ricci : Coord.ricci c.physical z = 0
  divided : Coord.weyl c.g z = c.Ω z • c.d z

/-- Physical vacuum and regularity at an image point; includes smoothness
on some neighborhood at the scri face (needn't be uniform). -/
structure Clear (k : ℕ∞ω) (c : Cap) (z y : V 4) : Prop where
  metric : Coord.IsMetricAt k c.g y
  Ω : ContDiffAt ℝ k c.Ω y
  cd : ContDiffAt ℝ k c.d y
  law : 0 < x z → Law c y
  scri : x z = 0 → c.Ω y = 0
  smooth : x z = 0 → ∀ᶠ q in 𝓝 y, ContDiffAt ℝ ∞ (fields c) q

/-- Conformal vacuum metric with scri in a fixed position, normalized there.
Time `z 0` is advanced time; `ang z` is the Bondi angle at x=0.
`c.d` encodes divided curvature. -/
structure Admits (k : ℕ∞ω) (c : Cap) (z : V 4) : Prop extends Clear k c z z where
  lt : x z < 2
  pairing : x z = 0 → ∀ ξ, bil (c.g z) (Pi.single 0 1) ξ = -fderiv ℝ c.Ω z ξ
  round : x z = 0 → ∀ ξ η, fderiv ℝ x z ξ = 0 → fderiv ℝ x z η = 0 →
    bil (c.g z) ξ η = (fderiv ℝ ang z ξ) ⬝ᵥ (fderiv ℝ ang z η)

/-- AP gauge. -/
structure Center (k : ℕ∞ω) (c : Cap) (z : V 4) : Prop extends Admits k c z where
  omega : c.Ω z = x z
  cross : ∀ ξ, bil (c.g z) (depthVec z) ξ = -ξ 0
  trace : x z = 0 → TraceZero c.g z

def chart (c : Cap) : BondiChart := ⟨c.g, c.d⟩

/-- Fields tracked in the ramified convergence. -/
def pack (c : Cap) (z : V 4) :=
  (c.g z, fun i => pd i c.g z, fun i j => pd i (pd j c.g) z, c.d z)

/-- Depth ramification, ignoring redundant input depth. -/
def power (m : ℕ) (p : V 4 × ℝ) : V 4 :=
  polar (p.1 0) (p.2 ^ m) (ang p.1)

/-- Convergence after even ramification. -/
def Ram (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (k : ℕ∞ω) (l : Filter ι) (f : ι → V 4 → E) (f₀ : V 4 → E) (z : V 4) : Prop :=
  ∀ p : V 4 × ℝ, x p.1 < 2 → p.2 ^ m < 2 → power m p = z →
    TendsCAt k l (fun i => f i ∘ power m) (f₀ ∘ power m) p

/-- Chart and rescaling. -/
structure Span (j : ℕ∞ω) (Y : V 4 → V 4) (L : V 4 → ℝ) (z : V 4) : Prop where
  chart : ContDiffAt ℝ (j+1) Y z
  det : (jacmat Y z).det ≠ 0
  factor : ContDiffAt ℝ j L z
  pos : 0 < L z
  sm : x z = 0 → ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ Y q ∧ ContDiffAt ℝ ∞ L q

/-- Agreement with a source up to recharting and length-unit conversion. -/
structure Link (j : ℕ∞ω) (ε : ℝ) (Y : V 4 → V 4) (L : V 4 → ℝ)
    (c : Cap) (g : V 4 → Mat 4 4) (z : V 4) : Prop extends Span j Y L z where
  scale : L z * c.Ω (Y z) = x z
  metric : g z = (ε * L z)^2 • Coord.pullback Y c.g z

/-- Rechart and change conformal scale. -/
structure Change where
  map : V 4 → V 4
  factor : V 4 → ℝ

def Change.cap (σ : Change) (c : Cap) : Cap := c.pull σ.map σ.factor

structure Solved (k : ℕ∞ω) (σ : Change) (c : Cap) (z : V 4) : Prop
    extends Center k (σ.cap c) z, Span k σ.map σ.factor z where
  fixed : x z = 0 → σ.map z = z ∧ σ.factor z = 1
  sign : ∀ᶠ y in 𝓝 z,
    (0 ≤ x (σ.map y) ↔ 0 ≤ x y) ∧ (x (σ.map y) = 0 ↔ x y = 0)

variable {k j : ℕ∞ω} {c : Cap} {z y : V 4}

lemma Clear.mono (h : Clear j c z y) (hk : k ≤ j) : Clear k c z y :=
  { h with metric := h.metric.of_le hk, Ω := h.Ω.of_le hk, cd := h.cd.of_le hk }

lemma Clear.cd_fields (h : Clear j c z y) : ContDiffAt ℝ j (fields c) y :=
  h.metric.contDiffAt.prodMk (h.Ω.prodMk h.cd)

lemma Admits.mono (h : Admits j c z) (hk : k ≤ j) : Admits k c z :=
  { h with toClear := h.toClear.mono hk }

lemma Center.mono (h : Center j c z) (hk : k ≤ j) : Center k c z :=
  { h with toAdmits := h.toAdmits.mono hk }

variable {ε : ℝ} {Y : V 4 → V 4} {L : V 4 → ℝ} {g : V 4 → Mat 4 4}

lemma Span.mono (h : Span j Y L z) (hk : k ≤ j) : Span k Y L z :=
  ⟨h.chart.of_le (by gcongr), h.det, h.factor.of_le hk, h.pos, h.sm⟩

lemma Link.mono (h : Link j ε Y L c g z) (hk : k ≤ j) : Link k ε Y L c g z :=
  { h with toSpan := h.toSpan.mono hk }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
