module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Cut.RadialTensor

/-!
# Primitives

See `Energy` for closed surfaces; here we localize.
The definition `Primitive` is in EnergyCore.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
variable {R : Type} [TopologicalSpace R] [Surface R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

namespace Primitive
open W

lemma bound (e : Primitive X) (f : R → X) (s : Set R) :
    e.mass f s ≤ 2 * (dir X).mass f s := Store.bound e f s

lemma mass_const (e : Primitive X) (o : X) :
    e.mass (fun _ : R => o) = 0 := Store.mass_const e o

lemma mass_lt_top [T2Space R] (e : Primitive X) {f : R → X}
    {s : Set R} (hs : IsCompact s) (hf : ∀ z ∈ s, NiceAt f z) :
    e.mass f s < ∞ := Store.mass_lt_top e hs hf

/-- Pull back along W isometries. -/
noncomputable def pull (e : Primitive Y) {p : X → Y} (hp : Preserves p) (hd : Isometry p) :
    Primitive X := Store.pull e hp hd

lemma pull_mass (e : Primitive Y) {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (f : R → X) :
    (e.pull hp hd).mass f = e.mass (p ∘ f) := Eq.trans rfl rfl

variable {ι : Type*}

/-- Pointwise limit of primitives for a fixed target. -/
noncomputable def ul (q : ι → Primitive X) (l : Ultrafilter ι) : Primitive X :=
  Store.ul q l

lemma converges_ul (q : ι → Primitive X) (l : Ultrafilter ι) :
    Converges q l (ul q l) := Store.converges_ul q l

section
variable [T2Space R] {q : ι → Primitive X} {l : Filter ι} {e : Primitive X}
variable {g : ι → R → X} {f : R → X} {u : Set R}

/-- Even for varying primitives, local lower semicontinuity. No common
Lipschitz bounds needed. -/
lemma Converges.lsc (he : Converges q l e)
    (hu : IsOpen u)
    (hg : ∀ᶠ i in l, ∀ z ∈ u, NiceAt (g i) z) (hf : ∀ z ∈ u, NiceAt f z)
    (h : TendstoLocallyUniformlyOn g f l u) :
    e.mass f u ≤ liminf (fun i => (q i).mass (g i) u) l :=
  Local.lsc he hu hg hf h

lemma lsc (e : Primitive X) (hu : IsOpen u)
    (hg : ∀ᶠ i in l, ∀ z ∈ u, NiceAt (g i) z) (hf : ∀ z ∈ u, NiceAt f z)
    (h : TendstoLocallyUniformlyOn g f l u) :
    e.mass f u ≤ liminf (fun i => e.mass (g i) u) l :=
  (Converges.const e l).lsc hu hg hf h

/-- Strong continuity for pointwise identity approximations by contractions. -/
lemma Converges.tendsto (he : Converges q l e)
    (hg : ∀ᶠ i in l, ∀ x y, dist (g i x) (g i y) ≤ dist (f x) (f y))
    (h : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x)))
    (hu : MeasurableSet u) (hf : ∀ z ∈ u, NiceAt f z) (hb : (dir X).mass f u < ∞) :
    Tendsto (fun i => (q i).mass (g i) u) l (𝓝 (e.mass f u)) :=
  Local.tendsto he hg h hu hf hb

end

section
variable (e : Primitive X) {K : Set ℂ} {f g : ℂ → X}

/-- Compact changes of a W map do not lower the energy. -/
lemma min_real (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    (he : EqOn f g Kᶜ) (hw : On f K) :
    (e.mass f).real K ≤ (e.mass g).real K := Local.min_real e hK hf hg he hw

/-- Local paired interpolation inequality. -/
lemma pair (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {t : ℂ → ℝ} (ht : ∀ z ∈ K, NiceAt t z)
    (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) (hs : ∀ z ∉ K, t z = 0) :
    (e.mass (fun z => mix (t z) (f z) (g z))).real K +
      (e.mass (fun z => mix (t z) (g z) (f z))).real K ≤
      (e.mass f).real K + (e.mass g).real K +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real K -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real K ) / 2 :=
  Local.pair e hK hf hg ht ht' hs

/-- Scalar-energy cutoff estimate. -/
lemma cutoff {k : Set ℂ} (hk : IsCompact k) (hK : IsCompact K) (hkK : k ⊆ K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {D : ℝ} (hD : ∀ z ∈ K, dist (f z) (g z) ≤ D)
    {φ : ℂ → ℝ} (hφ : ∀ z, NiceAt φ z)
    (hoff : ∀ z ∉ K, φ z = 0)
    (hon : ∀ z ∈ k, ∀ᶠ w in 𝓝 z, φ w = 1) :
    ((dir ℝ).mass (fun z => dist (f z) (g z))).real k ≤
      2 * ((e.mass f).real K + (e.mass g).real K) +
      3 * D^2 * ((dir ℝ).mass φ).real K :=
  Local.cutoff e hk hK hkK hf hg hD hφ hoff hon

end

end Primitive

namespace W

/-- Canonical primitive based at a point. Constructed by localizing the
radial deficit. -/
noncomputable def radial (o : X) : Primitive X := Cut.radial o

lemma Preserves.radial_mass {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (o : X) (f : R → X) :
    (radial (p o)).mass (p ∘ f) = (radial o).mass f :=
  Cut.iso hp hd o f

lemma Preserves₂.radial_mass {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (x : X) (y : Y) {s : Set R} (hs : MeasurableSet s) {f g}
    (hf : ∀ z ∈ s, NiceAt f z) (hg : ∀ z ∈ s, NiceAt g z) :
    (radial (p x y)).mass (fun z => p (f z) (g z)) s =
      (radial x).mass f s + (radial y).mass g s :=
  Cut.tensor hp hd x y hs hf hg

end W

namespace Primitive

/-- Total anomaly vanishes in the limit of a Euclidean flat.
Here `q` realizes the flat asymptotically, `F` are scaled maps with
a common compact support (constant outside) tending to the flat-valued
`f` with convergence also of Dirichlet energy. -/
lemma flat_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (e : ι → Primitive X)
    {l : Filter ι} {h : ι → ℝ} (hh : ∀ᶠ i in l, 0 < h i)
    (q : ι → E → X)
    (hq : ∀ x y, Tendsto (fun i => dist (q i x) (q i y) / h i) l (𝓝 (dist x y)))
    {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → E} {L} (hf : LipschitzWith L f) (hf' : ∃ x, ∀ z ∉ K, f z = x)
    {F : ι → ℂ → X} (C : ℝ)
    (hF : ∀ᶠ i in l, LipschitzWith (C * h i).toNNReal (F i) ∧ ∃ x, ∀ z ∉ K, F i z = x)
    (hp : ∀ z, Tendsto (fun i => dist (F i z) (q i (f z)) / h i) l (𝓝 0))
    (hd : Tendsto (fun i => ((dir X).mass (F i)).real univ / h i ^ 2) l
      (𝓝 (((dir E).mass f).real univ))) :
    Tendsto (fun i =>
      (((e i).mass (F i)).real univ - ((dir X).mass (F i)).real univ) / h i ^ 2)
      l (𝓝 0) :=
  FlatLimit.flat_limit e hh q hq hK hf hf' C hF hp hd

end Primitive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
