module

public import OAI.NumberTheory.Langlands.BlochKato.Read
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry
public import OAI.Analysis.Langlands.Age.Laws

/-!
# Radar core laws

Gauge and ray scopes, angular readings, spectral projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory Filter TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

abbrev Gauge.Reads (g : Gauge F) :=
  F.ReadsGlobal g.unit F.free g.ht g.val

namespace Radar

open Analysis.Langlands

variable (R : Radar F)

structure GaugeLaws {Ω : Type} [MeasurableSpace Ω] (i : Bool) (μ : Measure Ω)
    (g : Ω → Gauge F) : Prop where
  reads (z) : (g z).Reads
  dominates (z) {M N} (h : M ≤ N) (he : M.charges i = N.charges i) :
    (g z).ht M = (g z).ht N
  invariant (z) {σ} (hσ : R.symm σ) (M) :
    (g z).ht (σ.model M) = (g z).ht M
  meas (M) : AEMeasurable (fun z => (g z).ht M) μ
  unit : ∃ (u : ℕ → B.D) (k : Ω → ℕ), Measurable k ∧
    ∀ᵐ z ∂μ, (g z).unit = u (k z)

structure Core : Prop where
  affine : F.Affine
  rel_laws : R.GaugeLaws false (kappa G) R.rel
  rel_val (d) : ∀ᵐ z ∂kappa G, (R.rel z).val d = B.age d z

  axis_laws (i) {p} (hp : p ∈ B.good) :
    R.GaugeLaws i (phaseMeasure G p) (R.axis i p)
  axis_val (i) {p} (hp : p ∈ B.good) (d) :
    ∀ᵐ z ∂(phaseMeasure G p), (R.axis i p z).val d = B.depth p (B.side i d) z

  /-- Reading the change at an ordinary axis slot. -/
  axis_change {M N : F.Model} {i p} (hp : p ∈ B.good)
      {t} (ht : 0 ≤ t)
      (h : Near (B.axis i (B.prime p t)) M N) {x} (hx : F.Regular x) :
    N.axis i x = M.axis i x +
      ↑(∫ z, (R.axis i p z).J x N - (R.axis i p z).J x M ∂(phaseMeasure G p))

  /-- Reading the change supported at relative slots. -/
  rel_change {M N : F.Model} (hm : M.Tame) (hn : N.Tame)
      {f} (hf : 0 ≤ f) (h : Near (B.rel f) M N) (i) {x} (hx : F.Regular x) :
    N.axis i x = M.axis i x +
      ↑(∫ z, (if i then Age.u z else 1) * ((R.rel z).J x N - (R.rel z).J x M) ∂kappa G)

  /-- Spectral projection. -/
  spectral {M : F.Model} (hm : M.Tame) {x} (hx : F.Regular x)
      {g : Age G} (hc : g.Compact) (ht : B.score.Test g) :
    ⟪M.spectral x - F.free.spectral x, B.score.vec g⟫ =
      ∫ z, Age.rt z * (R.rel z).J x M * B.score.K g z ∂kappa G

  ray_valid {p} (hp : p ∈ B.good) {s} (hs : 0 < s) (z) : (R.ray p s z).Valid
  ray_meas {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {a} (ha : F.Track p s a) :
    AEMeasurable (fun z => R.rayHt p s z a) (legMeasure G p)
  ray_invariant {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {a} (ha : F.Track p s a)
      {σ} (hσ : R.symm σ) (z) :
    R.rayHt p s z (σ ∘ a) = R.rayHt p s z a

  dark_bot {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : R.dark p s ⊥ = 0
  dark_top {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : R.dark p s ⊤ = 0
  dark_nonneg {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {x} (hx : F.Regular x) (z) :
    0 ≤ R.dark p s x z
  dark_integrable {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {x} (hx : F.Regular x) :
    Integrable (R.dark p s x) (legMeasure G p)
  dark_invariant {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {σ} (hσ : R.symm σ) {x}
      (hx : F.Regular x) :
    R.dark p s (σ.generic x) = R.dark p s x

  /-- Joint overlap bound through any ray target. -/
  shade_diamond {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {x y}
      (h : F.free.Diamond x y) :
    ∀ᵐ z ∂(legMeasure G p), ∀ q,
      R.shade p s z x q + R.shade p s z y q ≤
        R.shade p s z (x ⊔ y) q + R.shade p s z (x ⊓ y) q

end Radar
end OAI.NumberTheory.Langlands.BlochKato
