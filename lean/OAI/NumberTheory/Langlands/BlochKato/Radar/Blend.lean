module

public import OAI.NumberTheory.Langlands.BlochKato.Weighs

/-!
# Disintegration of ordinary interactions

On axis slots and compact relative slots, the local interaction
at the free model between any score and the solar image of any
score is the integral of the corresponding ordinary phase readings,
rescaling the second score by the slot profile. Also interactions
with model points. Covers zero mass (integral zero).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory _root_.Filter TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Radar

open Analysis.Langlands

variable {Ω : Type} [MeasurableSpace Ω]

/-- Blending on a model edit. -/
def BlendEdit (g : Ω → Gauge F) (μ : Measure Ω) (k : Ω → ℝ)
    (i : Bool) (d : B.D) (M N : F.Model) : Prop :=
  ∀ x, B.D.deg d i * (F.axisScope d M i).J x ((F.axisScope d M i).pt N) =
    ∫ z, k z * ((g z).Jpt x N - (g z).Jpt x M) ∂μ

/-- Blending law at the free model, for all solar observations. -/
structure Blend (g : Ω → Gauge F) (μ : Measure Ω) (k : Ω → ℝ)
    (i : Bool) (d : B.D) (f : Ω → ℝ) : Prop where
  val (x y) :
    B.D.deg d i * (F.axisScope d F.free i).J x ((F.axisScope d F.free i).sun y) =
      ∫ z, k z * (g z).scope.J x ((g z).scope.sun (dilate (f z) y)) ∂μ
  integrable (x y) :
    Integrable (fun z => k z * (g z).scope.J x ((g z).scope.sun (dilate (f z) y))) μ

structure Blending (R : Radar F) : Prop where
  edit_rel {M N : F.Model} (hm : M.Tame) (hn : N.Tame)
      {f} (hf : 0 ≤ f) (he : Near (B.rel f) M N) (i) :
    BlendEdit R.rel (kappa G) (fun z => if i then Age.u z else 1) i (B.rel f) M N
  edit_axis {M N : F.Model} {i p} (hp : p ∈ B.good) {f} (hf : 0 ≤ f)
      (he : Near (B.axis i (B.prime p f)) M N) :
    BlendEdit (R.axis i p) (phaseMeasure G p) (fun _ => 1) i (B.axis i (B.prime p f)) M N
  rel (i) {f : Age G} (hf : 0 ≤ f) (hc : f.Compact) :
    Blend R.rel (kappa G) (fun z => if i then Age.u z else 1) i (B.rel f) f
  axis (i) {p} (hp : p ∈ B.good) {f} (hf : 0 ≤ f) :
    Blend (R.axis i p) (phaseMeasure G p) (fun _ => 1) i (B.axis i (B.prime p f)) f

class BlendAPI : Prop where
  blends {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      {B : Surface G} {F : Fam B.D} [F.Sound]
      {R : Radar F} (h : R.Core) : R.Blending

theorem Core.blend [BlendAPI] [F.Sound] {R : Radar F} (h : R.Core) : R.Blending :=
  BlendAPI.blends h

end Radar

end OAI.NumberTheory.Langlands.BlochKato
