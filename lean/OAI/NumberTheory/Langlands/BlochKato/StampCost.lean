module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Charging jet costs

Every rank-zero charge-zero stamp has finite total jet budget.
For common applications see `stamp_link` and `stamp_join` in
`Transverse.Stamp`.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter _root_.MeasureTheory
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F}

theorem Stamp.cost {x y : F} {c} (s : Stamp x y 0 0 c) (h : R.JetLaws) :
    R.J x y = ENNReal.ofReal c :=
  h.J_of_limit s.tendsto

theorem Stamp.finite_cost {x y : F} {c} (s : Stamp x y 0 0 c) (h : R.JetLaws) :
    R.J x y ≠ ⊤ := by rw [s.cost h]; exact ENNReal.ofReal_ne_top

end OAI.NumberTheory.Langlands.BlochKato.Transverse

namespace OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws

open Section Filter _root_.MeasureTheory
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} (h : R.JetLaws)

include h

theorem cost_p {p} (hp : p ∈ B.good) (x y : F) :
    ∫⁻ z, R.j p z x y ∂legMeasure G p ≤ R.J x y :=
  le_trans (ENNReal.le_tsum (f := fun q : B.good => ∫⁻ z, R.j q z x y ∂legMeasure G q) (⟨p,hp⟩ : B.good)) (h.cost x y)

theorem cost_sum (S : Finset Nat.Primes) (hs : ∀ p ∈ S, p ∈ B.good) (x y : F) :
    ∑ p ∈ S, ∫⁻ z, R.j p z x y ∂legMeasure G p ≤ R.J x y := by
  let e : ↥S ↪ B.good := ⟨fun p => ⟨p.val,hs _ p.2⟩, fun p q h => Subtype.ext
    (congrArg (fun t : B.good => t.val) h)⟩
  refine le_trans ?_ (h.cost x y)
  have h' := ENNReal.sum_le_tsum (s := Finset.univ.map e)
    (f := fun p : B.good => ∫⁻ z, R.j p z x y ∂legMeasure G p)
  rw [Finset.sum_map] at h'
  rw [← Finset.sum_attach]
  exact h'

theorem ae_finite {x y : F} (hf : R.J x y ≠ ⊤) {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂legMeasure G p, R.j p z x y ≠ ⊤ :=
  (ae_lt_top' (h.meas hp x y)
    ((h.cost_p hp x y).trans_lt (lt_top_iff_ne_top.mpr hf)).ne).mono fun _ => ne_of_lt

theorem integrable {x y : F} (hf : R.J x y ≠ ⊤) {p} (hp : p ∈ B.good) :
    Integrable (fun z => (R.j p z x y).toReal) (legMeasure G p) :=
  integrable_toReal_of_lintegral_ne_top (h.meas hp x y)
    ((h.cost_p hp x y).trans_lt (lt_top_iff_ne_top.mpr hf)).ne

theorem cost_sum_real (S : Finset Nat.Primes) (hs : ∀ p ∈ S, p ∈ B.good)
    {x y : F} (hf : R.J x y ≠ ⊤) :
    ∑ p ∈ S, ∫ z, (R.j p z x y).toReal ∂legMeasure G p ≤ (R.J x y).toReal := by
  refine Eq.trans_le ?_ (ENNReal.toReal_mono hf (h.cost_sum S hs x y))
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p hp => integral_toReal (h.meas (hs p hp) _ _)
      ((h.ae_finite hf (hs p hp)).mono fun _ => lt_top_iff_ne_top.mpr)
  · exact fun p hp => ((h.cost_p (hs p hp) x y).trans_lt (lt_top_iff_ne_top.mpr hf)).ne

end OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
