module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Calibration
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shift

/-! # Background slope shift preserves calibration -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {E : Point} [Module E.R R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

namespace Layer
variable {A : Spectrum R} [A.Resonates E] {L : Layer A U}

theorem Measured.shift (m : L.Measured E) (s : U) :
    (L.shift (fun r => r • s)).Measured E where
  stone := m.stone
  compact _ _ := m.compact_family ..
  finite hi d := (m.tidy_ribbon hi s d).finite

theorem Calibrated.shift (k : L.Calibrated E) (m : L.Measured E) (hc : L.Closed) (s : U) :
    (L.shift (fun r => r • s)).Calibrated E := by
  intro I hi d n hn
  exact k.size_ribbon m hc hi hn s d

end Layer

namespace Budget

variable {B : Budget R U}

theorem shift_layer (hc : B.Closed) (s : U) :
    ((B.shift hc s).layer : Layer B.toSpectrum U) = B.layer.shift (fun r => r • s) :=
  Layer.toBudget_layer ..

theorem shift_luminous (hc : B.Closed) (hl : B.Luminous) (s : U) :
    (B.shift hc s).Luminous := by
  have h (I : Band) (d : U) : (B.shift hc s).ray I d = B.ray I (s+d) := by
    simpa only [ray, Layer.ray, smul_add] using B.shift_family hc s (I.lip_smul d)
  intro d x
  rw [h]
  intro hx
  obtain ⟨y,hy,hv,hx⟩ := hl hx
  refine ⟨y,hy,?_,hx⟩
  rw [h]
  exact hv

variable [B.toSpectrum.Resonates E]

instance shift_resonates (hc : B.Closed) (s : U) :
    (B.shift hc s).toSpectrum.Resonates E := ‹B.toSpectrum.Resonates E›

variable [B.FiniteLength E]

instance shift_finiteLength (hc : B.Closed) (s : U) :
    (B.shift hc s).FiniteLength E := by
  rw [finiteLength_iff]
  change Layer.Measured (A := B.toSpectrum) _ E
  rw [shift_layer]
  exact (B.measured E).shift s

theorem Radial.shift (hr : B.Radial E) (s : U) :
    (B.shift hr.closed s).Radial E where
  closed := B.shift_closed ..
  calibrated := by
    change Layer.Calibrated (A := B.toSpectrum) _ E
    rw [shift_layer]
    exact hr.calibrated.shift (B.measured E) hr.closed s
  shrink := by
    intro I hi d
    obtain ⟨c,hc⟩ := (I.lip_affine s d).exists_bound
    obtain ⟨C,hC,g⟩ := hr.shrink hi c
    refine ⟨C,hC,fun J h => ?_⟩
    rw [B.shift_wire]
    exact ((B.wire_tidy E (hi.mono h) c).dime_le
      (B.layer.family_le_level (fun _ hr => hc _ (Band.range_mono h hr)))).trans (g J h)

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
