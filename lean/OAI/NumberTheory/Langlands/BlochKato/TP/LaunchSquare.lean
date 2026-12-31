module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Plates
import OAI.NumberTheory.Langlands.BlochKato.TP.Embedding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Front

/-!
# From Gallery to Cadre square law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio Pad

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K))) (E : Point) [Module E.R R]
  [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

private theorem cadre_square (cl : B.Closed)
    {c : Catalog (Profile K) (Pole K)} {A : Chart (Pole K)}
    (gallery : c.Gallery A w B E)
    (cw : c.width = Pole.width) (aw : A.width = Pole.width)
    (U : Coef)
    (tidy : ∀ d, E.Tidy (B.pulse U d))
    (length : ∀ d, E.dime (B.pulse U d) = A.vol w d * Real.log (Nat.card U)) :
    ((B.cadre E w).rect U).OK c.pulse := by
  let X : Rectangular K E := {
    A := Pulse B U
    W d := B.slot E U (d, 0)
    t := coefWeight w.b w.b_pos U }
  refine Rectangular.ok_of_embedding (Y := X) _ (B.includeCadre_injective E w U)
    (B.includeCadre_image E w U) rfl ?_
  have m : X.Matches A w 0 (Real.log (Nat.card U)) :=
    ⟨aw, rfl, rfl, by rw [show ((0,0) : Cost (Pole K)) = 0 from rfl, A.vol_zero, one_mul]; rfl⟩
  have wire (d) : (X.W d).toAddSubgroup = B.pulse U (d, 0) := B.slot_add cl _
  have front := gallery.front_slot U
  have coin : (E.coin (X := X.A)) = fun V => (E.length V).toReal := by
    funext V
    rw [E.length_submodule]
    rfl
  rw [coin] at front
  refine m.of_front (c := c.pulse) (W := B.slot E U) ?_ cw front fun d => rfl
  refine ⟨RR.clear_of_stone (tidy 0).stone, ?_, ?_, ?_⟩
  · intro d e
    change B.slot E U _ = B.slot E U _ ⊓ B.slot E U _
    rw [← B.slot_inf cl]
    exact congrArg (B.slot E U) (Prod.ext rfl (inf_idem ..).symm)
  · intro d
    have h : E.Tidy (X.W d).toAddSubgroup := by rw [wire]; exact tidy _
    exact h.stone.submodule h.compact
  · intro d
    rw [E.length_submodule, m.vol, ← length]
    change E.size (X.W d).toAddSubgroup = _
    rw [wire]
    exact (ENNReal.ofReal_toReal (tidy _).finite).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad ED Local

variable {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  [Fintype d]

open ED.Code

variable [Division] [TorsionData] [Phases]

theorem ready [RadAPI] {R : Rates K} {χ : Chime K d} {w : Widths}
    (sound : χ.Sound) (spare : χ.Spare)
    (rendered : Rendered w.b) (small : ∀ i, w.b i ≤ 1) (aperture : w.l = Local.aperture)
    (triangular : R.catalog.Triangular)
    (W : World (Chart.little K) w χ.weight)
    (gallery : R.catalog.Gallery (Chart.little K) w W.B W.E)
    (slot : Slot.Show (Chart.little K) w R.catalog (R.mix χ) W.B W.E χ.weight W.m) :
    Ready R χ w W := by
  have cl := W.excellent.radial.closed
  refine ⟨sound, spare, rendered, small, aperture, triangular, gallery, slot, ?_, ?_, ?_⟩
  · intro U
    have solid := W.excellent.solid_pulse U
    apply W.B.cadre_square W.E w cl gallery rfl rfl U solid.ok
    intro d
    rw [← Aspect.standard_vol]
    exact solid.length d
  · intro G _ _ x y ne
    refine Light.lit_pad rfl ?_ (gallery.front_slot G).clear ne trivial trivial
    simp_rw [Budget.slot_add cl]
    exact W.excellent.solid_pulse G
  · intro I h Y hY x y ne
    refine Light.lit_pad rfl ?_ (Light.clear_pulse (Light.clear_mounted ?_)) ne trivial trivial
    · simp_rw [hY]
      exact W.excellent.solid_ray h
    · simp_rw [hY]
      exact (gallery.front_ray h).clear

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
