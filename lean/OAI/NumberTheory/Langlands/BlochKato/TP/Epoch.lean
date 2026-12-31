module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Point actions on pulses and quiet elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R]

namespace Spectrum

variable (A : Spectrum R) (E : Point) [Module E.R R] [A.Resonates E]

instance : Label.Stage E A.Trunc :=
  ⟨A.onTrunc.smul_one E, A.onTrunc.smul_mul E⟩

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc in
theorem stone_trunc (h : E.Stone R) : E.Stone A.Trunc := by
  refine h.sub (A.equiv_val E) val_injective ?_
  have he : Set.range (val (A := A)) = {x | A.cut 1 x = x} := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.below, fun hx => ⟨Trunc.mk x hx, rfl⟩⟩
  rw [he]
  exact h.equalizer h (A.equiv_cut E 1) (.id E R)

end Spectrum

namespace Budget

variable {U : Type} [AddCommGroup U] [Lattice U]
variable (B : Budget R U) (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

open Spectrum Trunc

theorem quiet_compact : E.Compact (B.quiet : Set B.Trunc) := by
  have h := B.stone E
  have k := B.toSpectrum.stone_trunc E h
  have he : (B.quiet : Set B.Trunc) =
      val ⁻¹' ((B.wire .unit 0 : Set R) ∩ ⋂ a > (0:ℝ), {x | B.cut a x = x}) := by
    ext x
    change x ∈ B.quiet ↔ x.val ∈ B.wire .unit 0 ∧ _
    simp only [mem_quiet, Budget.mem_wire, val_mem, true_and, Set.mem_iInter]
    rfl
  rw [he]
  exact k.preimage h (B.equiv_val E)
    (h.inter (B.wire_compact E ..)
      (h.iInter fun a => h.iInter fun _ => h.equalizer h (B.equiv_cut E a) (.id E R)))

instance : Color.Safe E B.quiet := ⟨(B.quiet_compact E).stable⟩

example (G : Type) [AddCommGroup G] : Module E.R (Pulse B G) := inferInstance

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
