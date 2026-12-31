module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot
public import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Plain pulse slot lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Budget

open Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {a b : U}

theorem of_mem_pulse_ray {G : Type*} [AddCommGroup G] (hc : B.Closed) {x : Label B.Trunc G} :
    Color.of B.quiet x ∈ B.pulse G a ↔
      ∀ i, (Label.cell x i).val ∈ B.ray .unit a :=
  B.of_mem_pulse hc

theorem pulse_inf (hc : B.Closed) (G : Type*) [AddCommGroup G] (a b : U) :
    B.pulse G (a ⊓ b) = B.pulse G a ⊓ B.pulse G b := by
  ext x
  obtain ⟨x,rfl⟩ := Color.of_surjective _ x
  simp only [AddSubgroup.mem_inf, of_mem_pulse_ray hc, B.ray_inf hc, forall_and]

variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {G : Type} [AddCommGroup G]

theorem slot_add (hc : B.Closed) (a : U) :
    (B.slot E G a).toAddSubgroup = B.pulse G a := by
  apply (flat_regular hc).slot_of_stable
  rw [cone, flat_family]
  intro m x hx
  constructor
  · rw [B.mem_part, B.equiv_slice E _ m x, B.mem_part.mp hx.1]
  · intro J hJ p hp
    rw [B.equiv_slice E _ m x]
    exact (B.wire_compact E J p).stable m (hx.2 J hJ p hp)

theorem mem_slot (hc : B.Closed) {x : Pulse B G} :
    x ∈ B.slot E G a ↔ x ∈ B.pulse G a := by rw [← B.slot_add (E := E) hc]; rfl

theorem of_mem_slot (hc : B.Closed) {x : Label B.Trunc G} :
    Color.of B.quiet x ∈ B.slot E G a ↔ ∀ i, (Label.cell x i).val ∈ B.ray .unit a :=
  (B.mem_slot hc).trans (B.of_mem_pulse_ray hc)

theorem slot_inf (hc : B.Closed) (a b : U) :
    B.slot E G (a ⊓ b) = B.slot E G a ⊓ B.slot E G b := by
  ext
  simp only [Submodule.mem_inf, B.mem_slot hc, B.pulse_inf hc, AddSubgroup.mem_inf]

theorem slot_mono (hc : B.Closed) (ha : a ≤ b) :
    B.slot E G a ≤ B.slot E G b :=
  slot_le (B.pulse_mono hc ha)

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
