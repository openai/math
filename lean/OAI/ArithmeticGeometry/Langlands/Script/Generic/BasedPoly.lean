module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based.BasedArrow
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Spaces
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Polynomial families
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]

variable {W V : Width d} {A : Type*} [AddCommGroup A] [Module K0 A]
variable {p : Param d → A}

theorem poly_iff : Poly W p ↔ Based (gamma W) p := by
  constructor
  · rintro ⟨I, _, f, v, hf, e⟩
    rw [funext e]
    exact Based.sums (fun i => .leaf (hf i) (v i))
  · intro h
    obtain ⟨I, _, f, v, hf, rfl⟩ := h.expand
    exact ⟨I, _, f, v, hf, fun _ => Finset.sum_apply ..⟩

theorem Based.grow [TorsionLaws] (hp : Based (gamma W) p) {g} (hg : g ∈ gamma V) :
    Based (gamma (W + V)) (fun x => g x • p x) := by
  rw [add_comm]
  exact (Based.scalar hg).prod (fun _ hf _ hk => gamma_mul hf hk) (LinearMap.lsmul K0 A) hp

end OAI.ArithmeticGeometry.Langlands.Script.Generic
