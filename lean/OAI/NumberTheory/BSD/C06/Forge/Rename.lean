module

public import OAI.NumberTheory.BSD.C06.Orient.Edges
public import OAI.NumberTheory.BSD.C06.Forge.TestDef
public import OAI.NumberTheory.BSD.C06.Rename.Basic

/-!
# Scores of an edge using a standard renaming
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

namespace Edge

theorem stdEq (c : Color) :
    RenameEq (base c).scope (twin c).scope (stdRename c) :=
  ⟨renames _,(twin_scope _).symm⟩

end Edge

namespace Forge

open Edge EP

/-- Approximate success with error ε and phase bound r, at scale s.
P is the polynomial for the base edge, Q for it joined with a renamed copy. -/
structure Scores (c : Color) (ε r s : ℝ) (P Q : Poly) : Prop where
  pos : 0 < s
  diag (a b : ℝ) : P (a • (base c).a.sq + b • (base c).b.sq) = s * (a+b)
  pair : s^2 * (1-ε) ≤ testPair (base c) (twin c) Q
  phase : c = .M → testPhase (base c) (twin c) Q ≤ s^2 * r

namespace Scores

variable {c : Color} {ε r s : ℝ} {P Q : Poly}

theorem scale (h : Scores c ε r s P Q) (t : ℝ) (ht : 0 < t) :
    Scores c ε r (t*s) (t • P) (t^2 • Q) where
  pos := mul_pos ht h.pos
  diag a b := by rw [Poly.smul_apply,h.diag,mul_assoc]
  pair := by rw [map_smul,smul_eq_mul,mul_pow,mul_assoc]; gcongr; exact h.pair
  phase e := by rw [map_smul,smul_eq_mul,mul_pow,mul_assoc]; gcongr; exact h.phase e

theorem normalize (h : Scores c ε r s P Q) :
    Scores c ε r 1 (s⁻¹ • P) (s⁻¹^2 • Q) := by
  simpa [h.pos.ne'] using h.scale s⁻¹ (inv_pos.mpr h.pos)

open Filter
open scoped Topology

/-- Closedness for fixed scale (here also fixed phase bound). -/
theorem limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → ℝ} {p q : ι → Poly} (h : ∀ᶠ i in l, Scores c (a i) r s (p i) (q i))
    (ha : Tendsto a l (𝓝 ε))
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) :
    Scores c ε r s P Q where
  pos := h.exists.choose_spec.pos
  diag a b := tendsto_nhds_unique_of_eventuallyEq
    (((Poly.evalL _).continuous.tendsto P).comp hp)
    tendsto_const_nhds
    (h.mono fun _ g => g.diag a b)
  pair := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub ha))
    (((testPair _ _).continuous.tendsto Q).comp hq)
    (h.mono fun _ g => g.pair)
  phase e := le_of_tendsto_of_tendsto
    (((testPhase _ _).continuous.tendsto Q).comp hq)
    tendsto_const_nhds
    (h.mono fun _ g => g.phase e)

end Scores
end Forge
end OAI.NumberTheory.BSD.C06
