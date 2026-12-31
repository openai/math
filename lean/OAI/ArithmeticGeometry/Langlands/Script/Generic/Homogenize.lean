module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.BasedPoly
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Homogenizing a system of cuts
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac} [Scalar C] [Abel C] {X : C}
variable {S T : Param d → Sb X} {W V : Width d}

/-- Defined by one homogeneous kernel. -/
def AtWidth (S : Param d → Sb X) (W : Width d) : Prop :=
  ∃ (Y : C) (f : Param d → Mor X Y), Based (gamma W) f ∧ S = fun c => (f c).ker

theorem AtWidth.inf (h : AtWidth S W) (k : AtWidth T W) :
    AtWidth (fun c => S c ⊓ T c) W := by
  obtain ⟨Y, f, hf, rfl⟩ := h
  obtain ⟨Z, g, hg, rfl⟩ := k
  refine ⟨_, _, hf.pair hg, funext fun c => ?_⟩
  ext x
  simp

variable [TorsionLaws]

theorem AtWidth.grow (h : AtWidth S W) (hv : V.Nonneg) : AtWidth S (W + V) := by
  obtain ⟨Y, f, hf, rfl⟩ := h
  obtain ⟨s⟩ := seed_exists V hv
  let m (c : Param d) (j : s.J) := s.f j c • f c
  refine ⟨_, (fun c => bipro.lift (m c)), Based.lift (fun j => hf.grow (s.mem j)), ?_⟩
  funext c
  ext x
  simp [m, Scalar.smul_act]

  obtain ⟨i, hi⟩ := s.nonzero c
  exact ⟨fun e _ => .inr e, fun e => (e i).resolve_left hi⟩

theorem Cut.at_width (h : Cut S) : ∃ W : Width d, W.Nonneg ∧ AtWidth S W := by
  induction h with
  | const S =>
      refine ⟨0, Width.nonneg_zero, _, _, Based.leaf gamma_one S.proj, ?_⟩
      simp [blade_def]
  | ker hw hp => exact ⟨_, hw, _, _, poly_iff.mp hp, rfl⟩
  | inf _ _ ih ik =>
      obtain ⟨W, hw, h⟩ := ih
      obtain ⟨V, hv, k⟩ := ik
      refine ⟨_, hw.add hv, (h.grow hv).inf ?_⟩
      rw [add_comm]
      exact k.grow hw

end OAI.ArithmeticGeometry.Langlands.Script.Generic
