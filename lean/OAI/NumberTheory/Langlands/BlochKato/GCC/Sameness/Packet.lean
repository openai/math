module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.SameTransfer
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Action
import OAI.NumberTheory.Langlands.FRep.Char
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.Unitary

/-!
# Twisted trace packets

A character and associated twisted trace, of an invertible item.
Transfer at multiplicity one applies to packets. We use three operations:
pullback, ordinary tensor, and cyclic tensor (next file).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {H : Type} [Group H] [TopologicalSpace H]

def Packet (θ : H → H) (χ t : H → ℂ) : Prop :=
  ∃ (X : FRep ℂ H) (u : X ≃ₗ[ℂ] X), X.UNITARY ∧ Item θ X u.toLinearMap ∧
    χ = X.char ∧ t = tt X u.toLinearMap

variable {θ : H → H} {χ t : H → ℂ}

lemma active_packet {y : UDual H} {u : y.rep ≃ₗ[ℂ] y.rep}
    (hu : Item θ y.rep u.toLinearMap) :
    Packet θ y.char (tt y.rep u.toLinearMap) :=
  ⟨y.rep, u, y.urep.rep_UNITARY, hu, y.urep.char_rep.symm, rfl⟩

lemma once_char (y : UDual H) : Once y y.char := by
  intro V hV
  have e : V.rep.Iso y.rep := by
    rw [V.rep_UNITARY.semisimple.iso_iff_char_eq y.simple.semisimple,
      V.char_rep, y.urep.char_rep]
    exact funext hV
  rw [(FRep.Iso.refl y.rep).homDim e, y.simple.homDim_self]

lemma Packet.once (q : Packet θ χ t) {r : H → H → Prop} {d : UDual H → ℂ}
    (s : Transfer θ r d) (full : ∀ k, ∃ h, r h k) (surj : Function.Surjective θ)
    {c : ℂ} (match_c : Scales r t c)
    (y : UDual H) (active : ∃ u : y.rep ≃ₗ[ℂ] y.rep, Item θ y.rep u.toLinearMap)
    (m : Once y χ) : d y = c := by
  obtain ⟨X, e, hx, he, rfl, rfl⟩ := q
  obtain ⟨u, hu⟩ := active
  refine s.once full surj hx he e.injective match_c y ?_ u hu
  obtain ⟨V, h⟩ := hx
  rw [(FRep.Iso.refl y.rep).homDim h]
  apply m
  rw [h.char, V.char_rep]
  intro; rfl

lemma Packet.pull (q : Packet θ χ t) (a : H ≃ₜ* H) (ψ : H → H)
    (ha : ∀ h, a (ψ h) = θ (a h)) :
    Packet ψ (χ ∘ a) (t ∘ a) := by
  obtain ⟨X, e, hx, he, rfl, rfl⟩ := q
  refine ⟨X.comp a.toMonoidHom, e, hx.comp _ a.continuous, fun h x => ?_, rfl, rfl⟩
  change e.toLinearMap (X.ρ (a h) x) = X.ρ (a (ψ h)) _
  rw [ha]
  exact he _ _

open TensorProduct

lemma Packet.tensor (q : Packet θ χ t) {χ' t' : H → ℂ} (q' : Packet θ χ' t') :
    Packet θ (χ * χ') (t * t') := by
  obtain ⟨X, e, hx, he, rfl, rfl⟩ := q
  obtain ⟨Y, f, hy, hf, rfl, rfl⟩ := q'
  refine ⟨X.tensor Y, TensorProduct.congr e f, hx.tensor hy, ?_,
    (X.char_tensor Y).symm, ?_⟩
  · intro h v
    have c : map e.toLinearMap f.toLinearMap ∘ₗ map (X.ρ h) (Y.ρ h) =
        map (X.ρ (θ h)) (Y.ρ (θ h)) ∘ₗ map e.toLinearMap f.toLinearMap := by
      rw [← map_comp, ← map_comp]
      exact congrArg₂ map (LinearMap.ext (he h)) (LinearMap.ext (hf h))
    exact DFunLike.congr_fun c v
  · funext h
    symm
    change LinearMap.trace ℂ _
      (map (X.ρ h) (Y.ρ h) ∘ₗ map e.toLinearMap f.toLinearMap) = _
    rw [← map_comp]
    exact LinearMap.trace_tensorProduct' ..

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
