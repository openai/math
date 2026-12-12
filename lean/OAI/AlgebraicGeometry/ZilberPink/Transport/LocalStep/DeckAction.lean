module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.JetData
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.FiniteRoots
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ChangeProof

/-!
# Deck action
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

lemma Split.over (d : Split P ℂ) {z} {x : Frame F} (h : Plane.Lit d.k d.s z x) :
    ∃ p : (d.up F) →+* ℂ,
      p.comp (d.light F) = .id _ ∧ p.comp (d.inc F) = x ∧
      p (Jet.coord d.cage (d.up F)) = z := by
  obtain ⟨p,l,r⟩ := d.exists_lift (.id ℂ) x ⟨h.fk,h.fs,rfl⟩
  exact ⟨p,l,r,by rw [← d.inc_w,← RingHom.comp_apply,r]; exact h.fw⟩

open Jet

variable [Fintype G] {L : TensorBand}

lemma PlaneStep.pair_deck (a : Anchor P) (o : PlaneStep F) (c₁ : ℕ) (ρ : G →* Token L)
    {σ s z z'} {x y : Frame F} (hx : Plane.Lit σ s z x) (hy : Plane.Lit σ s z' y) (g h : G) :
    o.pair c₁ ρ (F.push g x) (F.push h y) =
      token L (ρ h) * o.pair c₁ ρ x y * token L (ρ g⁻¹) := by
  obtain ⟨d,rfl,rfl⟩ := arch_split a σ s
  obtain ⟨p,-,rfl,-⟩ := d.over hx
  obtain ⟨q,-,rfl,-⟩ := d.over hy
  funext l i n
  rw [← d.push_inc,← d.push_inc]
  simp only [pair, Pi.mul_apply]
  rw [← d.step o qbar.subtype, ← d.step o qbar.subtype,
    Change.of_prerequisites.moves.push g h (d.live ..) (d.live ..),
    turn,reindex_pmat,map_inv]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
