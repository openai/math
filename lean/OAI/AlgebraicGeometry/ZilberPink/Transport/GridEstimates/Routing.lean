module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.FieldExtension

/-!
Send contract to PacketField.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

open Adapter

namespace MeshSignal

variable {n : Groups.FI} {R : Region} (b : MeshSignal n R)
  {I : Type} {L : Leaf I} {d : PacketField L} {k C η : ℝ} {N : ℕ} {p : TestPlan}

structure Posts (d : PacketField L) (k C η : ℝ) (N : ℕ)
    (c : Contract n p d.K k) : Prop where
  fee : c.M = Adapter.Pool.fee N
  paid (X β : ℝ) : b.p.Charged b.l X N → ModeEstimates.Fit k η (pitch k C β) N → c.Paid β X
  works (X β J T A δ : ℝ) (t : unitInterval) (τ : ℝ)
    (s : ThermalData k) (x : Spin → s.c.fuel.A (pairedTest R n).X) {i} (q : Pick L i) :
    b.p.Charged b.l X N → ModeEstimates.Fit k η (pitch k C β) N →
    b.p.Aired q.σ (pitch k C β) → Rest N η J T A δ t τ →
    Lit (b.tone q.σ k C β) x N η J T A δ → p.Fits R →
    c.Plays β s (d.sel q) R J T t τ (MeshData.keys ⟨n,R⟩ s x)

def Routed (d : PacketField L) : Prop :=
  ∀ k C η N p, ∃ c : Contract n p d.K k, b.Posts d k C η N c

lemma district (L : Leaf I) : ∃ d₀ : PacketField L, ∀ d : PacketField L, d₀.K ≤ d.K → b.Routed d := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : qbar, IsPrimitiveRoot z b.p.e := by
    have h := Complex.isPrimitiveRoot_exp b.p.e (NeZero.ne _)
    exact ⟨⟨_, (h.isIntegral b.p.e.pos).tower_top (A := ℚ)⟩,
      .of_map_of_injective h qbar.val.injective⟩
  obtain ⟨d₀,cov⟩ := PacketField.exists_covers L (insert z b.o.2.1)
  refine ⟨d₀,fun d le k C η N p => ?_⟩
  have cov' : d.Covers (insert z b.o.2.1) := by
    intro x hx
    obtain ⟨y,rfl⟩ := cov hx
    exact ⟨IntermediateField.inclusion le y,rfl⟩
  obtain ⟨ζ,e⟩ := cov' (Finset.mem_insert_self z _)
  rw [←e] at hz
  have cv := cov'.mono (Finset.subset_insert _ _)
  let f β : PrescribedBranch d.K :=
    ⟨b.p.e,ζ,hz.of_map_of_injective d.φ.injective,pitch k C β⟩
  refine ⟨b.g.sale d.φ p N f k η, rfl, ?_, ?_⟩
  · intro X β h fit
    exact b.g.paid cv h fit rfl rfl
  intro X β J T A δ t τ s x i q h fit air r lit hp
  exact MeshData.play (f:=f) (σ:=q.σ) (g:=b.g)
    ⟨fit,h.rate,rfl,cv,air⟩ r lit hp

end MeshSignal
end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
