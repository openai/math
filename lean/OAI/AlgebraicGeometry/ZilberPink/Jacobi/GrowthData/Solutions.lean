module

public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.Geo.An.SolAff

/-!
# Solution spaces in semialgebraic air
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo Set Filter _root_.Topology

open CategoryTheory _root_.AlgebraicGeometry

variable {E A : Type} [Field E] [CommRing A] [Algebra E A] {i : E →+* ℂ}

-- Following Geo.SA.Scheme on scheme points
scoped instance : SACoord (Sol i A) where
  isCoord f := ∃ (a : A) (c : ℂ → ℝ), SACoord.isCoord c ∧ f = fun p => c (p a)

lemma air_iff {L : Type} [SACoord L] {p : L → Sol i A} {k : Set ℝ} :
    SA k p ↔ ∀ a, SA k (fun x => p x a) := by
  rw [SA.by_coord]
  constructor
  · intro h a
    refine SA.by_coord.mpr fun c hc => ?_
    exact h (c := fun y => c (y a)) ⟨a,c,hc,rfl⟩
  · rintro h _ ⟨a,c,hc,rfl⟩
    exact SA.by_coord.mp (h a) hc

scoped instance (k : Set ℝ) [CharZero E] [Algebra.IsAlgebraic ℚ E] [Algebra.FiniteType E A] :
    SAObject k (Sol i A) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E _
  let e : Sol i A ≃ (SFT.aff E A).π.An (Sp.pt i) := Sol.ptEquiv i A
  have := (SFT.aff E A).sft
  have := SA.an_object (k := k) (SFT.aff E A).π (SA.sp_const (Sp.pt i))
  refine SAObject.of_equiv e ?_ ?_
  · apply SA.subtype_iff.mpr
    exact SA.sp_pt (air_iff.mp SA.self)
  · have h : SA k (fun p : (SFT.aff E A).π.An (Sp.pt i) => (p.val : (Sp A).pt ℂ)) := SA.self.val
    exact air_iff.mpr (SA.toRingHom h)
