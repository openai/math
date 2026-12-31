module

public import OAI.NumberTheory.Langlands.BlochKato.Radar

/-! # Symmetries on trajectories -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace FamSym

variable (σ : F.Aut) (p : Nat.Primes)

@[simp] theorem monoCut (a b x) : σ (F.monoCut p a b x) = F.monoCut p a b (σ x) :=
  σ.cut _ x

@[simp] theorem triangle (s t x) : σ (F.triangle p s t x) = F.triangle p s t (σ x) := by
  simp only [Fam.triangle, OrderIso.map_iSup, monoCut]

@[simp] theorem rail (s a t) : σ (F.rail p s a t) = F.rail p s a t := by
  rw [Fam.rail, triangle, Fam.val_free, scalar]

end FamSym

variable {p : Nat.Primes} {s : ℝ} {x}

theorem Fam.Track.aut (hx : F.Track p s x) (σ : F.Aut) : F.Track p s (σ ∘ x) where
  anti _ _ h := σ.iso.monotone (hx.anti h)
  step t _ _ ha hb := by
    simp only [Function.comp_apply, ← σ.monoCut]
    exact σ.iso.monotone (hx.step t ha hb)
  bounds := by
    obtain ⟨a,b,ha,hb⟩ := hx.bounds
    exact ⟨a,b,fun t => (σ.rail ..).symm.trans_le (σ.iso.monotone (ha t)),
      fun t => (σ.iso.monotone (hb t)).trans_eq (σ.rail ..)⟩

end OAI.NumberTheory.Langlands.BlochKato.Section
