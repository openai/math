module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred

/-!
# Labeling fibers of finite étale covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

variable {R K S : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Algebra R K] {Y : Land}

/-- Labeling the fibers of a finite étale cover, at any prolongation
of a point to R⁺. The Galois action controls changes of prolongation. -/
structure OrbitChart (ρ : Gabs K →* Equiv.Perm S) (f : Y ⟶ spec R) where
  fin : FinMap f
  et : Et f
  label : ∀ {x}, Branch K x → ({y // f y = x} ≃ S)
  act : ∀ ⦃x⦄ (u : Branch K x) (σ : Gabs K) y, ρ σ (label (u.act σ) y) = label u y
  jet : ∀ ⦃y z⦄ (s : Jet y z) (v : JetBranch K (s.map f)),
    label v.left ⟨y, rfl⟩ = label v.right ⟨z, rfl⟩

namespace OrbitChart

variable {ρ : Gabs K →* Equiv.Perm S} {f : Y ⟶ spec R} (c : OrbitChart ρ f)

/-- Section assigning a label when given a branch. -/
def atPt (y) (u : Branch K (f y)) : S :=
  c.label u ⟨y, rfl⟩

theorem jet_same {y z} {x x'} (s : Jet y z) {t : Jet x x'}
    (e : (s.map f).Same t) (v : JetBranch K t) :
    c.label v.left ⟨y, e.src⟩ = c.label v.right ⟨z, e.tgt⟩ := by
  obtain ⟨rfl, rfl, e⟩ := e
  cases e
  exact c.jet s v

theorem jet_labeled {x x'} {t : Jet x x'} (v : JetBranch K t) (i : S) :
    ∃ s : Jet ((c.label v.left).symm i).val ((c.label v.right).symm i).val,
      (s.map f).Same t := by
  obtain ⟨⟨y, rfl⟩, rfl⟩ := (c.label v.left).surjective i
  rw [Equiv.symm_apply_apply]
  revert x'
  apply c.et.jet_ind y
  intro z t v
  rw [c.jet, Equiv.symm_apply_apply]
  exact ⟨_, .refl _⟩

theorem jet_galois [Countable K] (p : Pin K) (σ : Gabs K) (i : S) :
    let b := (c.label (.germ R p)).symm
    ∃ s : Jet (b i).val (b (ρ σ i)).val, (s.map f).Same ((p.jet p σ).map (germPt R K)) := by
  dsimp only
  let u := Branch.germ R p
  have : (c.label u).symm (ρ σ i) = (c.label (u.act σ)).symm i :=
    (c.label u).injective (by rw [Equiv.apply_symm_apply, ← c.act u σ, Equiv.apply_symm_apply])
  rw [this]
  exact c.jet_labeled (.pin _ _ _ _ (plus_to_germ R) σ) i

end OrbitChart
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
