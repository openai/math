module

public import OAI.AlgebraicGeometry.Langlands.Betti.Bt.Contact
public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.LocalExact.Local
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBasis
import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Transform

/-! # Contact with smooth Betti -/

public section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space HTheory

theorem contact [Concrete] [LynFacts] [LynBasis]
    (c : An.Claims) (l : LocalExact) {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ]
    (w : Mu.Wheel (spec ℂ) ℓ) :
    ∃ η, Bt.Contact (w := w) η := by
  have : LocalAn := by
    refine ⟨fun f _ hf => IsLocalHomeomorph.mk _ fun x => ?_⟩
    obtain ⟨e, hx, h⟩ := c.etale ‹_› hf x
    let s := {x | An.map f x = e x}
    exact ⟨e.restr s, ⟨hx, mem_interior_iff_mem_nhds.mpr h⟩,
      fun _ hy => interior_subset (s := s) hy.2⟩
  have good {X} (hx : SP X) :
      IsScheme X.left ∧ CompactSpace (An X) ∧ Nice (An X) :=
    let h := SS.of_proper hx.smooth hx.proper
    ⟨h.scheme, An.compact hx.proper, c.nice h⟩
  let η : Z.Map (Bt.adic w) Bt.theory := fun {X} hx =>
    have := (good hx).1
    have := (good hx).2.1
    have := (good hx).2.2
    transform ℓ X l
  refine ⟨η, ?_, ?_, ?_⟩
  · intro X Y hx hy f n x
    obtain ⟨_, _, _⟩ := good hx
    obtain ⟨_, _, _⟩ := good hy
    exact (transform_nat ℓ l f n x).symm
  · intro X Y hx hy f e n x
    obtain ⟨_, _, _⟩ := good hx
    obtain ⟨_, _, _⟩ := good hy
    exact (transform_anti ℓ l e n x).symm
  · intro hp
    change SP Sphere.P at hp
    obtain ⟨_, _, _⟩ := good hp
    exact transform_ne ℓ l

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
