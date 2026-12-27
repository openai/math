module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Coordinates matching a lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)}

namespace Coord

open Module

def Mates (c : Coord V) (L : V.ZLattice p) : Prop :=
  ∀ x : V, x ∈ Set.range L.inc ↔ ‖c.b.equivFun x‖ ≤ 1

namespace Mates
variable {c : Coord V} {L : V.ZLattice p} (h : c.Mates L)

include h

lemma norm_inc (x) : ‖c.b.equivFun (L.inc x)‖ ≤ 1 :=
  (h _).mp ⟨x,rfl⟩

lemma repr_le (x) (i) : ‖c.b.repr (L.inc x) i‖ ≤ 1 :=
  (norm_le_pi_norm _ i).trans (h.norm_inc x)

lemma integral : c.Integral := by
  intro g i j
  have e : c.b j ∈ Set.range L.inc := (h _).mpr (by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Basis.equivFun_apply, Basis.repr_self_apply]
    split <;> simp)
  rcases e with ⟨x,ex⟩
  rw [ρ, LinearMap.toMatrix_apply, ← ex, ← L.inc.comm]
  exact h.repr_le _ i

/-- Coordinate equivalence on lattices. -/
def chart : L.T ≃ₗ[ℤ_[p]] (c.ι → ℤ_[p]) := by
  let f : L.T →ₗ[ℤ_[p]] (c.ι → ℤ_[p]) := {
    toFun := fun x i => ⟨_, h.repr_le x i⟩
    map_add' := fun x y => funext fun i => Subtype.ext <|
      show c.b.equivFun (L.inc (x+y)) i = _ from by rw [map_add, map_add]; rfl
    map_smul' := fun r x => funext fun i => Subtype.ext <|
      show c.b.equivFun (L.inc.hom (r • x)) i = _ from by
        rw [LinearMap.map_smulₛₗ, map_smul]; rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y e
    exact L.injective (c.b.equivFun.injective (funext fun i =>
      congrArg Subtype.val (congrFun e i)))
  · intro v
    obtain ⟨x,hx⟩ := c.b.equivFun.surjective (fun i => (v i : ℚ_[p]))
    obtain ⟨x,rfl⟩ := (h x).mpr (by
      rw [hx, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (v i).2)
    exact ⟨x, funext fun i => Subtype.ext (congrFun hx i)⟩

lemma chart_apply (x i) : (h.chart x i : ℚ_[p]) = c.b.equivFun (L.inc x) i := rfl

end Mates

lemma exists_mates (L : V.ZLattice p) : ∃ c : Coord V, c.Mates L := by
  classical
  let b := Free.chooseBasis ℤ_[p] L.T
  let c : Coord V := { ι := _, b := L.invertsP.basis b }
  refine ⟨c, fun x => ?_⟩
  have hc (y i) : c.b.equivFun (L.inc y) i = (b.equivFun y i : ℚ_[p]) :=
    L.invertsP.basis_repr b y i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [hc]; exact (b.equivFun y i).2
  · intro hx
    refine ⟨b.equivFun.symm (fun i => ⟨_, hx i⟩), c.b.equivFun.injective ?_⟩
    ext i
    rw [hc, b.equivFun.apply_symm_apply]

lemma exists_integral [IsModuleTopology ℚ_[p] V] [Module.Finite ℚ_[p] V] :
    ∃ c : Coord V, c.Integral := by
  obtain ⟨L⟩ := CRep.exists_zLattice p V
  obtain ⟨c,h⟩ := exists_mates L
  exact ⟨c,h.integral⟩

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
