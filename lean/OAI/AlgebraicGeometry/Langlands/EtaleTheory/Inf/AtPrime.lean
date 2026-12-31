module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Fiber
public import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-!
# Vanishing near each prime
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open CategoryTheory NumberTheory.Langlands.AG Space

variable [Concrete] {R : CommAlgCat.{0} ℤ}

lemma psh_zero (A : Psh (Spec R)) (z : A.Ob)
    (h : ∀ q : zariski.Pt (Spec R), A.η zariski q.x z = 0) :
    ZLocal R (fun φ ↦ A.ρ (Spec.map φ) z = 0) := by
  intro p
  obtain ⟨q,e⟩ := zariski.loc_surjective _ (point (X := Spec R) (𝟙 R) p)
  obtain ⟨N,g⟩ := (A.η_eq_zero ..).mp (h q)
  have m : point (X := Spec R) (𝟙 R) p ∈ Set.range (ptMap N.u) := by
    obtain ⟨t⟩ := (Site.probe_point q.probe).1
    rw [← e,q.loc_eq t]
    exact ⟨ptMap N.t t, by rw [← ptMap_comp,N.w]⟩
  refine ((Concrete.zar N.chart).near m).mono ?_
  rintro _ φ ⟨x,hx⟩
  have eq : ofPoint x ≫ N.u = Spec.map φ := by rw [ofPoint_comp,hx]; rfl
  rw [← eq,← A.r_ρ,g,map_zero]

variable {A B : Coeff (Spec R)} {f : A.Hom B}

lemma fiber_zero (h : f.Local zariski) (i) (z : (f.fiber.H i).Ob) :
    ZLocal R (fun φ ↦ (f.fiber.H i).ρ (Spec.map φ) z = 0) :=
  psh_zero _ _ fun q ↦ (h.fiber q i).elim _ _

lemma local_at [IsLocalRing R] (h : f.Local zariski) : f.atX.QI := by
  have e (i) (z : (f.fiber.H i).Ob) : z = 0 :=
    ((f.fiber.H i).ρ_id z).symm.trans (fiber_zero h i z).localRing
  exact f.atX.qi_fiber.mpr fun i ↦ ⟨fun a b ↦ (e i a).trans (e i b).symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

