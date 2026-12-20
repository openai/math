module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Flood
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Choice

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT

/-- Microscopic expansion. Address by block then palette color;
detect matches first by primary scores on blocks, then palette scores. -/
theorem Activates.light {claim : ℝ} (e : Activates A 1 claim) : Light A claim := by
  obtain ⟨C,g,h⟩ := e
  choose L gd using fun k => Grid.exists_good g.spec (g.block k)
  let P : Prism A :=
    { G := C.G, T := C.s.tint, K := (k : C.Key) × (L k).Key
      F := fun ka => (L ka.1).facet ka.2 }
  refine ⟨P,g.spec.tint,g.range,g.grouping,fun ka => (gd _).facet ka.2,?_,?_,?_⟩
  · intro a b c _ _ _ _ _ _ he
    exact g.chi a.1 b.1 c.1 _ _ _ _ _ _ he
  · rintro ⟨k,a⟩ ⟨l,b⟩ ⟨m,c⟩
    dsimp only [P,Grid.facet,Grid.x,Grid.y,Grid.z]
    intro i j r i' r' j' he p hp q hq hz hs
    have dx := (gd _).x_dom hp
    have dy := (gd _).y_dom hq
    have dz := (gd _).z_dom hz
    obtain ⟨wk,wl,ei,er,ej⟩ := g.select k l m _ _ _ _ _ _ he p dx q dy dz hs
    subst k
    subst l
    have wj := (L m).lane.injective (eq_of_heq ej)
    subst j'
    constructor
    · rw [eq_of_heq ei,eq_of_heq er]
      exact (g.block m).score_eq _ _ _ _ dx _ dy dz
    · intro ht
      obtain ⟨wa,wb,wi,wr⟩ := (gd _).select (eq_of_heq ei) (eq_of_heq er) hp hq hz ht
      subst a
      subst b
      exact ⟨rfl,rfl,heq_of_eq wi,heq_of_eq wr,HEq.rfl⟩
  · dsimp [P,Spec.tint]
    let := Fintype.ofFinite C.Key
    refine (mul_le_mul_of_nonneg_right h g.spec.h_pos.le).trans ?_
    rw [Cert.claim,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Fintype.sum_sigma,
      Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have w := (gd k).flood
    rw [finsum_eq_sum_of_fintype] at w
    rw [mul_comm _ (Real.log 2),mul_comm (1-1000*C.s.q) (Real.log 2),
      mul_assoc (Real.log 2),mul_assoc (Real.log 2),mul_assoc (Real.log 2)]
    exact mul_le_mul_of_nonneg_left w (by positivity)

end ACT
end OAI.NumberTheory.EllipticRank.Apex
