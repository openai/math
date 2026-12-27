module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DenseSums
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geometry

/-!
# Dimension drop for cuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter



namespace Seed

open LineBundle

private lemma polynomial_open {ι : Type} {d} (P : Poly ι) (h : P.IsHomogeneous d) :
    ∃ U : (PS Qbar ι).OpenSub, ∀ (x : (PS Qbar ι).pts Qbar) z, PS.Point.Coords x z →
      (U.contains x ↔ P.eval z ≠ 0) := by
  obtain ⟨s,hs⟩ := realizes (PS.coord Qbar (ι:=ι)) P h
  refine ⟨s.basicOpen, fun x z hz => ?_⟩
  rw [s.mem_basicOpen_field]
  let u : (PS.hyperplane Qbar ι).Total (algebraMap Qbar Qbar) := ⟨x,hz.frame⟩
  have a : (fun i => u.coord (PS.coord Qbar i)) = z := funext hz.frame_coord
  specialize hs u
  rw [a] at hs
  change (u.frame.pow d).coord (s.app x) = P.eval z at hs
  rw [← hs,map_ne_zero_iff _ (u.frame.pow d).coord.injective]


private abbrev geom (X : Surface) := X.A.toGS.bc (algebraMap X.K Qbar)

private lemma cut_dense {X : Surface} {d} {Z : Set X.Pt}
    (h : Cut X d Z) (hd : (geom X).zariski Z = Set.univ) : Z = Set.univ := by
  obtain ⟨S,hom,h⟩ := h
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z,hz⟩ := X.exists_coords x
  apply (h hz).mpr
  intro P hP
  obtain ⟨U,hU⟩ := polynomial_open P (hom P hP)
  let V : (geom X).space.OpenSub := U.pull (X.emb.bc _)
  have hh (x : (geom X).space.pts Qbar) (z) (hz : X.Coords x z) :
      (geom X).space.support x ∈ V.opens ↔ P.eval z ≠ 0 :=
    (V.contains_local x).symm.trans (hU _ _ hz)
  have hc : (geom X).zariski Z ⊆ (V.opens : Set _)ᶜ := by
    refine closure_minimal ?_ V.opens.isOpen.isClosed_compl
    rintro _ ⟨y,hy,rfl⟩ hv
    obtain ⟨z,c⟩ := X.exists_coords y
    exact (hh y z c).mp hv ((h c).mp hy P hP)
  rw [hd] at hc
  by_contra ne
  exact hc (Set.mem_univ _) ((hh x z hz).mpr ne)


private lemma infinite_torsion (X : Surface) :
    Infinite (AddCommGroup.torsion X.Pt) := by
  let H := AddCommGroup.torsion X.Pt
  change Infinite H
  by_contra! h
  let n := Nat.card H + 1
  have le : ntors X.Pt n ≤ H := fun _ hx =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,Nat.succ_pos _,hx⟩
  have e := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective le)
  have c : Nat.card (ntors X.Pt n) = n ^ (2 * X.g) :=
    X.A.toGS.card_ntors (algebraMap X.K Qbar) n
  exact (Nat.not_succ_le_self _) ((Nat.le_self_pow (mul_pos (by decide) X.pos).ne' n).trans (c ▸ e))

lemma cutFacts_impl (X : Surface) : Nonempty (CutFacts X) := by
  have h : (geom X).Thin := X.simple
  refine ⟨⟨(geom X).degreeOfSet, ⟨_,(geom X).degreeOfSet_le⟩, ?_,?_⟩⟩
  · intro _ Z hc ne hi
    exact (geom X).finite_shifts h hi.nonempty (mt (cut_dense hc) ne) le_rfl
  · intro _ Z hc ht
    apply cut_dense hc
    refine dense_iff_closure_eq.mp ((h _ (infinite_torsion X)).mono (Set.image_mono ?_))
    intro x hx
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact ht x ⟨n,hn.ne',he⟩

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
