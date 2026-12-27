module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph.GraphCover.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet

/-!
# Bouquet property of affine curves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open Common CommonGraph GraphCover Set
open scoped Common.Analytic unitInterval

variable {X : Type} [TopologicalSpace X] [T2Space X]

lemma bead {U : Set X} (d : Deforms U) (o : IsOpen U) : IsBeaded U := by
  obtain ⟨g,H,fin,m⟩ := d
  let G : U → range g := fun x => ⟨g x, x, rfl⟩
  have cg : Continuous G := g.continuous.subtype_mk _
  have : Finite (range g) := fin
  let S (z : range g) := Subtype.val '' (G ⁻¹' {z})
  refine ⟨range g, inferInstance, S, ?_, ?_, ?_⟩
  · intro z
    refine ⟨o.isOpenEmbedding_subtypeVal.isOpenMap _ ((isOpen_discrete _).preimage cg), ?_⟩
    have keep (x : U) (hx : G x = z) (t : I) : H (t,x) ∈ S z := by
      let p (s : I) : U := ⟨H (s,x), m _⟩
      have cp : Continuous p := by unfold p; fun_prop
      have p0 : p 0 = x := Subtype.ext (H.map_zero_left _)
      refine ⟨p t, show G (p t) = z from ?_, rfl⟩
      rw [← hx, ← show G (p 0) = G x by rw [p0]]
      exact (isPreconnected_range (cg.comp cp)).subsingleton ⟨t,rfl⟩ ⟨0,rfl⟩
    have hz : z.1 ∈ S z := by
      obtain ⟨x,hx⟩ := z.2
      simpa [hx] using keep x (Subtype.ext hx) 1
    let r (x : S z) : U := ⟨x, by rcases x with ⟨_,x,_,rfl⟩; exact x.2⟩
    have cr : Continuous r := continuous_subtype_val.subtype_mk _
    have gr (x : S z) : G (r x) = z := by rcases x with ⟨_,x,hx,rfl⟩; exact hx
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨⟨z,hz⟩, ⟨⟨⟨fun p => ⟨H (p.1, r p.2), keep _ (gr _) _⟩, by fun_prop⟩,
      fun _ => Subtype.ext (H.map_zero_left _), fun x => Subtype.ext ?_⟩⟩⟩
    exact (H.map_one_left _).trans (congrArg Subtype.val (gr x))
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, (hx : G _ = _), rfl⟩ ⟨y, (hy : G _ = _), e⟩
    obtain rfl : y = x := Subtype.ext e
    exact ne (hx.symm.trans hy)
  · ext x
    rw [mem_iUnion]
    exact ⟨by rintro ⟨_,_,_,rfl⟩; exact Subtype.property _, fun hx => ⟨_,⟨x,hx⟩,rfl,rfl⟩⟩

lemma bouquet (h : HasStrips X) : IsBouquet X := by
  obtain ⟨D, _, _, U, col, o, c, dj, d⟩ := h
  let Idx (b : Bool) := {i // col i = b}
  let V (b : Bool) := ⋃ i : Idx b, U i.1
  have uniq {b} {i j : Idx b} {x} (hi : x ∈ U i.1) (hj : x ∈ U j.1) : i = j :=
    Subtype.ext (dj hi hj (i.2.trans j.2.symm))
  have v (b) : IsBeaded (V b) :=
    .iUnion (fun i => bead (by simpa using d i.1 i.1) (o i.1))
      (fun _ _ n => disjoint_left.mpr (fun _ hi hj => n (uniq hi hj)))
  refine ⟨_,_,v false,v true,?_,?_⟩
  · have hv : V false ∩ V true = ⋃ ij : Idx false × Idx true, (U ij.1.1 ∩ U ij.2.1) := by
      ext
      simp [V]
    rw [hv]
    exact .iUnion (fun _ => bead (d ..) ((o _).inter (o _)))
      (fun _ _ n => disjoint_left.mpr
        (fun _ hi hj => n (Prod.ext (uniq hi.1 hj.1) (uniq hi.2 hj.2))))
  · refine eq_univ_of_forall (fun x => ?_)
    obtain ⟨i,hi⟩ := c x
    have hx : x ∈ V (col i) := mem_iUnion.mpr ⟨⟨i,rfl⟩, hi⟩
    revert hx
    cases col i
    · exact Or.inl
    · exact Or.inr

theorem curve_isBouquet {k : Type} [Field k] (Y : Sch k) [Y.IsAffineCurve] (e : k →+* ℂ) :
    IsBouquet (Y.pt e) := by
  have := Y.t2Space_pt e
  exact bouquet (curve_strips (Y.bc e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
