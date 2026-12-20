module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set OAI.NumberTheory.RankCircuits.Spectrum

variable {ι : Type} [Fintype ι] {S U V : Set (Mom ι)}

def Cell (U : Set (Mom ι)) := IsCell (mom ι ⁻¹' U)

lemma Cell.univ : Cell (ι := ι) univ := IsCell.univ

lemma Cell.cut (h : Cell S) (f : Face ι) (a : ℝ) (ha : 0 ∈ S → a ≠ 0) :
    Cell (S ∩ {p | f p < a}) := by
  unfold Cell
  have : mom ι ⁻¹' {p | f p < a} = half (dual ι f) a := by ext; rw [mem_preimage,mem_ofPred_eq,mem_half,dual_inner]
  rw [preimage_inter,this]
  exact IsCell.inter_half h _ _ (by simpa)

lemma Cell.away {a : ℝ} (ha : 0 < a) : Cell (ι := ι) {p | a < p none} := by
  simpa using Cell.univ.cut (ι := ι) (-coord none) (-a)
    (fun _ => neg_ne_zero.mpr ha.ne')

lemma Cell.iInter (h : Cell S) {J : Type} [Finite J] {W : J → Set (Mom ι)}
    (cut : ∀ j, Cell (S ∩ W j)) :
    Cell (S ∩ ⋂ j, W j) := by
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, Cell (S ∩ ⋂ j ∈ s, W j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert j s _ ih =>
    rw [Finset.set_biInter_insert,inter_inter_distrib_left]
    exact IsCell.inter (cut j) ih

lemma Cell.ribbon (h : Cell S) (f : Face ι) (c r : ℝ) (ha : 0 ∉ S) :
    Cell (S ∩ {p | |f p - c| < r}) := by
  rw [show {p : Mom ι | |f p - c| < r} =
    {p | (-f) p < r-c} ∩ {p | f p < c+r} by
      ext; simp [abs_lt]; constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith]
  rw [← inter_assoc]
  exact (h.cut _ _ (by simp [ha])).cut _ _ (by simp [ha])

lemma Cell.inside (h : Cell S) (K : Sector ι) (v : Mom ι)
    (ha : 0 ∈ S → -v ∈ interior K.cone) :
    Cell (S ∩ {p | p-v ∈ interior K.cone}) := by
  rw [show {p | p-v ∈ interior K.cone} =
    ⋂ f : K.faces, {p | f.val p < f.val v} by
      ext; simp [Sector.interior_cone_faces]]
  refine h.iInter fun f => h.cut _ _ fun h0 => ?_
  have := Sector.interior_cone_faces.mp (ha h0) f.1 f.2
  rw [map_neg,neg_lt_zero] at this
  exact this.ne'

end OAI.NumberTheory.EllipticRank.Apex
