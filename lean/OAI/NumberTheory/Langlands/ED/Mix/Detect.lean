module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.AbelBipro

/-! # Saturation by detecting each projection -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith Mor
open scoped Ac

variable {R : Arith} {X Y Z : R.C}

theorem descend {f : Mor X Y} (hf : f.SatMono)
    (m : Mor (R.η Z) (R.η X)) (v : Mor Z Y)
    (h : R.η.map v = m ≫ₐ R.η.map f) :
    ∃ w, R.η.map w = m := by
  have le : v.range ≤ f.range := by
    apply (isBundle_quot_iff _).mp hf.bundle
    rw [R.exact.sub_range, R.exact.sub_range, h, range_seq]
    exact push_le_range ..
  obtain ⟨w,rfl⟩ := hf.monic.exists_lift v le
  rw [AF.map_seq] at h
  exact ⟨w, (R.exact.map_monic hf.monic).cancel.mp h⟩

theorem detect {I : Type} [Fintype I] {A : I → R.C} (p : BiproData A)
    [IsBundle Y] {f : Mor p.obj Y}
    (h : ∀ i, ∃ (Z : R.C) (g : Mor (A i) Z) (k : Mor Y Z),
      g.SatMono ∧ f ≫ₐ k = p.proj i ≫ₐ g) :
    f.SatMono := by
  have mon : f.Monic := monic_of_cancel fun a b e =>
    p.ext_in fun i => by
      obtain ⟨_,_,_,hg,r⟩ := h i
      apply hg.monic.cancel.mp
      rw [seq_assoc, seq_assoc, ← r, ← seq_assoc, e, seq_assoc]
  refine ⟨mon, (isBundle_quot_iff _).mpr ?_⟩
  intro V hv
  rw [← Sb.range_incl V, R.exact.sub_range, R.exact.sub_range] at hv
  obtain ⟨m,e⟩ := (R.exact.map_monic mon).exists_lift _ hv
  have lift (i) : ∃ w, R.η.map w = m ≫ₐ R.η.map (p.proj i) := by
    obtain ⟨_,_,k,hg,r⟩ := h i
    apply descend hg _ (V.incl ≫ₐ k)
    rw [AF.map_seq, ← e, seq_assoc, seq_assoc, ← AF.map_seq, r, AF.map_seq]
  choose w hw using lift
  let v := ∑ i, w i ≫ₐ p.incl i
  have eq : v ≫ₐ f = V.incl := by
    apply sub_eq_zero.mp
    apply IsBundle.detect
    rw [AF.map_sub, sub_eq_zero]
    rw [AF.map_seq, ← e]
    suffices R.η.map v = m by rw [this]
    unfold v
    simp only [AF.map_sum, AF.map_seq, hw, seq_assoc]
    simp only [← seq_sum, ← AF.map_seq, ← AF.map_sum, p.total, AF.map_aid, seq_aid]
  rw [← Sb.range_incl V, ← eq, range_seq]
  exact push_le_range ..

end OAI.NumberTheory.Langlands.ED.Mix
