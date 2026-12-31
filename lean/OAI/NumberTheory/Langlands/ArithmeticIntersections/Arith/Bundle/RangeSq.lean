module

public import OAI.NumberTheory.Langlands.SatArrow

/-! Detecting a range inside its saturation -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

private theorem integral_lift (A B C : R.Bundle)
    (i : Mor A.obj B.obj) (hi : i.SatMono)
    (a : Mor C.gen A.gen) (g : Mor C.obj B.obj)
    (he : a ≫ₐ A.map B i = C.map B g) :
    ∃ b, C.map A b = a := by
  have h : B.IsSat (A.map B i).range i.range := ⟨fiber_range .., hi.2⟩
  obtain ⟨b,rfl⟩ := hi.1.exists_lift g (by
    rw [h.le_iff, fiber_range C, ← he]
    exact Mor.range_seq_le ..)
  exact ⟨b, ((A.monic_map_iff ..).mpr hi.1).cancel.mp
    ((map_seq ..).symm.trans he.symm)⟩

public theorem range_sq (A B C D : R.Bundle)
    (f : Mor A.obj B.obj) (p : Mor B.obj C.obj)
    (i : Mor A.obj D.obj) (j : Mor D.obj C.obj)
    (he : f ≫ₐ p = i ≫ₐ j) (hi : i.SatMono) (hj : j.Monic) :
    f.range = B.sat (A.map B f).range ⊓ p.pull j.range := by
  have hs := A.rational_range B f
  refine le_antisymm (le_inf (hs.le_sat_iff.mpr (fiber_range ..).le) ?_) ?_
  · rw [← Mor.push_le_iff, ← Mor.range_seq, he]
    exact Mor.range_seq_le ..
  · suffices ∀ (U : Sb B.obj), U ≤ B.sat (A.map B f).range → U ≤ p.pull j.range →
        U ≤ f.range from this _ inf_le_left inf_le_right
    intro U hs' ht
    have hf : (A.map B f).Monic := (A.monic_map_iff ..).mpr
      (Mor.Monic.of_seq (g := p) (by rw [he]; exact hi.1.seq hj))
    let X : R.Bundle := .of U.obj
    obtain ⟨a,ha⟩ := hf.exists_lift (X.map B U.incl) (by
      rw [← fiber_range, U.range_incl]
      exact hs.le_sat_iff.mp hs')
    obtain ⟨g,hg⟩ := hj.exists_lift (U.incl ≫ₐ p) (by
      rw [Mor.range_seq, U.range_incl, Mor.push_le_iff]
      exact ht)
    obtain ⟨b,rfl⟩ := integral_lift A D X i hi a g (by
      apply ((D.monic_map_iff ..).mpr hj).cancel.mp
      rw [Mor.seq_assoc, ← map_seq, ← map_seq, ← he, hg, map_seq A B,
        map_seq X B, ← Mor.seq_assoc, ha])
    have : b ≫ₐ f = U.incl := (X.map_injective B) (by rwa [map_seq X A])
    rw [← U.range_incl, ← this]
    exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
