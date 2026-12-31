module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormSlice
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Restriction and quotient on bundle maps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B : R.Bundle)

/-- Saturated inclusions are exactly restrictions. -/
@[simp] theorem isSub_map_iff (f : Mor A.obj B.obj) :
    B.form.IsSub (A.map B f) A.form ↔ f.SatMono := by
  constructor
  · intro h
    have k := rational_range A B f
    let U := B.sat (A.map B f).range
    let C := B.sub U (A.map B f) h.monic k.fiber_sat
    have hm : C.map B U.incl = A.map B f := sub_map ..
    have : C.form ≤ A.form := (h.le_iff _).mpr ((integral_form ..).mpr ⟨_, hm⟩)
    obtain ⟨g, hg⟩ := (integral_form C A _).mp ((Form.le_iff ..).mp this)
    have eq : g ≫ₐ f = U.incl := by
      rw [← map_inj C B, map_seq C A B, hg, Mor.aid_seq, hm]
    have e : f.range = U :=
      le_antisymm (k.le_sat_iff.mpr (fiber_range A B f).le) <|
        U.range_incl ▸ (eq ▸ g.range_seq_le f)
    exact ⟨(monic_map_iff ..).mp h.monic, e.symm ▸ k.isSat.2⟩
  · intro h
    have hi := (monic_map_iff A B f).mpr h.monic
    refine ⟨hi, ?_⟩
    intro Y N g
    rw [← N.form_rep, integral_form, integral_form]
    refine ⟨fun k => k.seq ⟨_, rfl⟩, ?_⟩
    rintro ⟨u, hu⟩
    have hle : u.range ≤ f.range := by
      rw [(isSat_range A B h).le_iff, fiber_range N.rep B, hu]
      exact Mor.range_seq_le ..
    obtain ⟨v, rfl⟩ := h.monic.exists_lift u hle
    rw [map_seq N.rep A B] at hu
    exact ⟨v, hi.cancel.mp hu⟩

/-- Bundle epics are exactly quotients. -/
@[simp] theorem isQuot_map_iff (f : Mor A.obj B.obj) :
    A.form.IsQuot (A.map B f) B.form ↔ f.Epic := by
  constructor
  · intro h
    have k := isSat_ker A B f
    let C := A.quotient f.ker k.2 (A.map B f) h.epic k.1
    have hm : A.map C f.ker.proj = A.map B f := quotient_map ..
    have : B.form ≤ C.form := (h.le_iff _).mpr ((integral_form ..).mpr ⟨_, hm⟩)
    obtain ⟨g, hg⟩ := (integral_form B C _).mp ((Form.le_iff ..).mp this)
    have eq : f ≫ₐ g = f.ker.proj := by
      rw [← map_inj A C, map_seq A B C, hg, Mor.seq_aid, hm]
    have hfg : (f ≫ₐ g).Epic := eq.symm ▸ f.ker.proj_epic
    have hg : g.Monic := by
      rw [← monic_map_iff B C, hg]
      exact (IsoA.refl _).hom_monic
    intro y
    obtain ⟨x, hx⟩ := hfg (g.act y)
    exact ⟨x, hg (by simpa using hx)⟩
  · intro h
    refine ⟨epic_map A B h, ?_⟩
    intro Y N g
    rw [← N.form_rep, integral_form, integral_form]
    have k : A.Integral B (A.map B f) := ⟨_, rfl⟩
    exact ⟨fun l => k.seq l, integral_of_epic A B _ _ h _⟩

theorem isSub_form_iff (i : Mor A.gen B.gen) :
    B.form.IsSub i A.form ↔ ∃ f, A.map B f = i ∧ f.SatMono := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (integral_form ..).mp h.integral
    exact ⟨_, rfl, (isSub_map_iff ..).mp h⟩
  · rintro ⟨_, rfl, hf⟩
    exact (isSub_map_iff ..).mpr hf

theorem isQuot_form_iff (p : Mor A.gen B.gen) :
    A.form.IsQuot p B.form ↔ ∃ f, A.map B f = p ∧ f.Epic := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (integral_form ..).mp h.integral
    exact ⟨_, rfl, (isQuot_map_iff ..).mp h⟩
  · rintro ⟨_, rfl, hf⟩
    exact (isQuot_map_iff ..).mpr hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
