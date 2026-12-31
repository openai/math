module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.SbFactor

/-! # Epicity descent along sharp arrows -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y Z W : R.C} {v w : R.Place}

private lemma kerDeg_bip (f : Mor X Y) (g : Mor Z W) (a b : ℝ) :
    v.kerDeg a b (bip.map f g) = v.kerDeg a b f + v.kerDeg a b g := by
  let F := v.reduce a b
  let p := F.map (bip.map f g)
  have m := bip.monic_map (F.map f).ker.incl_monic (F.map g).ker.incl_monic
  unfold kerDeg
  rw [← R.deg_bip]
  apply R.deg_iso
  refine (p.ker.incl_monic.seq (F.bipIso ..).hom_monic).iso m ?_
  have e : p.ker = (F.bipIso X Z).hom.pull (bip.map (F.map f) (F.map g)).ker := by
    rw [← Mor.ker_seq, ← F.bipIso_natural, (F.bipIso ..).hom_monic.ker_seq]
  rw [Mor.range_seq, Sb.range_incl, e, (F.bipIso ..).hom_epic.push_pull]
  simp only [bip.range_map, Sb.range_incl, bip.ker_map]

lemma Sharp.double {f : Mor X Y} (h : v.Sharp f) : v.Sharp (bip.map f f) where
  generic := by
    apply Mor.IsIso.of_seq_left _ (R.η.bipIso Y Y).hom_isIso
    rw [AF.bipIso_natural]
    exact (R.η.bipIso ..).hom_isIso.seq
      ((bip.monic_map h.generic.monic h.generic.monic).isIso
        (bip.epic_map h.generic.epic h.generic.epic))
  approx ε he := by
    obtain ⟨a,b,le,d⟩ := h.approx (ε/2) (by positivity)
    refine ⟨a,b,le,?_⟩
    rw [R.deg_bip,R.deg_bip,kerDeg_bip]
    linarith

/-- In a map of sharp arrows with epic upper component, the range inclusion
of the lower component is sharp. Thus two such squares at coprime places force
epicity below as well. -/
lemma lower_sharp [IsBundle X] [IsBundle Y] [IsBundle Z] [IsBundle W]
    {f : Mor X Y} {g : Mor Z W} {r : Mor X Z} {s : Mor Y W}
    (hf : v.Sharp f) (hg : v.Sharp g) (hs : s.Epic) (sq : f ≫ₐ s = r ≫ₐ g) :
    v.Sharp r.range.incl := by
  have e : f ≫ₐ s = r.factor ≫ₐ r.range.incl ≫ₐ g := by
    rw [← Mor.seq_assoc,r.factor_incl,sq]
  have both : (R.η.map (r.range.incl ≫ₐ g)).IsIso := by
    apply Mor.Monic.isIso
    · rw [AF.map_seq]
      exact (R.exact.map_monic r.range.incl_monic).seq hg.generic.monic
    · apply Mor.Epic.of_seq (f := R.η.map r.factor)
      rw [← AF.map_seq, ← e, AF.map_seq]
      exact hf.generic.epic.seq (R.exact.map_epic hs)
  have all := (v.tailLE_epi hf.generic both hs e).sharp hf
  rw [AF.map_seq] at both
  exact (all.factors (both.of_seq_left hg.generic) hg.generic).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
