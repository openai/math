module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Desk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.DeskBasic
import OAI.NumberTheory.Langlands.ObsChart
import OAI.NumberTheory.Langlands.SplitExact

/-!
# Lifting charts from residue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Desk

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}

private theorem horizontal (P : Desk t) (f : H.arr X Y) :
    t.res.watch.Rel (P.ink.map (P.ho.map f)) f := by
  rw [P.horiz]
  change t.res.sb (G.F.graphSb _) = _
  rw [← t.inc.graph, P.laws.res_inc]

variable [H.Sound]

private theorem hasChart (p : Sb (H.F X)) :
    ∃ (Y : K) (f : H.arr X Y), p.Chart f := by
  obtain ⟨s,hs⟩ := Stock.Sound.split _ p.short.epic
  obtain ⟨r,hr,-⟩ := p.short.left_of_right_split s hs
  obtain ⟨Y,⟨e⟩⟩ := H.essSurj p.obj
  refine ⟨Y,r ≫ₐ e.inv,?_⟩
  rw [Sb.Chart, ← Mor.seq_assoc, hr, Mor.aid_seq]
  exact e.inv_isIso

private theorem hasCochart (p : Sb (H.F X)) :
    ∃ (Y : K) (f : H.arr Y X), p.Cochart f := by
  obtain ⟨s,hs⟩ := Stock.Sound.split _ p.short.epic
  obtain ⟨Y,⟨e⟩⟩ := H.essSurj p.quot
  refine ⟨Y,e.hom ≫ₐ s,?_⟩
  rw [Sb.Cochart, Mor.seq_assoc, hs, Mor.seq_aid]
  exact e.hom_isIso

variable [G.Sound]

private theorem size (t : Tie G H) (p : Sb (G.F X)) :
    (len H.C).sb (t.res.watch.sb p) = (len G.C).sb p := by
  have h := t.res.size p
  rw [Stock.Sound.unit, Stock.Sound.unit, div_one, div_one] at h
  exact h

private theorem wire (t : Tie G H) (X : K) : len H.C (H.F X) = len G.C (G.F X) := by
  rw [H.len_eq, G.len_eq, rank_eq t]

private theorem chart {p : Sb (G.F X)} {a : G.arr X Y} {b : H.arr X Y}
    (h : t.res.watch.Rel a b) (h' : (t.res.watch.sb p).Chart b) : p.Chart a := by
  rw [Sb.chart_iff, size, wire t] at h'
  refine Sb.chart_iff.mpr ⟨h'.1, le_antisymm ((len _).sb_le _) ?_⟩
  rw [← h'.2, ← size t]
  exact (len _).sb_mono (h.push_le p)

private theorem cochart {p : Sb (G.F X)} {a : G.arr Y X} {b : H.arr Y X}
    (h : t.res.watch.Rel a b) (h' : (t.res.watch.sb p).Cochart b) : p.Cochart a := by
  rw [Sb.cochart_iff, size, wire t, wire t] at h'
  refine Sb.cochart_iff.mpr ⟨h'.1, le_antisymm ?_ ((len _).sb_nonneg _)⟩
  rw [← h'.2, ← size t]
  exact (len _).sb_mono (h.le_pull p)

theorem charted (P : Desk t) : P.Charted where
  column {X} p := by
    obtain ⟨Y,b,h'⟩ := hasChart (t.res.watch.sb p)
    have h := P.horizontal b
    have e := chart h h'
    obtain ⟨f,hf⟩ := P.fill _ ⟨_, h.slice e h'⟩
    refine ⟨⟨Y,f,P.ho.map b, P.inj ?_, ?_⟩⟩
    · rw [P.ink.map_seq, P.ink.map_aid, hf, e.section_seq]
    · rw [hf, e.range]
  row {X} p := by
    obtain ⟨Y,b,h'⟩ := hasCochart (t.res.watch.sb p)
    have h := P.horizontal b
    have e := cochart h h'
    obtain ⟨f,hf⟩ := P.fill _ ⟨_, h.coslice e h'⟩
    refine ⟨⟨Y,f,P.ho.map b, P.inj ?_, ?_⟩⟩
    · rw [P.ink.map_seq, P.ink.map_aid, hf, e.seq_projection]
    · rw [hf, e.ker]

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
