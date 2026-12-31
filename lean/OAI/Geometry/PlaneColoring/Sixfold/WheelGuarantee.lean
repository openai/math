module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelCompleteness
import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Assembly
import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Binary
import OAI.Geometry.PlaneColoring.Sixfold.World.WheelPolar
import OAI.Geometry.PlaneColoring.Sixfold.Wheel.TangentSeparation
import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Rim
import OAI.Geometry.PlaneColoring.Fan.ColorSetSemantics
import OAI.Geometry.PlaneColoring.Cover.BeamIncidence

/-!
# Simultaneous realization of hexagonal readings

For each phase in a prescribed list, the center samples two hexagonal readings, one
from each side, and projects them to minimal blockers. `World.emits` realizes these
readings simultaneously, along with the sets of possible letters at each position.

We choose synchronized readings in the cover that project to the prescribed samples.
Fan completeness and the geometric conditions proved here realize them in a wheel
with the specified residue, eligible sets, and ordinary and regular phases.
-/

open OAI.Tactic

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel.Trial
open FiniteModel Fan Words Fan.Schema

variable {l : Lot} {i : Ix} (T : Trial l i)

private def atoms : Atoms (stage l i) where
  toRim := T.rim
  axis _ d t c := color c ∈ T.atLetter d t ∪ T.atLetter d.opp t
  sep _ a b d := T.Sep (color a) (color b) d
  bin _ a b d := VPair a b ∧ T.BeamPair (color a) (color b) d

private lemma cut {p q r : Palette} {e : Color → Color → Prop}
    (hp : 3 ≤ p.card) (hq : q.card = 2) (hr : r.card = 2)
    (hc : PaletteConnected p e) (sub : p ⊆ q ∪ r) : ∃ a ∈ q, ∃ b ∈ r, e a b := by
  have out : ¬ p ⊆ q := fun h => by have := Finset.card_le_card h; omega
  have out' : ¬ p ⊆ r := fun h => by have := Finset.card_le_card h; omega
  obtain ⟨u,hu,hnu⟩ := Finset.not_subset.mp out'
  obtain ⟨v,hv,hnv⟩ := Finset.not_subset.mp out
  obtain ⟨a,ha,b,hb,he⟩ := hc (p ∩ q) Finset.inter_subset_left
    ⟨u,Finset.mem_inter.mpr ⟨hu,(Finset.mem_union.mp (sub hu)).resolve_right hnu⟩⟩
    ⟨v,by simp [hv,hnv]⟩
  obtain ⟨hb,hnb⟩ := Finset.mem_sdiff.mp hb
  exact ⟨a,(Finset.mem_inter.mp ha).2,b,(Finset.mem_union.mp (sub hb)).resolve_left
    (fun h => hnb (Finset.mem_inter.mpr ⟨hb,h⟩)),he⟩

private lemma band {p q r : Palette} {a b}
    (hp : p.card = 2) (hq : q.card = 2) (hr : r.card = 2)
    (hpq : Disjoint p q) (hpr : Disjoint p r) (hqr : Disjoint q r)
    (e : p = {a,b}) (he : T.H.Edge T.x a b) :
    ∃ u ∈ q, ∃ v ∈ r, ¬ T.H.R T.x u v := by
  obtain ⟨z,ha,hb,hz,hc⟩ := he.band
  refine cut hz hq hr hc ?_
  have eq : p ∪ (q ∪ r) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hpq,hpr⟩),
      Finset.card_union_of_disjoint hqr, hp,hq,hr]
    decide
  intro c h
  have hm : c ∈ p ∪ (q ∪ r) := by rw [eq]; exact Finset.mem_univ _
  refine (Finset.mem_union.mp hm).resolve_left ?_
  simp [e, ne_of_mem_of_not_mem h ha, ne_of_mem_of_not_mem h hb]

private lemma residue_of_axis {p : Palette} (hp : p.card = 2) {d : D} (hd : d.ok l) {t}
    (sub : pᶜ ⊆ T.atLetter d t ∪ T.atLetter d.opp t) : p ∈ T.world.r := by
  let z := T.f.phase d.j
  let w := T.world.project (z.word t T.x)
  let k : Hex := d.k.toNat
  have hw : w ∈ T.world.actual := by
    obtain ⟨θ,h⟩ := (T.H.plot T.x).exists_of_mem_cl (z.word_mem t T.x)
    exact ⟨_,_,h,rfl⟩
  have e : d < 48 → d.opp.j = d.j ∧ (d.opp.k.toNat : Hex) = (d.k.toNat : Hex) + 3 := by
    clear * - d; revert d; decide +kernel
  rw [atLetter, atLetter,T.f.sample_eq_word,T.f.sample_eq_word,
    (e hd.1).1,(e hd.1).2] at sub
  have eq : pᶜ = w k ∪ w (k + 3) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_compl,hp]
    exact T.world.opposite hw k
  exact ⟨w,hw,hp,k,by rw [← eq,compl_compl]⟩

private lemma rules : Wheel.Rules T.atoms where
  prev := T.rim_rules
  band4 p q r hp hq hr hpq hpr hqr _ := by
    rintro ⟨a,b,_,e,he⟩ h
    obtain ⟨u,hu,v,hv,hn⟩ := T.band (palette_two.mpr hp) (palette_two.mpr hq)
      (palette_two.mpr hr) ((Mask.disj_iff ..).mp hpq)
      ((Mask.disj_iff ..).mp hpr) ((Mask.disj_iff ..).mp hqr) e he
    have ne : u ≠ v := by
      rintro rfl
      exact Finset.disjoint_left.mp ((Mask.disj_iff ..).mp hqr) hu hv
    exact hn (PairHas.getR (Bipartite.use h hu hv ne) (palette_mask _))
  band_tame a b c ab ac ne _ he hg h := by
    have edge : T.H.Edge T.x (color a) (color b) := PairHas.getEdge he ab.pair_eq
    have bc : VPair b c := ⟨ab.2.1,ac.2.1,ne⟩
    apply edge.band_tame T.full
    · intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hd
      apply PairHas.getR (h (codeC d)
        ⟨codeC_lt _, codeC_ne hd.1,codeC_ne hd.2.1,codeC_ne hd.2.2⟩)
      rw [palette_pair ac.2.1 (codeC_lt _), color_codeC]
    · rw [← ac.pair_eq]
      exact T.world.blocker hg
  axis_def d t c _ := Finset.mem_union
  axis_res d t p hd hp _ h := by
    apply T.residue_of_axis (palette_two.mpr hp) hd (t := t)
    rw [← palette_not]
    exact Contains.sub h
  res_R p _ hr := by
    change palette p ∈ T.world.r at hr
    have hc : (palette p).card = 2 := by obtain ⟨_,_,h⟩ := hr; exact h.1
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp hc
    exact ⟨a,b,ne,e,World.r_R (W := T.world) (by rwa [← e])⟩
  sep_some a b ab _ hg :=
    T.sep_exists (by rw [← ab.pair_eq]; exact hg)
  sep_a _ _ _ _ := Sep.a_neg
  sep_b _ _ _ _ := Sep.b_pos
  sep_ya _ _ _ _ := Sep.a_any
  sep_yb _ _ _ _ := Sep.b_any
  bin_some a b ab _ hr := by
    obtain ⟨d,hd,h⟩ := beamPair_exists (T := T) (PairHas.getR hr ab.pair_eq)
    exact ⟨d,hd,ab,h⟩
  bin_a _ _ _ _ h := h.2.ya
  bin_b _ _ _ _ h := h.2.yb
  bin_ha _ _ _ _ h := h.2.ha
  bin_hb _ _ _ _ h := h.2.hb
  bin_res a b _ c hc hca hcb _ h hr := by
    refine h.2.res (by rw [← h.1.pair_eq]; exact hr) (color c) ?_
    have ca : VPair c a := ⟨hc,h.1.1,hca⟩
    have cb : VPair c b := ⟨hc,h.1.2.1,hcb⟩
    simp [ca.ne,cb.ne]

end Wheel.Trial

public theorem World.emits (W : World) : W.Emits :=
  Wheel.assemble W (fun _ _ T => ⟨T.atoms,T.rules,rfl⟩)
