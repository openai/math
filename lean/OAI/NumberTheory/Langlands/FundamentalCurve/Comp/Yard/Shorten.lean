module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SpanSlice

/-! Exact vertical shortening -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type} [Fintype ι]
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac
variable {L : ℝ} (Y : Yard B L) (e : ι ↪ ℕ)

namespace Yard
variable {a b : Shape} (f : Slice a b) {I : Box L} (w : ℝ)

omit [Coherent B.R] in
lemma proj_res {K : Box L} (k : K ≤ I) :
    (Y.tape a).resG I K w ≫ₐ Y.jet.projSG f I w =
      Y.jet.projSG f K w ≫ₐ (Y.tape b).resG I K w := by
  unfold ETape.resG tape Jets.projSG
  rw [← Arith.Bundle.map_seq,← Arith.Bundle.map_seq,(Y.laws.valid f).res w k]

variable [ETape.StructureAPI] (r : Tax I)

omit [Coherent B.R] in
lemma proj_age (u) : (Y.jet.projSG f I w).push ((Y.base a w r).age u) ≤
    (Y.base b w r).age u := by
  change Mor.push _ ((SlotBand.panel ..).tile ..) ≤ (SlotBand.panel ..).tile ..
  unfold Fresco.tile
  split
  next p =>
    change Mor.push _ (Mor.range _) ≤ Mor.range _
    rw [← Mor.range_seq,Y.proj_res f w (Fresco.index_le p.1 p.2 (r.le _))]
    exact Mor.range_seq_le ..
  rw [Mor.push_bot]

omit [Coherent B.R] in
lemma age_rank (a) (u) :
    rk ((Y.base a w r).age u) = a.mult * (r.clock u * I.band.len) := by
  change rk ((SlotBand.panel ..).tile ..) = _
  rw [Fresco.tile_rank _ (by rw [coord_left le_rfl,coord_right le_rfl]; exact I.band.lt.le)
    (r.nn _) (r.le _), coord_left le_rfl,coord_right le_rfl, mul_assoc]
  change (Y.jet.tape a).mult * _ = _
  rw [Y.laws.mult]
  rfl

variable (P : ι → DyadRoot)

omit [Fintype ι] in
lemma proj_le (u y) : (Y.jet.projSG f I w).push ((Y.loom e a w r).foot u (Site.ofDyad ∘ P) y) ≤
    (Y.loom e b w r).foot u (Site.ofDyad ∘ P) y := by
  let s := Y.jet.projSG f I w
  refine le_inf (le_iInf fun i => ?_) ((s.push_mono inf_le_right).trans (Y.proj_age ..))
  refine (s.push_mono (inf_le_left.trans (iInf_le _ i))).trans ?_
  change (Y.jet.projSG ..).push (Y.jet.pkt ..) ≤ Y.jet.pkt ..
  rw [Y.laws.proj,show f.dropAt (e i) ((Site.ofDyad ∘ P) i) = 0 from rfl,sub_zero]

variable {e}

lemma foot_size (ha : Short e a) (P u) {y} (k : ∀ i, y i ∈ Set.Icc 0 (a (e i) : ℝ)) :
    rk ((Y.loom e a w r).foot u P y) = (∏ i, y i) * (r.clock u * I.band.len) :=
  Y.piece_rank _ _ ha _ k ((Y.loom ..).holds_age _) (Y.age_rank ..)

lemma proj_exact (ha : Short e a) (hb : Short e b) (u) {y}
    (k : ∀ i, y i ∈ Set.Icc 0 (b (e i) : ℝ)) :
    (Y.jet.projSG f I w).push ((Y.loom e a w r).foot u (Site.ofDyad ∘ P) y) =
      (Y.loom e b w r).foot u (Site.ofDyad ∘ P) y := by
  refine eq_of_le_of_rk_ge (Y.proj_le ..) ?_
  let x := (Y.loom e a w r).foot u (Site.ofDyad ∘ P) y
  let g := Y.jet.projSG f I w
  have d : rk (g.push x) + rk (x ⊓ g.ker) = rk x := (len _).sb_push_add _ _
  have l : x ≤ Y.pad e a b I w P :=
    inf_le_left.trans ((Y.rack ..).mono _ (fun i => (k i).2))
  rw [((Y.pad_disjoint f I w P ha hb).mono_left l).eq_bot,Sb.rk_bot,add_zero] at d
  rw [d,Y.foot_size _ _ hb _ _ k,Y.foot_size _ _ ha _ _ (fun i =>
    ⟨(k i).1,(k i).2.trans (Rat.cast_le.mpr (f.len_le _))⟩)]

lemma proj_foot (ha : Short e a) (hb : Short e b) (u y) :
    (Y.jet.projSG f I w).push ((Y.loom e a w r).foot u (Site.ofDyad ∘ P) y) =
      (Y.loom e b w r).foot u (Site.ofDyad ∘ P) y := by
  refine le_antisymm (Y.proj_le ..) ?_
  let v := Y.loom e b w r
  by_cases h : ∀ i, 0 ≤ y i
  swap
  · push Not at h
    obtain ⟨i,h⟩ := h
    exact (inf_le_left.trans (iInf_le _ i)).trans (((v.ax i).bot _ h.le).le.trans bot_le)
  let z i := (v.ax i).clip (y i)
  have k i : z i ∈ Set.Icc 0 (b (e i) : ℝ) := ⟨clip_nn ..,clip_le ..⟩
  refine le_trans ?_ ((Y.proj_exact f w r P ha hb u k).ge.trans (Mor.push_mono _
    (Loom.foot_mono _ le_rfl (fun i => max_le (h i) (min_le_right ..)))))
  exact inf_le_inf (iInf_mono fun i => (pkt_clip ..).ge) le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
