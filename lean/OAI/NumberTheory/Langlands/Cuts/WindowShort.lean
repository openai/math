module

public import OAI.NumberTheory.Langlands.Cuts.PanelProbe
public import OAI.NumberTheory.Langlands.Wires.Window
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.AFExact

/-!
# Lifting short windows to a complex

Suppose a realization links two hearts fully faithfully (e.g.,
widening), and a pane in the target comes from a projective detector.
Then maps to a realized cohomology object from a sufficiently
short pane, or even any quotient of it in the window category,
lift to actual maps to the realized complex.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open _root_.CategoryTheory Limits Mor Wires Depths
open scoped Ac

variable {C D : TriCat.{0}} {P : Cuts C} {Q : Cuts D} {p q : ℝ} {G : C ⥤ D}

variable {A B : Q.heart q} {Z : D}

private def seen (f : A.1 ⟶ Z) : Mor A (Q.H q Z) :=
  (Q.Hiso q A).hom ≫ₐ Q.Hmap q f

private lemma seen_comp (a : Mor A B) (f : B.1 ⟶ Z) :
    seen (A := A) (a.unheart ≫ f) = a ≫ₐ seen f := by
  rw [seen, seen, Hmap_comp, ← seq_assoc, ← Hiso_nat, seq_assoc]

variable [G.Additive]

private lemma PortLink.strict_lift (h : PortLink P p Q q G) (X : P.heart p)
    (hx : ProjectiveDetector P p X) (i : G.obj X.1 ≅ A.1) (Y : C)
    (a : Mor A (Q.H q (G.obj Y))) :
    ∃ f : A.1 ⟶ G.obj Y, seen f = a ∧
      ∀ b : Mor A A, b ≫ₐ a = 0 → b.unheart ≫ f = 0 := by
  obtain ⟨g, hg⟩ := (h.probe X hx Y).2
    (Q.Hmap q i.hom ≫ₐ (Q.Hiso q A).inv ≫ₐ a)
  dsimp only at hg
  have e : seen (A := A) (i.inv ≫ G.map g) = a := by
    rw [seen, Hmap_comp, hg, ← seq_assoc (Q.Hmap q i.inv), ← Hmap_comp, i.inv_hom_id,
      Hmap_id, aid_seq, ← seq_assoc, IsoA.hom_inv, aid_seq]
  refine ⟨_, e, fun b z => ?_⟩
  have l : Q.Hmap q (b.unheart ≫ i.inv ≫ G.map g) = 0 := by
    apply (Q.Hiso q A).hom_epic.cancel.mp
    rw [seq_zero]
    change seen (A := A) _ = _
    rw [seen_comp, e, z]
  obtain ⟨d, hd⟩ := (h.ff X.2 X.2).2 (i.hom ≫ b.unheart ≫ i.inv)
  have kg : d ≫ g = 0 := by
    apply (h.probe X hx Y).1
    dsimp only
    rw [G.map_comp, hd, Category.assoc, Category.assoc, Hmap_comp, l, seq_zero, G.map_zero, Hmap_zero]
  rw [← Category.assoc]
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, ← hd, ← G.map_comp, kg, G.map_zero, comp_zero]

-- Splitting for resolution in the vertical descent (P5 after vert:rules).
-- For a short quotient M of a pane, make a presentation at greater
-- width. Crucially, after going down to d ≥ s, the kernel map actually
-- factors through the lattice column there.
private lemma presentation
    {N E : Ac.{0}} [Abel E] [Depths E] [Measured E]
    (W : Wires N E) [W.Rich] {s d w : ℝ}
    (hs : 0 ≤ s) (hsd : s ≤ d) (hw : d + s ≤ w) (hdw : d ≤ w)
    (R : N) (M : Win E w)
    {p : Mor (W.pane (hsd.trans hdw) R) M} (hp : p.Epic) :
    ∃ (S T : Win E w) (v : Mor (W.pane hdw R) M) (j : Mor S T)
        (r : Mor T (W.pane hdw R)),
      ShortExactA j (r ≫ₐ v) ∧ ∃ (c : Mor S (W.pane hdw R)), ∃ b,
        j ≫ₐ r = c ≫ₐ b ∧ b ≫ₐ v = 0 := by
  let g : Mor (W.eval s R) (Win.incl M) := Win.incl.map p
  obtain ⟨l, hl, e⟩ := W.lattice_column g.ker
  have ex {t} (h : s ≤ t) (hw : t ≤ w) :
      ExactA (W.paneCoeff hw l) (W.paneDown hw h R ≫ₐ p) := by
    change ExactA (W.coeff l t) (W.down h R ≫ₐ g)
    rw [ExactA.iff_range, ker_seq, ← e, hl.saturated le_rfl]
  have i : d ≤ d + s := by linarith
  let a := W.paneCoeff hw l
  refine ⟨_, _, W.paneDown hdw hsd R ≫ₐ p, a.range.incl,
    W.paneDown hw i R, ?_, ?_⟩
  · rw [← seq_assoc, paneDown_seq]
    exact ⟨a.range.incl_monic, ExactA.iff_range.mpr
      (a.range.range_incl.trans (ExactA.iff_range.mp (ex _ hw))),
      (W.paneDown_epic _ _ _).seq hp⟩
  · have k : a.factor.ker ≤ (W.paneDown hw i R).ker := by
      rw [ker_factor]
      change (W.coeff l (d + s)).ker ≤ (W.down i R).ker
      refine (hl.ker_le rfl _).trans ?_
      rw [K_eval, down_ker, add_sub_cancel_right]
    obtain ⟨c, hc⟩ := a.factor_epic.exists_desc _ k
    refine ⟨c, _, a.factor_epic.cancel.mp ?_, (ex hsd hdw).seq_eq_zero⟩
    rw [← Mor.seq_assoc, factor_incl, ← Mor.seq_assoc a.factor, hc]
    exact W.paneCoeff_down hw i l

/-- Lift from a short quotient. `P → Q` is a widening/link. `F` realizes panes
in the target, at a fixed maximum width `w`.
A pane at width `d` is assumed to come from a projective detector in
the source. Thus for smaller widths `s` with `d + s ≤ w`, maps from any
quotient of the pane at `s` to a cohomology in the image lift to maps to the whole complex. -/
public theorem PortLink.short_lift (h : PortLink P p Q q G)
    {N E : Ac.{0}} [Abel E] [Depths E] [Measured E]
    (W : Wires N E) [W.Rich] {w : ℝ}
    {F : AF (Win E w) (Q.heart q)} (hF : F.Exact)
    (R : N) {s d : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    (hw : d + s ≤ w) (hdw : d ≤ w)
    (X : P.heart p) (hx : ProjectiveDetector P p X)
    (i : G.obj X.1 ≅ (F (W.pane hdw R)).1)
    (M : Win E w) (hM : ∃ p : Mor (W.pane (hsd.trans hdw) R) M, p.Epic)
    (Y : C) (a : Mor (F M) (Q.H q (G.obj Y))) :
    ∃ f : (F M).1 ⟶ G.obj Y, (Q.Hiso q _).hom ≫ₐ Q.Hmap q f = a := by
  obtain ⟨_, hp⟩ := hM
  obtain ⟨S, T, v, j, r, t, c, b, hc, hb⟩ := presentation W hs hsd hw hdw R M hp
  obtain ⟨f, e, k⟩ := h.strict_lift X hx i Y (F.map v ≫ₐ a)
  have z := k (F.map b) (by rw [← seq_assoc, ← AF.map_seq, hb, AF.map_zero, zero_seq])
  have tr := hF t
  rw [AF.map_seq] at tr
  obtain ⟨g, hg⟩ := (shortExact_iff.mp tr).desc (k := (F.map r).unheart ≫ f) (by
    rw [← Category.assoc, ← unheart_seq, ← AF.map_seq, hc, AF.map_seq, unheart_seq,
      Category.assoc, z, comp_zero])
  refine ⟨g, tr.epic.cancel.mp ?_⟩
  change _ ≫ₐ seen g = _
  rw [← seen_comp, hg, seen_comp, e, seq_assoc]

end OAI.NumberTheory.Langlands.Cuts
