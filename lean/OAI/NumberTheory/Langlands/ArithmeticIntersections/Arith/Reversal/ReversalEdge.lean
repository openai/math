module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut

/-!
# Reversal transports edges and window modifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {P : R.G} {X : R.C} [IsTorsion X]

theorem edge {L M : Form P} (t : L.Edge M X) :
    (r.form M).Edge (r.form L) (r.tor X) := by
  obtain ⟨p, hp⟩ := t
  have k : (r.bundle M.rep).map (r.bundle L.rep)
      (r.map L.rep M.rep (Form.toUpper hp.le)) = aid _ := by
    rw [map_map, Form.map_toUpper, Contra.map_aid]
    rfl
  have e := Form.Edge.of_short (r.bundle M.rep) (r.bundle L.rep) (.refl _)
    (r.mark_short L.rep M.rep hp.short) k
  rwa [Form.reframe_refl, ← r.form_form, ← r.form_form, Form.form_rep, Form.form_rep] at e

theorem edge_iff {L M : Form P} :
    (r.form M).Edge (r.form L) (r.tor X) ↔ L.Edge M X := by
  refine ⟨fun t => ?_, r.edge⟩
  have k := (r.symm.edge t).iso (r.torBounce X).symm
  rw [symm_form_form, symm_form_form] at k
  simpa [← Form.reframe_trans] using k.reframe (r.bounce P).symm

/-- If `U` corresponds to a factorization through `D` of the presenting
monomorphism, its annihilator corresponds to the reversed factorization. -/
theorem markOf_pull_torCut (P : TorPres X) (U : Sb X) (D : R.Bundle)
    (a : Mor P.A.obj D.obj) (b : Mor D.obj P.B.obj)
    (hb : b.Monic) (hi : P.i = a ≫ₐ b) (hr : b.range = P.p.pull U) :
    (r.markOf P).pull (r.torCut U) = (r.map P.A D a).range := by
  let Q : TorPres U.quot :=
    ⟨D, P.B, b, P.p ≫ₐ U.proj,
      ⟨hb, ExactA.iff_range.mpr (by rw [Mor.ker_seq, U.ker_proj, hr]),
        P.short.epic.seq U.proj_epic⟩, inferInstance⟩
  have c : P.Comm Q a (aid _) U.proj :=
    ⟨(Mor.seq_aid _).trans hi, (Mor.aid_seq _).symm⟩
  have e : r.markOf Q ≫ₐ r.tmap U.proj = r.map P.A D a ≫ₐ r.markOf P := r.markOf_tmap c
  rw [torCut, ← (r.markOf_epic Q).range_seq, e, Mor.range_seq, Mor.pull_push]
  apply sup_eq_left.mpr
  rw [← (r.markOf_short P).exact.range, hi, r.map_seq _ D, Mor.range_seq]
  exact Mor.push_le_range ..

namespace Reflects

open Place

variable {r} {v : R.Place} {w : S.Place} (h : r.Reflects v w) {A : R.Bundle}

theorem lat_edge_iff (x y : v.Lat A) :
    (h.lat y).Edge (h.lat x) (r.tor X) ↔ x.Edge y X :=
  r.edge_iff (L := x.form) (M := y.form)

variable {a b c d : ℝ}

theorem lat_grow (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b)
    (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) :
    h.lat (v.grow a b A U) =
      w.grow c d (r.bundle A) (h.windowCut had hbc A U) := by
  let P := v.reducePres hab A
  let x := v.grow a b A U
  let D := x.form.rep
  have hx : x.form ≤ P.B.form := Lat.le_scalarLat_iff.mp (v.grow_upper a b A U)
  let k := P.B.fromForm hx
  have km := P.B.fromForm_monic hx
  have kr : k.range = P.p.pull U := (P.B.range_fromForm hx).trans (v.part_grow ..)
  obtain ⟨i, hi⟩ := km.exists_lift P.i
    (by rw [P.short.exact.range, kr]; exact Mor.ker_le_pull ..)
  have im : P.A.map D i = aid _ := by
    have e : P.A.map P.B P.i = aid _ := v.map_trans hab A
    erw [← hi, Bundle.map_seq _ D, P.B.map_fromForm hx, Mor.seq_aid] at e
    exact e
  let C := (r.bundle A).shift w d
  let j := r.map P.A D i ≫ₐ (h.shiftIso A had).inv
  have jm : (r.bundle D).map C j = aid _ := by
    unfold j
    rw [Bundle.map_seq _ (r.bundle P.A), map_map, im, Contra.map_aid]
    exact (Mor.aid_seq _).trans (h.map_shiftIso_inv A had)
  have ds : (r.bundle D).form = (h.lat x).form := by
    rw [← r.form_form, form_lat]
    exact congrArg r.form (Form.form_rep _)
  have g := C.shadow_reframe (r.bundle D) (.refl _) j jm
  rw [Form.reframe_refl, ds] at g
  have gu : h.lat x ≤ w.scalarLat (r.bundle A) d := Lat.le_scalarLat_iff.mpr g.1
  have gp : (h.lat x).part d = j.range := g.2
  change h.lat x = _
  apply (Lat.part_inj gu (w.grow_upper _ _ _ _)).mp
  rw [gp, part_grow, windowCut, ← Mor.seq_pull, h.reduceIso_proj had hbc A hab,
    Mor.seq_pull, r.markOf_pull_torCut P U D i k km hi.symm kr, IsoA.pull_eq_push]
  exact Mor.range_seq ..

end Reflects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
