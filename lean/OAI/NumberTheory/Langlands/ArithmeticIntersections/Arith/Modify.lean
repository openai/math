module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.BsRows
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Transporting modifications along realizations

Compatibility with a local embedding intrinsically gives integrality on modified forms,
by a shear test. This simplifies modification arguments
(avoid comparing degrees of generic graphs or choosing pairings of specialization).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Place

variable {R S : Arith}

theorem Place.Lat.rep_bounded {A : R.Bundle} {v : R.Place}
    (x : v.Lat A) (h : A.BoundedSlopes) : x.form.rep.BoundedSlopes := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨s,t,h₁,h₂⟩ := x.near
  rw [A.shift_form] at h₁ h₂
  refine ⟨a + v.weight * s, b + v.weight * t, ⟨fun X => ?_, fun X => ?_⟩⟩
  · refine (Form.d_le_add h₁ X).trans ?_
    rw [Bundle.d_form, Bundle.d_shift, Bundle.deg_form, Bundle.deg_shift]
    refine (add_le_add_left (add_le_add_left (h.lower X) _) _).trans ?_
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact le_of_eq (congrArg _ (by ring!))
  · refine (Form.d_mono h₂ X).trans ?_
    rw [Bundle.d_form, Bundle.d_shift]
    refine (add_le_add_left (h.upper X) _).trans ?_
    rw [← EReal.coe_add]
    exact le_of_eq (congrArg _ (by ring!))

private theorem form_shear {P Q : R.G} (L : Form P) (M : Form Q) (f : Mor P Q) :
    (L.bip M).reframe (bip.shear f) = L.bip M ↔ L.Integral M f := by
  have lemma₁ : (L.bip M).reframe (bip.shear f) ≤ L.bip M ↔ L.Integral M f := by
    rw [Form.reframe_le_iff, Form.integral_from_bip_iff, Form.integral_to_bip_iff]
    simp [Mor.add_seq, Mor.seq_assoc, Form.integral_aid, Form.integral_inr]
  refine ⟨fun h => lemma₁.mp h.le, fun h => ?_⟩
  rcases (lemma₁.mpr h).eq_or_lt with he | he
  · exact he
  exact ((Form.deg_strictMono he).ne (Form.deg_reframe ..)).elim

section
variable [LMS.CompletionTheory.{0}] {C : Ac.{0}} [Tensor C] [Rows C]

private theorem local_shear {v : R.Place} (F : RowFun C R.B) {A B : Row C}
    (h : A.Same B) (f : Mor A.obj B.obj)
    (x : v.Lat (F.row A).bdl) (y : v.Lat (F.row B).bdl) :
    (v.system.pull F).act (.shear h f) ((v.system.pull F).sum h x.pt y.pt) =
      (v.system.pull F).sum h x.pt y.pt ↔
    x.form.Integral y.form (R.gen.map (F.map f)) := by
  have sq : (F.sumIso h).trans (F.rowIso (.shear h f)) =
      (Row.Iso.shear (F.same h) (F.map f)).trans (F.sumIso h) := by
    apply Row.Iso.ext
    have : (bip.iso (IsoA.refl (F.obj A.obj)) (IsoA.refl (F.obj B.obj))).hom = aid _ :=
      bip.map_aid ..
    simpa [TFun.Frame.Lifts, TFun.Frame.sum, TFun.Frame.refl, this] using!
      (TFun.Frame.lifts_refl F.toTFun f).shear
  rw [LMS.pull_act, LMS.pull_sum, ← LMS.act_trans, sq, LMS.act_trans, LMS.act_inj]
  rw [Lat.sum_pt, Lat.act_pt, Lat.pt_inj, Lat.ext_iff, Lat.form_act, Lat.form_bip]
  erw [R.gen_iso_shear (F.map f)]
  exact form_shear ..

variable {v : R.Place} {w : S.Place} {F : RowFun C R.B} {G : RowFun C S.B}
  (e : (v.system.pull F).Embedding (w.system.pull G))

theorem local_integral_iff {A B : Row C} (h : A.Same B) (f : Mor A.obj B.obj)
    {x : v.Lat (F.row A).bdl} {y : v.Lat (F.row B).bdl}
    {x' : w.Lat (G.row A).bdl} {y' : w.Lat (G.row B).bdl}
    (hx : e x.pt = x'.pt) (hy : e y.pt = y'.pt) :
    x.form.Integral y.form (R.gen.map (F.map f)) ↔
    x'.form.Integral y'.form (S.gen.map (G.map f)) := by
  rw [← local_shear F h f x y, ← local_shear G h f x' y', ← hx, ← hy,
      ← e.map_sum, ← e.map_act]
  exact e.map_eq_map.symm

theorem local_has_lat [Complete S] {A : Row C} (x : v.Lat (F.row A).bdl) :
    ∃ x' : w.Lat (G.row A).bdl, e x.pt = x'.pt := by
  simp only [eq_comm (a := e _), exists_pt_iff]
  obtain ⟨t,l,u⟩ := x.isScalarBound_pt
  replace l := e.monotone A l
  replace u := e.monotone A u
  rw [e.map_shift, e.map_zero] at l u
  exact ⟨t,l,u⟩

theorem local_deg {A : Row C} {x : v.Lat (F.row A).bdl} {x' : w.Lat (G.row A).bdl}
    (hw : w.weight = v.weight) (hd : (G.row A).bdl.deg = (F.row A).bdl.deg)
    (hx : e x.pt = x'.pt) :
    x'.form.deg = x.form.deg := by
  have eq : rk x'.pt = rk x.pt := by rw [← hx]; exact e.rk_map _
  rw [Lat.rank_pt, Lat.rank_pt, G.row_dim, F.row_dim, Lat.rank_eq, Lat.rank_eq, hw, hd] at eq
  exact sub_left_inj.mp (div_left_inj' v.weight_pos.ne' |>.mp <|
    (div_left_inj' A.dim_pos.ne').mp eq)

/-- Transporting the presentation of a positive modification by an arrow.
The `IsoA` arguments present generic invertibility of that arrow on both sides. -/
theorem local_form {A B : Row C} (h : A.Same B) (f : Mor A.obj B.obj)
    {x : v.Lat (F.row A).bdl} {x' : w.Lat (G.row A).bdl}
    (hw : w.weight = v.weight) (hd : ∀ X, (G.row X).bdl.deg = (F.row X).bdl.deg)
    (hx : e x.pt = x'.pt)
    (i : IsoA (F.row A).bdl.gen (F.row B).bdl.gen) (hi : R.gen.map (F.map f) = i.hom)
    (j : IsoA (G.row A).bdl.gen (G.row B).bdl.gen) (hj : S.gen.map (G.map f) = j.hom)
    (he : x.form.reframe i = (F.row B).bdl.form) :
    x'.form.reframe j = (G.row B).bdl.form := by
  have ine := local_integral_iff e h f hx
    (y := 0) (y' := 0) (by rw [Lat.pt_zero, Lat.pt_zero]; exact e.map_zero _)
  rw [hi, hj, ← Form.reframe_le_iff, ← Form.reframe_le_iff, Lat.form_zero,
    Lat.form_zero] at ine
  rcases (ine.mp he.le).eq_or_lt with eq|lt
  · exact eq
  have k := Form.deg_strictMono lt
  rw [Form.deg_reframe, local_deg e hw (hd A) hx, ← Form.deg_reframe _ i, he,
    Bundle.deg_form, Bundle.deg_form, hd] at k
  exact (k.false).elim

end

theorem positive_modification [BsClosed R] {v : R.Place}
    (A : Row R.Bs) (x : v.Lat A.asB.bdl) (hx : 0 ≤ x) :
    ∃ (B : Row R.Bs) (f : Mor A.obj B.obj) (i : IsoA A.asB.bdl.gen B.asB.bdl.gen),
      R.gen.map (R.bs.inclR.map f) = i.hom ∧ x.form.reframe i = B.asB.bdl.form := by
  have : A.asB.bdl.Integral x.form.rep (aid _) := by
    rw [← Bundle.integral_form, Form.form_rep, ← Form.le_iff]
    exact hx
  obtain ⟨f,hf⟩ := this
  exact ⟨(x.form.rep.row A.asB.rank_pos_bdl).asBs (x.rep_bounded A.boundedSlopes_asB),
    f, .refl _, hf, (Form.reframe_refl _).trans (Form.form_rep _).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
