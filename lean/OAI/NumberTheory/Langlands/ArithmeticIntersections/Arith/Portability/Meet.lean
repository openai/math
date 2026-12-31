module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Loss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.OrdinaryLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! # A pair of forms and their meet/join -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

open Probability.Langlands

open _root_.MeasureTheory Set
open scoped Ac

variable {R : Arith} {Q : R.Bundle}

private theorem short {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (hf : f.Monic) (hg : g.Epic) (h : f ≫ₐ g = 0)
    (r : R.rk Y = R.rk X + R.rk Z) (d : R.deg Y = R.deg X + R.deg Z) :
    ShortExactA f g := by
  have s : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic, g.exact_ker, hg⟩
  let e := f.range.incl_monic.iso hf f.range.range_incl
  exact ⟨hf, ExactA.iff_range.mpr
    (R.eq_of_le_of_deg (Mor.range_le_ker_iff.mpr h)
      ((R.rk_iso e).trans (add_right_cancel (r.symm.trans (R.rk_exact s))))
      (((R.deg_iso e).trans (add_right_cancel (d.symm.trans (R.deg_exact s)))).ge)), hg⟩

private structure On (Q : R.Bundle) where
  obj : R.C
  iso : IsoA (R.η obj) Q.gen
  bundled : IsBundle obj

private abbrev On.b (A : On Q) : R.Bundle :=
  ⟨A.obj, Q.gen, A.iso, A.bundled⟩

private abbrev origin (Q : R.Bundle) : On Q :=
  ⟨Q.obj, Q.iso, Q.isBundle⟩

private noncomputable abbrev point (x : Q.Chart) : On Q :=
  ⟨x.val.rep.obj, x.val.rep.iso, x.val.rep.isBundle⟩

private theorem diamond {A B C D : On Q} {f : Mor A.obj B.obj} {g : Mor A.obj C.obj}
    {i : Mor B.obj D.obj} {j : Mor C.obj D.obj}
    (hf : A.b.map B.b f = aid _) (hg : A.b.map C.b g = aid _)
    (hi : B.b.map D.b i = aid _) (hj : C.b.map D.b j = aid _)
    (h : IsLUB {B.b.form, C.b.form} D.b.form)
    (d : A.b.deg + D.b.deg = B.b.deg + C.b.deg) :
    ShortExactA (bip.lift f (-g)) (bip.desc i j) := by
  apply short
  · apply Mor.Monic.of_seq (g := bip.fst)
    rw [bip.lift_fst, ← A.b.monic_map_iff B.b, hf]
    exact (Mor.IsIso.aid _).monic
  · have b := D.b.shadow_reframe B.b (.refl _) i hi
    have c := D.b.shadow_reframe C.b (.refl _) j hj
    rw [Form.reframe_refl] at b c
    rw [Mor.epic_iff_range, bip.range_desc, ← b.2, ← c.2,
      ← D.b.shadow_lub b.1 c.1 h, Bundle.shadow_self]
  · rw [bip.lift_desc, Mor.neg_seq, add_neg_eq_zero]
    apply A.b.map_injective D.b
    rw [A.b.map_seq B.b, A.b.map_seq C.b, hf, hg, hi, hj]
  · have r (U : On Q) : R.rk U.obj = Q.rank := U.b.rank_eq_rk.symm
    rw [R.rk_bip, r, r, r, r]
  · rw [R.deg_bip]
    exact d.symm


variable {x y : Q.Chart} {v : R.Place} {V : Set R.Place}

private theorem leg (hc : ∀ w ∈ V, v.Coprime w) (hx : Supported v x) (hy : Supported v y)
    (h : x ≤ y) (A B : On Q) (ha : A.b.form = x.val) (hb : B.b.form = y.val) :
    ∃ f : Mor A.obj B.obj, Isogeny V A.b B.b f ∧ A.b.map B.b f = aid _ := by
  have le : A.b.form ≤ B.b.form := ha ▸ hb ▸ h
  rw [Form.le_iff, Bundle.integral_form] at le
  obtain ⟨f,hf⟩ := le
  refine ⟨f, ⟨?_, fun w hw a b ↦ w.reduce_iso_of_lub A.b B.b (.refl _) hf fun hab ↦ ?_⟩, hf⟩
  · rw [hf]; exact .aid _
  · erw [Form.reframe_refl, ← Bundle.shift_form, ← Bundle.shift_form, ← Bundle.shift_form, ha, hb]
    exact move_lub hx hy (hc _ hw) h hab

theorem correct_of_form [Coherent R] {c : ℝ} (hc : ∀ w ∈ V, v.Coprime w)
    (hx : Supported v x)
    (hp : Semistable x.val.rep c)
    (h : Q.deg - (Q.form.base ⊓ x).deg ≤ callPayoff Q.slope c) :
    Nonempty (Correction Q Q.slope V c) := by
  let l := Q.form.base ⊓ x
  let u := Q.form.base ⊔ x
  have form (y : Q.Chart) : (point y).b.form = y.val := y.val.form_rep
  have b := supported_base Q v
  have hl : Supported v l := b.inf hx
  have hu : Supported v u := b.sup hx
  obtain ⟨_,hf,f⟩ := leg hc hl b inf_le_left (point l) (origin Q) (form l) rfl
  obtain ⟨_,hg,g⟩ := leg hc hl hx inf_le_right (point l) (point x) (form l) (form x)
  obtain ⟨_,hi,i⟩ := leg hc b hu le_sup_left (origin Q) (point u) rfl (form u)
  obtain ⟨_,hj,j⟩ := leg hc hx hu le_sup_right (point x) (point u) (form x) (form u)
  refine has_correction_of_loss hp hf hg hi hj (diamond f g i j ?_ ?_) h
  · rw [form, form]
    exact Form.Component.isLUB_val_sup Q.form.base x
  · change l.deg + u.deg = Q.deg + x.deg
    rw [add_comm, Q.form.base.deg_sup_add_deg_inf x, ← Q.deg_form]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
