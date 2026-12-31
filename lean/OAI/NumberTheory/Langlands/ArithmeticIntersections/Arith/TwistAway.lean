module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Testing away twists

A nonnegative twist is away (at a place) iff its unit arrow is epic
on each window there. In particular paths of a coprime place yield
away twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith} {D : R.Twist}

namespace Twist

theorem integral (h : 0 ≤ D) : R.unit.Integral D.form.rep (aid _) := by
  rw [← Bundle.integral_form, Form.form_rep]
  exact (Form.le_iff ..).mp h

/-- Unit arrow of an effective twist. -/
def inc (h : 0 ≤ D) : Mor (tUnit R.C) D.form.rep.obj :=
  (integral h).lift

@[simp] theorem map_inc (h : 0 ≤ D) :
    R.unit.map D.form.rep (inc h) = aid _ :=
  (integral h).map_lift

end Twist

theorem Bundle.grow_eq (A : R.Bundle) (h : 0 ≤ D) :
    A.grow h = (tRUnit A.obj).inv ≫ₐ A.obj ◁ₐ Twist.inc h := by
  apply A.map_injective
  rw [map_grow]
  unfold twist
  rw [map_to_reframe, map_seq _ (A.tensor R.unit), map_tRUnit_inv,
    map_tensor, map_aid, Twist.map_inc]
  rw (transparency := .instances) [tMap_aid, Mor.seq_aid]
  exact (IsoA.inv_hom _).symm

variable {v w : R.Place}

namespace Twist

theorem inc_isIso_of_grow (h : 0 ≤ D) (a b : ℝ)
    (hh : ((v.reduce a b).map (R.unit.grow h)).IsIso) :
    ((v.reduce a b).map (inc h)).IsIso := by
  rw [Bundle.grow_eq, AF.map_seq] at hh
  have h₁ := hh.of_seq_right ((v.reduce a b).map_isIso (tRUnit _).inv_isIso)
  have h₂ := h₁.seq ((v.reduce a b).map_isIso (tLUnit _).hom_isIso)
  rw (transparency := .instances) [← AF.map_seq, tLUnit_nat, AF.map_seq] at h₂
  exact h₂.of_seq_right ((v.reduce a b).map_isIso (tLUnit _).hom_isIso)

theorem grow_isIso_of_inc (h : 0 ≤ D) (a b : ℝ)
    (hh : ((v.reduce a b).map (inc h)).IsIso) (A : R.Bundle) :
    ((v.reduce a b).map (A.grow h)).IsIso := by
  rw [Bundle.grow_eq, AF.map_seq]
  refine ((v.reduce a b).map_isIso (tRUnit _).inv_isIso).seq ?_
  rw [Place.reduce_map]
  refine Mor.IsIso.of_seq_left ?_ (tAssoc _ _ _).hom_isIso
  rw [tAssoc_nat]
  exact (tAssoc _ _ _).hom_isIso.seq ((tLeft _).map_isIso hh)

theorem Away.inc_iso (d : D.Away v) (a b : ℝ) :
    ((v.reduce a b).map (inc d.nonneg)).IsIso :=
  inc_isIso_of_grow _ _ _ (d.iso ..)

theorem away_of_unit_grow (h : 0 ≤ D)
    (hh : ∀ a b, ((v.reduce a b).map (R.unit.grow h)).IsIso) : D.Away v :=
  ⟨h, fun _ a b => grow_isIso_of_inc h a b (inc_isIso_of_grow h a b (hh a b)) _⟩

private theorem of_epic {X Y : R.C} [IsTorsion X] {f : Mor X Y}
    (hf : f.Epic) (e : R.deg X = R.deg Y) : f.IsIso := by
  rw [R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩, add_eq_right] at e
  exact (f.exact_ker.monic_iff.mpr ((R.deg_eq_zero.mp e).eq_from _)).isIso hf

theorem away_iff_inc_epic (h : 0 ≤ D) :
    D.Away v ↔ ∀ a b, ((v.reduce a b).map (inc h)).Epic := by
  refine ⟨fun d _ _ => (d.inc_iso ..).epic, fun hh => ?_⟩
  refine ⟨h, fun _ a b => grow_isIso_of_inc h a b (of_epic (hh a b) ?_) _⟩
  have hr : R.rk (tUnit R.C) = R.rk D.form.rep.obj :=
    (R.rank_iso R.unit.iso).trans (R.rank_iso D.form.rep.iso).symm
  rw [Place.deg_reduce, Place.deg_reduce, hr]

end Twist

namespace Place

theorem twist_inc {a : ℝ} (ha : 0 ≤ a) :
    Twist.inc (v.twist_nonneg ha) = v.lineUnit.inv ≫ₐ v.step 0 a := by
  apply R.unit.map_injective (v.lineBundle a)
  rw [Bundle.map_seq _ (v.lineBundle 0), map_lineUnit_inv, map_step _ ha]
  exact (Twist.map_inc _).trans (Mor.aid_seq _).symm

theorem Coprime.twist_away (h : v.Coprime w) {a : ℝ} (ha : 0 ≤ a) :
    (w.twist a).Away v := by
  rw [Twist.away_iff_inc_epic (w.twist_nonneg ha)]
  intro b c
  rw [twist_inc ha]
  change ((v.reduce b c).map (w.lineUnit.inv ≫ₐ w.step 0 a)).Epic
  rw [AF.map_seq]
  refine ((v.reduce b c).map_isIso w.lineUnit.inv_isIso).epic.seq ?_
  have he := (v.reduce_rightExact b c
    (w.windowProj_short ha).exact (w.windowProj_epic _ _)).1
  exact he.epic_iff.mpr ((h.symm 0 a b c).eq_to _)

theorem Coprime.twist_split (h : v.Coprime w) (a : ℝ) :
    (w.twist a).Split v 0 := by
  rcases le_total 0 a with ha | ha
  · exact (h.twist_away ha).split
  simpa only [twist_neg, neg_neg, neg_zero] using
    (h.twist_away (neg_nonneg.mpr ha)).split.neg

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
