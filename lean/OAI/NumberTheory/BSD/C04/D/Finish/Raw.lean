module

public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C04.Ambient.Basic
public import OAI.NumberTheory.BSD.C04.Sector

@[expose] public section

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

namespace AC.Place

variable {A : AC} [A.Tensor]

/-- Overlap at this place, in rank-duration units (not multiplied by
the local weight), for dual cuts; thus colength of the join of reductions. -/
def dualOverlap (v : A.Place) (d : ℝ) (B : A.Bundle) (x y : B.DCut) : ℝ :=
  (A.degree (v.R d B) -
    A.dlen (v.spec d B (ofDual x) ⊔ v.spec d B (ofDual y))) / v.n

end AC.Place

namespace C04

/-- A realization in an arithmetic system, at its sectors. -/
structure RawRealization (A : AC) [A.Tensor] (V : Sector → A.Place) (a : Ambient Sector) where
  B : A.Bundle
  neutral : B.Neutral
  send : a.L → B.DCut
  map_bot : send ⊥ = ⊥
  map_top : send ⊤ = ⊤
  map_inf (x y) : send (x ⊓ y) = send x ⊓ send y
  map_sup (x y) : send (x ⊔ y) = send x ⊔ send y
  len_send (x) : len (send x) = len x
  cost_le (x) : B.cost (send x) ≤ a.ht x
  overlap_send (s d x y) :
    (V s).dualOverlap d B (send x) (send y) = a.overlap s d x y

namespace RawRealization

attribute [simp] map_bot map_top len_send

variable {A : AC} [A.Tensor] {V : Sector → A.Place} {a : Ambient Sector}
  (R : RawRealization A V a)

lemma rank : R.B.rank = total a.L := by
  have h := R.len_send ⊤
  rw [map_top] at h
  change total (R.B.fiber.Cut)ᵒᵈ = _ at h
  rw [total_orderDual] at h
  exact h

lemma isometry : Isometry R.send :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_d1, dist_eq_d1, d1_eq_sub, d1_eq_sub,
        ← R.map_inf, ← R.map_sup, len_send, len_send]

@[simp] lemma send_eq_iff (x y) : R.send x = R.send y ↔ x = y :=
  R.isometry.injective.eq_iff

@[simp] lemma send_le_iff (x y) : R.send x ≤ R.send y ↔ x ≤ y := by
  rw [← inf_eq_left, ← R.map_inf, R.send_eq_iff, inf_eq_left]

lemma mono : Monotone R.send := fun _ _ => (R.send_le_iff ..).mpr

lemma dgood_send {x : a.L} (hx : a.ht x ≠ ⊤) : R.B.DGood (R.send x) :=
  (R.B.cost_ne_top _).mp ((R.cost_le x).trans_lt (lt_top_iff_ne_top.mpr hx)).ne

lemma dclear_send {x : a.L} (hx : a.ht x = 0) : R.B.DClear (R.send x) :=
  (R.neutral.dclear_iff _).mpr (le_antisymm ((R.cost_le x).trans_eq hx)
    (R.neutral.cost_nonneg _))

end RawRealization

end C04
end OAI.NumberTheory.BSD
