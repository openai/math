module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Road
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Mix at broad widths via second rectangle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

open CategoryTheory.Langlands

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

local notation:max "ra" => radA A B D
local notation:max "rb" => radB A B D
local notation:max "mx" => mix A B D
local notation:max "mw" => mixWide A B D
local notation:max "S" X:arg u:arg => Bundle.obj (A.S X u)
local notation:max "T" v:arg => Bundle.obj (B.T v)
local notation:max "SZ" Z:arg v:arg => Bundle.obj (B.S Z v)


omit ha hb in
private lemma rect (h : Margin X D Z) :
    SecondRect (G := Unit) X.profile D.profile Z.profile := by
  intro y x hx hy
  rw [Box.profile_apply] at hx hy
  split at hx <;> try exact (lt_irrefl _ hx).elim
  split at hy <;> try exact (lt_irrefl _ hy).elim
  rename_i k l
  have g : (y*x).1.toAdd ∈ Z.band.region :=
    ⟨h.lo.trans_lt (add_lt_add l.1 k.1),(add_le_add l.2 k.2).trans h.hi⟩
  rw [Box.profile_apply, Box.profile_apply, Box.profile_apply, ite_eq_left k, ite_eq_left l, ite_eq_left g]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_left X.pos.le D.band.lower_pos
    (Real.exp_le_exp.mpr l.1.le))).trans h.age.le

lemma margin_le [RectangleTheory] (h : Margin X D Z) (u) (hv : 0 ≤ v) :
    (tRight (A.S X u).gen).sub (B.evG Z v).ker ≤ J X u v := by
  have fit := (ha.setup.thick X u).fits
  have k := RectangleTheory.second ha.setup hb.setup (H := 0) (by rwa [zero_add]) hv (rect h)
  rw [zero_add, hb.setup.label.kernel_profile hb.valid hv, hb.setup.label.kernel_profile hb.valid hv] at k
  have top : (Port.slot X).D (tag A) u 0 (B.T v) = ⊤ := by
    change (tLeft _).sub ((tag A).slotK _ _ _) = _
    rw [ha.slot.top, AF.sub_top]
  rw [top, inf_top_eq] at k
  exact k


omit ha hb [Ambient R] in
lemma right_projection {C C' : R.Bundle} {f : Mor C.obj C'.obj} {K} (h : Projection C C' f K)
    (H : R.Bundle) :
    Projection (C.tensor H) (C'.tensor H) (f ▷ₐ H.obj) ((tRight H.gen).sub K) where
  epic := (R.exact_right _).map_epic h.epic
  ker := by
    rw [Bundle.map_tensor,Bundle.map_aid,← h.ker,(tRight_exact _).sub_ker]
    rfl

omit ha hb [Ambient R] in
lemma left_projection {C C' : R.Bundle} {f : Mor C.obj C'.obj} {K} (h : Projection C C' f K)
    (H : R.Bundle) :
    Projection (H.tensor C) (H.tensor C') (H.obj ◁ₐ f) ((tLeft H.gen).sub K) where
  epic := (R.exact_left _).map_epic h.epic
  ker := by
    rw [Bundle.map_tensor,Bundle.map_aid,← h.ker,(tLeft_exact _).sub_ker]
    rfl

omit ha in
lemma evSZ (X u) (hz : Z.mass < v) : (B.ev Z v ▷ₐ S X u).Epic :=
  (R.exact_right _).map_epic (hb.ev_epic hz)

variable [RectangleTheory] (h : Margin X D Z)
include h

lemma wide (u) (hv : D.mass < v) (hz : Z.mass < v) :
    B.ev Z v ▷ₐ S X u ≫ₐ mw X Z u v = ep X u v :=
  (right_projection (hb.ev_projection hz) (A.S X u)).desc (C := Q₀ X u v)
    ((ha.margin_le hb h u (D.mass_pos.trans hv).le).trans (ha.proj hb X u hv).ker.ge)


lemma wideA (p) (hu : u ≤ w) (hv : D.mass < v) (hz : Z.mass < v) :
    Tile (mw X Z u v) (mw X Z w v) (SZ Z v ◁ₐ A.radS p X u w) (ra p X u w v) := by
  refine ((Tile.refl _).tensor (Tile.unit _)).cancel (hb.evSZ X u hz) ?_
  rw [ha.wide hb h u hv hz,ha.wide hb h w hv hz]
  exact ha.tA hb p X hu hv

omit [RectangleTheory] h hb in
lemma ev_tile (p X) (hu : 0 ≤ u) (hw : u ≤ w) :
    Tile (A.ev X u) (A.ev X w) (A.radT p u w) (A.radS p X u w) :=
  (ha.valid.radT_ev X (ha.use p) hu hw).symm

lemma wideB (p u) (hv : D.mass < v) (hz : Z.mass < v) (hw : v ≤ w) :
    Tile (mw X Z u v) (mw X Z u w) (B.radS p Z v w ▷ₐ S X u) (rb p X u v w) := by
  refine ((hb.ev_tile p Z (D.mass_pos.trans hv).le hw).tensor (Tile.refl (aid _))).cancel
    (hb.evSZ X u hz) ?_
  rw [ha.wide hb h u hv hz,ha.wide hb h u (hv.trans_le hw) (hz.trans_le hw)]
  exact ha.tB hb p X u hv hw

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
