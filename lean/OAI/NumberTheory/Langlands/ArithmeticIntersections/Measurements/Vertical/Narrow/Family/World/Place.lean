module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Check
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Edge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
Certifying placement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Assembly Model

namespace Family.World

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

variable [Engine] [Nontrivial N]
variable {c : ℝ} {α : Apt N} {C : Cell Plane}

omit [Nontrivial N] in
lemma cut_free [WideAPI A] (hx : w.Val t X b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ ∃ Y, v.Cut t b c X Y := by
  obtain ⟨_, k, h⟩ := attained hx.future
  obtain ⟨_, j, Y, g⟩ := WideAPI.vertical h hc
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  refine ⟨_, k.trans j.free, Y, (g r).sight_right, (g r).sight_left, ?_, ?_⟩
  · exact fun n => Val.of_via fun s => by simpa using (g s).right (t+n) (by simp)
  · exact fun n => Val.of_via fun s => by simpa using (g s).left (t-n) (by simp)

variable [Sound A] {U : Model A.data} [Good U]

omit [Engine] [Nontrivial N] in
lemma Cut.extend (h : w.Cut t b c X Y) (d : w ≤ v) :
    v.Cut t b c X Y :=
  ⟨h.below.extend d, h.above.extend d,
    fun n => Data.Val.extend (h.right n) d,
    fun n => Data.Val.extend (h.left n) d⟩

variable [WideAPI A] {x : U.A w t}

lemma future_bracket (hx : Word X x) (h : (U.cuts w t α).On C x) (n) :
    ∀ᶠ v in w.future, v.Bracket t X α C n := by
  refine future_iff.mpr fun _ g => ?_
  obtain ⟨_, l⟩ := Live.lower (hx.extend g.le).live
  have ne := (radius_pos n).ne'
  obtain ⟨_, i, _, p⟩ := cut_free l (neg_ne_zero.mpr ne)
  obtain ⟨_, j, _, q⟩ := cut_free p.high.val ne
  refine ⟨_, i.trans j, fun _ k => ?_⟩
  have p := p.extend (j.trans k).le
  have q := q.extend k.le
  obtain ⟨F⟩ := Parapet.frame_exists C
  refine ⟨_, _, _, p, q, F, fun f hf => ?_⟩
  have d := (((g.trans i).trans j).trans k).le
  obtain ⟨wd, cp⟩ := (hx.extend d).band p.low p.high q.low q.high α
  have o := (Parapet.on_map d h).proj (band n)
  rw [← wd.eq, Good.on_val cp t α C F.walls F.normal F.region_eq F.gap] at o
  obtain ⟨_, h⟩ := o f hf
  exact ⟨_, fun k => h k (Nat.cast_nonneg k)⟩

lemma future_placed (h : (U.cuts w t α).On C x) :
    ∀ᶠ v in w.future, ∀ d : w ≤ v, ∃ X, Word X (U.map d x) ∧ v.Placed t X α C := by
  refine seed fun _ g => ?_
  obtain ⟨_, i, hv⟩ := attained (future_word (U.map g.le x))
  obtain ⟨X, wd⟩ := hv i.le
  rw [Good.map_trans] at wd
  refine ⟨_, i, ?_⟩
  filter_upwards [future_free, eventually_countable_forall.mpr
    (future_bracket wd (Parapet.on_map _ h))] with _ k b d
  have wd := wd.extend k.le
  rw [Good.map_trans] at wd
  exact ⟨X, wd, wd.live, b⟩

lemma future_certificate (x : U.A w t) (α : Apt N) (C : Cell Plane) :
    ∀ᶠ v in w.future, ∀ (d : w ≤ v) X, Word X (U.map d x) →
      ∃ Y, v.Certificate t X α C Y := by
  classical
  obtain ⟨S, hs, c⟩ := Cell.exists_isSubdivision_mem (le_top (a := C))
  let P := U.cuts w t α
  filter_upwards [eventually_countable_forall.mpr fun D : S =>
    future_placed (CellCuts.on_proj P D x)] with v g d X wd
  choose! f hf using (fun D i => g ⟨D,i⟩ d)
  refine ⟨_, S, hs, c, f, fun D i => (hf D i).2, ?_, rfl⟩
  apply (wd.eq_iff (Word.sum (g := fun D => U.map d (P.proj D x))
    (fun D i => (hf D i).1))).mp
  rw [← map_sum, CellCuts.sum_proj (f := fun D => D) _ hs, CellCuts.proj_top]

end Family.World

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
