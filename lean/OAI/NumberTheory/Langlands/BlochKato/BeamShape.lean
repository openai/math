module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Load.TakePrice
public import OAI.NumberTheory.Langlands.BlochKato.Descent.MergeMotion

/-!
# The age side of a ferry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World

open ArithmeticIntersections Packet
open Descent Section Fam Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  {T : Surface (C.G k)}

local notation "G" => C.G k

variable {i : Bool} {ι : Type} [Fintype ι] {x y : W.Pattern ι} {u : Set Wire}
  {g : TimeGroup (C.G k)} {S : W.Beam ι}

omit [Fintype ι] in
theorem _root_.OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth.Valid.pitched
    {x : W.Pattern ι} (a : x.Valid) : Pitched T x.age :=
  ⟨a.nn,a.short,a.sep⟩

namespace Beam.Works

open Analysis.Langlands

variable (h : Beam.Works W i x y u g S)
include h

theorem temp_eq : S.z.temp = S.l.score x.temp + S.r.score y.temp :=
  funext fun j => Score2.ext (congrArg Score.ge (h.temp j))

theorem left : S.l.Refines x.age S.z.age where
  nn := h.l_pos
  span a := by
    apply turn_injective (!i)
    simpa [Cloth.span] using h.span a 0

theorem right_span (a) : S.z.span i (S.r.take a) = mergeAge 0 (y.span i a) g := by
  simpa [Cloth.span] using h.span 0 a

theorem right (e : g = 1) : S.r.Refines y.age S.z.age where
  nn := h.r_pos
  span a := turn_injective (!i) (by simpa [e,Cloth.span] using h.right_span a)

theorem fee (law : T.score.Sound) (a : ι → ℝ) :
    T.form (T.rel (∑ j, S.r.take a j • S.z.age j)) =
      Age.u g * T.form (T.rel (∑ j, a j • y.age j)) := by
  rw [← form_turn _ law (!i)]
  change T.form (T.rel (S.z.span i (S.r.take a))) = _
  rw [h.right_span,form_mergeAge _ _ law,Cloth.span,form_turn _ law]

theorem span_width :
    S.z.span i S.z.width = mergeAge (x.span i x.width) (y.span i y.width) g := by
  rw [h.width,h.span]

theorem span_lift :
    S.z.span i S.z.lift = mergeAge (x.span i x.lift) (y.span i y.lift) g := by
  rw [h.lift,h.span]

end Beam.Works
end World
end OAI.NumberTheory.Langlands.BlochKato
