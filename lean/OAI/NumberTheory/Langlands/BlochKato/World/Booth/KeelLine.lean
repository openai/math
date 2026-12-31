module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Keel
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelCrop
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetGen

/-!
# Scalar keels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Keel

variable (b : W.Booth T) (i : Bool)
  [b.F.Sound] [BasicAPI] [AxisAPI]

theorem glass_line {c} (n : 0 ≤ c) :
    Glass i (T.axis i c) (b.F.line (-(T.axis i c))) where
  nonneg := (T.axis i).nonneg n
  pure := by simp
  lower := le_rfl
  upper := b.F.line_mono (neg_nonpos.mpr ((T.axis i).nonneg n))
  eq := by
    let p : T.D.pr := -T.ax i c
    change (b.F.line (p : T.D)).chi = 0
    have e : b.F.line (p : T.D) = twist (p : T.D) b.F.free := by
      rw [free, b.F.basic.twist_line, add_zero]
    rw [e, b.F.ax.chi_twist_pr, b.F.ax.chi_free, b.F.ax.charges_free]
    cases i <;> simp [p, quad, polar, wp]

def line {c : T.Axis} (n : 0 ≤ c) : b.Keel i where
  u := ∅
  d := T.mass c
  c := c
  model := b.F.line (-(T.axis i c))
  film P := b.spines.axis c P
  path := {
    near := Local.empty
    base := by
      intro g _
      apply Model.ext
      simp
    nonneg := n
    small := le_rfl
    glass := glass_line b i n
    cap := fun _ => le_rfl
    eval := by
      intro R _ _
      rw [val_line, neg_neg]
      exact b.film_axis i R n
    gen := by
      intro P Q _ _
      rw [← b.extends_axis, ← b.extends_axis]
      exact Inset.gen_divisor ..
  }

theorem high_line {c : T.Axis} (n : 0 ≤ c) (P) :
    (line b i n).high P = b.ambient.axis c P.dawn := (b.extends_axis c P).symm

abbrev blank : b.Keel i := line b i (le_refl 0)

@[simp]
theorem blank_model : (blank b i).model = b.F.free := by simp [blank, line]

@[simp]
theorem blank_d : (blank b i).d = 0 := by simp [blank, line]

theorem high_blank [W.stage.slots.DivisorAlgebra] (P) :
    (blank b i).high P = ((A).obj P.dawn).lo := by
  rw [blank, high_line, Spines.zero, Slots.Divisor.zero_apply]

end Keel
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
