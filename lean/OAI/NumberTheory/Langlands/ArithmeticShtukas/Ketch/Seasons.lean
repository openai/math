module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import Mathlib.Topology.UniformSpace.Real

/-!
# The first step of vertical timing

For the long crossing, fix an old multiplier c, choose an unbounded
positive ν after it, set d=cν, and proceed to the usual angular and
lag timing of a vertical reading at (d,ν).

For the thin crossing, specialize to fixed ν, d varying with a month
and tending to 0, with month σ chosen after each old year.
(The month is an abstract frame; an old stock too can depend on the
month-frame.)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open Filter Topology

variable {I J M : Type} {U : UFrame I} {V : UFrame J} {R : UFrame M}

structure Voyage (U : UFrame I) (V : UFrame J) where
  b : U.Branch V
  d : J → Multiplier
  ν : J → Multiplier

namespace Voyage

variable (v : Voyage U V)

abbrev ratio (j : J) : Multiplier :=
  ⟨(v.d j).1 / (v.ν j).1, div_pos (v.d j).2 (v.ν j).2⟩

structure Long (c : I → Multiplier) : Prop where
  ratio_eq (j) : v.ratio j = c (v.b.base j)
  large (i) : Tendsto (fun j => (v.d j).1) (v.b.over i).f atTop
  grows (i) : Tendsto (fun j => (v.ν j).1) (v.b.over i).f atTop

def summer (U : UFrame I) (c : I → Multiplier) : Voyage U (Draw.frame U) where
  b := Draw.after U
  d j := ⟨Draw.width c j, Draw.width_pos c j⟩
  ν j := ⟨Draw.q j.2, Draw.q_pos _⟩

lemma summer_long (U : UFrame I) (c : I → Multiplier) : (summer U c).Long c where
  ratio_eq j := Subtype.ext (mul_div_cancel_right₀ _ (Draw.q_pos j.2).ne')
  large := Draw.tendsto U c
  grows _ := fun _ h => Draw.tends h

end Voyage

structure Winter (U : UFrame I) (V : UFrame J) (_R : UFrame M) where
  b : U.Branch V
  σ : J → M
  d : M → Multiplier
  ν : Multiplier

namespace Winter

variable (w : Winter U V R)

abbrev voyage : Voyage U V :=
  ⟨w.b, w.d ∘ w.σ, fun _ => w.ν⟩

structure Thin : Prop where
  month (i) : Tendsto w.σ (w.b.over i).f R.f
  low : Tendsto (fun m => (w.d m).1) R.f (𝓝 0)

lemma Thin.small {w : Winter U V R} (h : w.Thin) (i) :
    Tendsto (fun j => (w.voyage.d j).1) (w.b.over i).f (𝓝 0) :=
  h.low.comp (h.month i)

def move {A : Type} (j : Sigma fun _ : J => A) : Sigma fun _ : M => A :=
  ⟨w.σ j.1, j.2⟩

lemma Thin.move {w : Winter U V R} (h : w.Thin) (i) {A : Type} (Z : UFrame A) :
    Tendsto w.move ((w.b.trans (.left V fun _ => Z)).over i).f
      (R.bind fun _ => Z).f :=
  fun _ hs => h.month i hs

end Winter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
