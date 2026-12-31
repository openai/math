module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # The secondary index of placement -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Filter

structure Spot where
  w : Word
  e : w.Placement

namespace Spot

instance : Nonempty Spot :=
  ⟨⟨_, Wire.place default⟩⟩

instance : Preorder Spot := Preorder.lift (fun s => s.e.range)

instance : IsDirectedOrder Spot where
  directed s t := by
    obtain ⟨Z,c,h⟩ := Word.Placement.exists_cover _ (s.e.finite_range.union t.e.finite_range)
    exact ⟨⟨Z,c⟩, Set.subset_union_left.trans h, Set.subset_union_right.trans h⟩

abbrev rename (g : Sym) (s : Spot) : Spot := ⟨_, g • s.e⟩

variable {r s t : Spot}

def into (h : s ≤ t) : s.w.Ar t.w := (s.e.exists_pull t.e h).choose

@[simp] theorem pull_into (h : s ≤ t) : t.e.pull (into h) = s.e :=
  (s.e.exists_pull t.e h).choose_spec

theorem into_trans (h : r ≤ s) (k : s ≤ t) :
    into (h.trans k) = (into h).seq (into k) :=
  t.e.pull_injective (by rw [Word.Placement.pull_seq]; simp)

variable {R : Arith} (W : Wires R)

def line (h : s ≤ t) := W.port (into h)

theorem line_trans (h : r ≤ s) (k : s ≤ t) :
    line W (h.trans k) = (line W h).trans (line W k) := by
  unfold line Wires.port
  rw [into_trans h k]
  exact Ctx.Emb.port_trans ..

end Spot

/-- Placement frame. -/
def secondary : UFrame Spot := ⟨Ultrafilter.of atTop⟩

theorem secondary_ge (s : Spot) : ∀ᶠ t in secondary.f, s ≤ t :=
  Ultrafilter.of_le _ (eventually_ge_atTop s)

abbrev Idx (I : Type) := I × Spot

variable {I : Type} {R : Arith}

abbrev frame (U : UFrame I) : UFrame (Idx I) := U.prod secondary

abbrev obj (W : Wires R) (k : Idx I) : R.Bundle := W.obj k.2.w

theorem eventual (U : UFrame I) (s : I → Spot) :
    ∀ᶠ k in (frame U).f, s k.1 ≤ k.2 :=
  U.eventually_prod.mpr (Eventually.of_forall fun i => secondary_ge (s i))

theorem eventual_const (U : UFrame I) (s : Spot) :
    ∀ᶠ k in (frame U).f, s ≤ k.2 :=
  eventual U (fun _ => s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
