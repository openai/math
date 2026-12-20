module

public import OAI.NumberTheory.HeckeWeil.AR.Subspace
public import OAI.NumberTheory.HeckeWeil.AR.Register

/-!
# Bounded local wrapper

In particular `Bnd X` is a `WindowLat` when `X` is WBT.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

def cappedSet (X : Type*) [ShiftLat X] : Set X := {x | Capped x}

/-- Bounded/capped part of a local space. -/
abbrev Bnd (X : Type*) [ShiftLat X] := Region (cappedSet X)

namespace Bnd

section
variable {X : Type*} [ShiftLat X]

instance : Region.Pointed (cappedSet X) := ⟨capped_zero⟩
instance : Region.Lat (cappedSet X) := ⟨Capped.inf, Capped.sup⟩
instance : Region.ShiftClosed (cappedSet X) := ⟨Capped.shift⟩

lemma capped (x : Bnd X) : Capped x.val := x.mem

instance : Nonempty (Region (cappedSet X)) := ⟨0⟩

end

variable {X : Type*} [WBT X]

lemma tight (x : Bnd X) : Tight x.val := (capped x).tight

lemma exists_lub (s : Set (Bnd X)) (ne : s.Nonempty) (bd : BddAbove s) :
    ∃ x, IsLUB s x := by
  have h {b} (hb : b ∈ upperBounds s) : b.val ∈ upperBounds (Region.val '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb hy
  obtain ⟨b, hb⟩ := bd
  obtain ⟨x, hx⟩ := SortMetric.exists_lub _ (ne.image Region.val) ⟨b.val, h hb⟩
  obtain ⟨a, ha⟩ := ne
  exact ⟨⟨x, Capped.of_between a.mem b.mem (hx.1 ⟨a, ha, rfl⟩) (hx.2 (h hb))⟩,
    fun y hy => hx.1 ⟨y, hy, rfl⟩, fun _ hy => hx.2 (h hy)⟩

lemma exists_glb (s : Set (Bnd X)) (ne : s.Nonempty) (bd : BddBelow s) :
    ∃ x, IsGLB s x := by
  have h {b} (hb : b ∈ lowerBounds s) : b.val ∈ lowerBounds (Region.val '' s) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb hy
  obtain ⟨b, hb⟩ := bd
  obtain ⟨x, hx⟩ := SortMetric.exists_glb _ (ne.image Region.val) ⟨b.val, h hb⟩
  obtain ⟨a, ha⟩ := ne
  exact ⟨⟨x, Capped.of_between b.mem a.mem (hx.2 (h hb)) (hx.1 ⟨a, ha, rfl⟩)⟩,
    fun y hy => hx.1 ⟨y, hy, rfl⟩, fun _ hy => hx.2 (h hy)⟩

open Classical in
instance : WindowLat (Region (cappedSet X)) where
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_csSup s ne bd := epsilon_spec (exists_lub s ne bd)
  isGLB_csInf s ne bd := epsilon_spec (exists_glb s ne bd)
  capped x := capped x
  strict := ⟨fun {x y} h =>
    lt_of_not_ge fun k => h.ne (Region.ext ((tight x).eq_of_len (tight y) h.le k))⟩

end Bnd

end OAI.NumberTheory.HeckeWeil.AR
