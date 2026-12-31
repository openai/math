module

public import OAI.NumberTheory.Langlands.Arrows.Scene
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Reading back subobjects in a scene

The `Lens` interface is used for both windows and generic subobjects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C D : Ac.{0}} [Abel D] [Measured D]

/-- Read subobjects of `F X` as points of the space for `X`. -/
structure Lens (S : Scene C) (F : AF C D) (a b : ℝ) where
  le : a ≤ b
  read {X} : Sb (F X) → S.P X
  read_le_read {X} {u v : Sb (F X)} : read u ≤ read v ↔ u ≤ v
  read_inf {X} (u v : Sb (F X)) : read (u ⊓ v) = read u ⊓ read v
  read_sup {X} (u v : Sb (F X)) : read (u ⊔ v) = read u ⊔ read v
  read_bot (X) : read ⊥ = S.anchor X a
  read_top (X) : read ⊤ = S.anchor X b
  len_sb {X} (u : Sb (F X)) : (len D).sb u = rk (read u) - a * BT.mass (S.P X)
  test {X Y} (f : Mor X Y) (u v) :
    (F.map f).push u ≤ v ↔ S.arrow.arr (read u) f (read v)
  read_prod {X Y} (u : Sb (F X)) (v : Sb (F Y)) :
    read ((F.bipIso X Y).inv.push (u.prod v)) = S.arrow.pair (read u) (read v)
  read_fst {X Y} (u : Sb (F (bip X Y))) :
    read ((F.map bip.fst).push u) = S.arrow.fst (read u)
  read_ker {X Y} (u : Sb (F (bip X Y))) :
    read ((F.map bip.inr).pull u) = S.arrow.ker (read u)
  read_tr {X Y} (e : IsoA X Y) (u : Sb (F X)) :
    read ((F.map e.hom).push u) = S.arrow.tr e (read u)

namespace Lens

variable {S : Scene C} {F : AF C D} {a b : ℝ} (l : S.Lens F a b) {X : C}

theorem read_injective : Function.Injective (l.read (X := X)) :=
  fun _ _ h => le_antisymm (l.read_le_read.mp h.le) (l.read_le_read.mp h.ge)

theorem anchor_le_read (u : Sb (F X)) : S.anchor X a ≤ l.read u :=
  (l.read_bot X).symm.le.trans (l.read_le_read.mpr bot_le)

theorem read_le_anchor (u : Sb (F X)) : l.read u ≤ S.anchor X b :=
  (l.read_le_read.mpr le_top).trans (l.read_top X).le

end Lens
end OAI.NumberTheory.Langlands.Arrows.Scene
