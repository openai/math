module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Twin sparks

Used for two-slot palettes with commissioned motion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

open LatticeModifications Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) {I : Type} (u : UFrame I)

def twin : Spark g := { b with slot := b.slot + 1 }

def union : Supply.Face := b.face ∪ b.twin.face

def both (I : Type) : Ramp g.clock I := { b.ramp I with shape := b.union }

/-- Spinning shared colors in two slots. -/
def bothSpin (r : I → g.d.Leg → ℝ) : Ramp g.clock I :=
  ⟨b.union, fun i => (b.atTurn (r i)).colors⟩

@[simp] lemma twin_slot : b.twin.slot = b.slot + 1 := rfl
@[simp] lemma twin_colors : b.twin.colors = b.colors := rfl
@[simp] lemma twin_center : b.twin.center = b.center := rfl
@[simp] lemma twin_star : b.twin.star = b.star := rfl

lemma sub_union : b.face ⊆ b.union := Finset.subset_union_left
lemma twin_sub_union : b.twin.face ⊆ b.union := Finset.subset_union_right
lemma union_nonempty : b.union.Nonempty := b.nonempty.mono b.sub_union
@[simp] lemma atTurn_union (r) : (b.atTurn r).union = b.union := rfl

lemma le_both {l : Filter I} : Ramp.LE l (b.ramp I) (b.both I) :=
  ⟨b.sub_union, .of_forall fun _ _ _ => rfl⟩

lemma twin_le_both {l : Filter I} : Ramp.LE l (b.twin.ramp I) (b.both I) :=
  ⟨b.twin_sub_union, .of_forall fun _ _ _ => rfl⟩

lemma le_bothSpin (r) : Ramp.LE u.f (b.spin u r).toRamp (b.bothSpin r) :=
  ⟨b.sub_union, .of_forall fun _ _ _ => rfl⟩

lemma twin_le_bothSpin (r) : Ramp.LE u.f (b.twin.spin u r).toRamp (b.bothSpin r) :=
  ⟨b.twin_sub_union, .of_forall fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
