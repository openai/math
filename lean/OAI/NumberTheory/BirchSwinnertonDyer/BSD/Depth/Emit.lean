module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Impl.Emit

/-!
# Operators emitted by decaying matrices

After rescaling entries have square-root decay; summing the individual
terms gives an operator with the same (base) weight as the matrix family.
This applies to static and entire coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

universe w

section

variable {C : Type*} [Category* C] [Preadditive C] [HasTower C] [Linear ℝ C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [IsTopCat C]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R] {S : WSys.{w} C R}
    [S.Law] [S.Towers] [WSys.LawLinear ℝ S]

namespace DecayWt

variable {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ}
    {u c w : I → ℝ} {r : I → R}

private lemma theorem_emit (h : DecayWt S u F p q c r w) :
    S.Good u r w (fun i => (F i).emit (p i) (q i)) ∧
    ∀ i, Emits (F i) (p i) (q i) ((F i).emit (p i) (q i)) ∧
      HasSum (fun a : (X i).ι × (Y i).ι => (X i).rProj (p i) a.1 ≫ F i a.2 a.1 ≫
        (Y i).rIn (q i) a.2) ((F i).emit (p i) (q i)) := by
  exact Impl.theorem_emit h

lemma emit (h : DecayWt S u F p q c r w) :
    S.Good u r w (fun i => (F i).emit (p i) (q i)) :=
  (theorem_emit h).1

lemma emits (h : DecayWt S u F p q c r w) (i : I) :
    Emits (F i) (p i) (q i) ((F i).emit (p i) (q i)) :=
  ((theorem_emit h).2 i).1

lemma emit_sum (h : DecayWt S u F p q c r w) (i : I) :
    HasSum (fun a : (X i).ι × (Y i).ι => (X i).rProj (p i) a.1 ≫ F i a.2 a.1 ≫
      (Y i).rIn (q i) a.2) ((F i).emit (p i) (q i)) :=
  ((theorem_emit h).2 i).2

end DecayWt

variable {X Y : DSeq C} {F : Mat X Y} {p : X.ι → ℝ} {q : Y.ι → ℝ}

lemma Decays.emits (h : Decays S F p q) :
    Emits F p q (F.emit p q) := by
  obtain ⟨_,_,h⟩ := h
  exact h.emits .unit

lemma Decays.emit_sum (h : Decays S F p q) :
    HasSum (fun a : X.ι × Y.ι => X.rProj p a.1 ≫ F a.2 a.1 ≫ Y.rIn q a.2)
      (F.emit p q) := by
  obtain ⟨_,_,h⟩ := h
  exact h.emit_sum .unit

end

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    [HasTower C] [TowerCost C] {X Y : DSeq (Formal C)} {F : Mat X Y}
    {p : X.ι → ℝ} {q : Y.ι → ℝ}

lemma Decays.isEntire_emit (h : EDecays F p q) : IsEntire (F.emit p q) := by
  obtain ⟨_,_,h⟩ := h
  exact h.emit.eweight.isEntire .unit

end

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
