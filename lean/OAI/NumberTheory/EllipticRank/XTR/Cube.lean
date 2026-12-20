module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.EllipticRank.XTR.Tape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA

namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Integrated excess square beyond r (sum of both signs). -/
def excess (X Y : V.Flag) (r : G.R) : G.R :=
  X.tail Y (-r) ^ 2 + Y.tail X (-r) ^ 2
@[legal] theorem legal_excess : Legal (@excess G κ C) := by unfold excess; legal

end HX.Obj.Flag

namespace XTR

/-- Rectangles toggling disjoint blocks; cyclic order. -/
def Rect {U : Obj.{0}} (a b c d : HFinset U) : Prop :=
  ∀ i : U,
    ((i ∈ a ↔ i ∈ b) ∧ (i ∈ c ↔ i ∈ d)) ∨
    ((i ∈ a ↔ i ∈ d) ∧ (i ∈ c ↔ i ∈ b))

variable {U : Obj.{0}} [HFinite U]

@[simp] theorem mem_oppSet {i : U} {a : HFinset U} : i ∈ oppSet a ↔ i ∉ a := by
  unfold oppSet
  standardize; simp

@[simp] theorem oppSet_oppSet (a : HFinset U) : oppSet (oppSet a) = a := HFinset.ext (by simp)

theorem rect_oppSet (a b : HFinset U) : Rect a b (oppSet a) (oppSet b) := by
  intro i; simp; tauto

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {I : Obj.{0}} [HFinite I] [Nonempty I]

/-- Ensemble quad flatness at tier T with mass normalized against the number m. -/
def Flat (T : Scale) (m : G.R) {W : I → C.Obj}
    (X : ∀ (_ : HFinset U) (i : I), (W i).Flag) : Prop :=
  ∀ ⦃a b c d⦄, Rect a b c d →
    T.Tiny (ravg (fun i => (X a i).quadGap (X b i) (X c i) (X d i)) / m).val

end XTR
end OAI.NumberTheory.RankCircuits
