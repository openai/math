module

public import OAI.NumberTheory.Langlands.LocalConditions
import OAI.NumberTheory.Langlands.FRep.TrivializedMap

/-!
# Functoriality and monotonicity of local conditions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

namespace BK

/-- Equivariance of the map from crystalline to de Rham periods;
the only period-ring input for monotonicity. -/
class Mono [PeriodRings] : Prop where
  map_smul {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BCris p) :
    algebraMap (BCris p) (BdR p) (g • x) = g • algebraMap (BCris p) (BdR p) x

def toNat : BK → ℕ
  | .strict => 0
  | .e => 1
  | .f => 2
  | .g => 3
  | .relaxed => 4

instance : LinearOrder BK :=
  LinearOrder.lift' toNat (by rintro (_|_|_|_|_) (_|_|_|_|_) <;> decide)

lemma strict_le (b) : strict ≤ b := by cases b <;> decide
lemma le_relaxed (b) : b ≤ relaxed := by cases b <;> decide

lemma dual_le_dual (a b : BK) : a.dual ≤ b.dual ↔ b ≤ a := by
  cases a <;> cases b <;> decide

lemma monotone_of {α : Type*} [Preorder α] {m : BK → α}
    (hs : ∀ b, m strict ≤ m b) (hr : ∀ b, m b ≤ m relaxed)
    (hef : m e ≤ m f) (hfg : m f ≤ m g) :
    Monotone m := by
  rintro (_|_|_|_|_) (_|_|_|_|_) h
  all_goals
    first
    | exact hs _
    | exact hr _
    | exact le_rfl
    | assumption
    | exact hef.trans hfg
    | contradiction

end BK

namespace FRep

open ArithmeticGeometry.Langlands

variable {E G : Type} [Field E] [Group G]
    [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalRing E]
    {X Y : FRep E G}

lemma Hom.pushH1_mem_unramH1 (f : X.Hom Y) {I} {c : X.H1} (hc : c ∈ X.unramH1 I) :
    f.pushH1 c ∈ Y.unramH1 I := by
  induction c using H1.inductionOn with
  | mk d =>
    rw [pushH1_mkH1, mkH1_mem_unramH1]
    obtain ⟨x, hx⟩ := (X.mkH1_mem_unramH1 _ _).mp hc
    exact ⟨f x, fun g hg => by rw [pushZ1_apply, hx g hg, map_sub, f.isIntertwining]⟩

lemma Hom.pushH1_mem_awayCondition (f : X.Hom Y) {I b} {c : X.H1}
    (hc : c ∈ X.awayCondition I b) : f.pushH1 c ∈ Y.awayCondition I b := by
  cases b with
  | e | strict => exact (congrArg f.pushH1 hc).trans (map_zero _)
  | f => exact f.pushH1_mem_unramH1 hc
  | g | relaxed => trivial

lemma awayCondition_mono (X : FRep E G) (I) : Monotone (X.awayCondition I) :=
  BK.monotone_of (fun _ => bot_le) (fun _ => le_top) bot_le le_top

variable [PeriodRings] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]

lemma Hom.pushH1_mem_pCondition (f : X.Hom Y) {i : G →* Gp p} {b} {c : X.H1}
    (hc : c ∈ X.pCondition i b) : f.pushH1 c ∈ Y.pCondition i b := by
  cases b with
  | strict => exact (congrArg f.pushH1 hc).trans (map_zero _)
  | relaxed => trivial
  | e | f | g => exact f.pushH1_mem_trivialized hc

lemma pCondition_e_le_f (X : FRep E G) (i : G →* Gp p) :
    X.pCondition i .e ≤ X.pCondition i .f :=
  trivialized_le (beSub p).val.toLinearMap (fun _ _ => rfl) rfl

lemma pCondition_mono [BK.Mono] (X : FRep E G) (i : G →* Gp p) :
    Monotone (X.pCondition i) := by
  refine BK.monotone_of (fun _ => bot_le) (fun _ => le_top) (X.pCondition_e_le_f i) ?_
  let e := IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)
  exact trivialized_le e.toLinearMap
    (fun g x => BK.Mono.map_smul (i g) x) (map_one e)

end FRep
end OAI.NumberTheory.Langlands
