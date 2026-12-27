module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.TowerFill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx

/-!
# Completeness for depth filtrations
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject BSD.SharedCat
namespace BSD.P4.Wide

attribute [local instance] countableLimits

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [AB5OfSize.{0,0} C] [Replete C] [CountableAB4Star C]

lemma Band.fill_depth (X : Band C) {d : ℕ → ℝ}
    (hd : Monotone d) (h : ∀ x, ∃ n, x ≤ d n) :
    Fill (fun n => X.depth (d n)) :=
  Fill.of_image (T := X.localTower hd) (fun n => X.jetι (d n))
    (fun n => X.jetInc_ι (hd (Nat.le_succ n)))
    (X.contractible_localTower hd h) 0
    (fun n _ => inferInstanceAs (Mono (X.jetι (d n))))

variable {V : Type} (X : Wide V C) {S : Set V} {d : ℕ → S → ℝ}

lemma fill_tailStage (hd : Monotone d) (h : ∀ v x, ∃ n, x ≤ d n v) :
    Fill (fun n => X.tailStage S (d n)) :=
  Fill.of_image (T := X.tailsTower hd) (fun n => X.tailsIn S (d n))
    (fun n => X.tailsInc_in (hd (Nat.le_succ n)))
    (X.contractible_tailsTower hd h) 0
    (fun n _ => inferInstanceAs (Mono (X.tailsIn S (d n))))

variable [SubobjectComplete C]

omit [AB5OfSize.{0,0} C] in
lemma fill_stage_of_mono (hd : Monotone d) (h : ∀ v x, ∃ n, x ≤ d n v)
    (n : ℕ) (m : Mono (X.tailsY S (d n))) :
    Fill (fun i => X.stage S (d i)) :=
  Fill.of_image (T := X.tailsTower hd) (fun i => X.tailsY S (d i))
    (fun i => X.tailsInc_Y (hd (Nat.le_succ i)))
    (X.contractible_tailsTower hd h) n
    (fun _ hi => X.mono_tailsY_of_le (hd hi) m)

lemma fill_stage [Finite S] [Nonempty S]
    (hd : Monotone d) (h : ∀ v x, ∃ n, x ≤ d n v) :
    Fill (fun n => X.stage S (d n)) :=
  let ⟨n,m⟩ := X.exists_mono_tailsY_seq hd h
  X.fill_stage_of_mono hd h n m

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
