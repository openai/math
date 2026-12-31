module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.EntropyPull
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # World on repeated labels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K L : LabelKit} {V : Type} {G H : Geo L}

/-- Specialization on the repetitions. -/
def Solar.pull (R : Solar G H) (F : KitFun K L) : Solar (G.pull F) (H.pull F) where
  app x := R (repeated x)
  norm x := R.norm (repeated x)
  dist_le x y := R.dist_le (repeated x) (repeated y)
  map_push e x := R.map_push (F.gate e) (repeated x)
  map_tens x y := by rw [repeated_tens, R.map_push, R.map_tens]; rfl
  map_warm x t := R.map_warm (repeated x) t

/-- The world pulled along repetitions. -/
@[instance_reducible] def World.pull (W : World L V) (F : KitFun K L) : World K V where
  gen := W.gen.pull F
  loc v := (W.loc v).pull F
  sun v := (W.sun v).pull F
  wt := W.wt
  height x := W.height (repeated x)

variable {W : World L V} {F : KitFun K L}

instance [WorldLaw W] : WorldLaw (W.pull F) where
  cone := inferInstanceAs (IsCone (W.gen.pull F))
  wt_nonneg := WorldLaw.wt_nonneg (W := W)
  height_nonneg x := WorldLaw.height_nonneg (W := W) (repeated x)
  height_zero A := WorldLaw.height_zero (W := W) (F A)
  height_lsc A := WorldLaw.height_lsc (W := W) (F A)
  height_hom x _ hc := WorldLaw.height_hom (W := W) (repeated x) hc
  height_push e x := WorldLaw.height_push (W := W) (F.gate e) (repeated x)
  height_tens {A B} x y := by
    change W.height (push (F.mul A B) (repeated x ⊗ₑ repeated y)) = _
    rw [WorldLaw.height_push, WorldLaw.height_tens]
    rfl
  height_warm x t := WorldLaw.height_warm (W := W) (repeated x) t
  convex A := WorldLaw.convex (W := W) (F A)

variable {A : Lab K}

@[simp]
lemma height_pull (x : State (W.pull F).gen A) :
    (W.pull F).height x = W.height (repeated x) := rfl

lemma localCost_pull (s : Finset V) (z : ∀ v, State ((W.pull F).loc v) A)
    (x : State (W.pull F).gen A) :
    (W.pull F).localCost s z x = W.localCost s (fun v => repeated (z v)) (repeated x) :=
  rfl

/-- Replication at a reference site. -/
def repeatedAt (p : RefSite V) :
    State ((W.pull F).geo p) A → State (W.geo p) (F A) :=
  match p with
  | .gen | .loc _ => repeated

lemma sunAt_pull_J (p : RefSite V) (x : State (W.pull F).gen A)
    (z : State ((W.pull F).geo p) A) :
    ((W.pull F).sunAt p).J x z = (W.sunAt p).J (repeated x) (repeatedAt p z) := by
  cases p <;> rfl

lemma cost_pull (S : RefSpec V) (z : (W.pull F).Refs S A)
    (x : State (W.pull F).gen A) :
    (W.pull F).cost S z x =
      W.cost S (fun i => repeatedAt _ (z i)) (repeated x) := by
  unfold World.cost augCost lossSum
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (S.w i * ·) (sunAt_pull_J _ _ _)

lemma repeated_minimizer (S : RefSpec V) (z : (W.pull F).Refs S A) :
    repeated ((W.pull F).minimizer S z) =
      W.minimizer S (fun i => repeatedAt _ (z i)) := by
  exact congrArg hn (funext (cost_pull S z))

end OAI.NumberTheory.Langlands.EN
