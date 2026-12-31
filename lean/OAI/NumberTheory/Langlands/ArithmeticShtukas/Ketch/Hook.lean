module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
# Hook for knot comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J}
variable {U : UFrame I} {V : UFrame J}

variable {x : Deck E S U} {y : Deck E T V} {b : U.Branch V}

namespace Helix

variable [Serre.Available.{0}] (k : Helix x b y)
  (σ : Seal.Mode) (F : Supply.Face)

structure GoodHook (f : (x.venue σ F).C ⟶ (y.venue σ F).C) : Prop where
  pulls : k.Pulls σ F f
  pass : (x.venue σ F).Passport (y.venue σ F) (.id _) 1 f

def hook : (x.venue σ F).C ⟶ (y.venue σ F).C :=
  Classical.epsilon (k.GoodHook σ F)

def Hooked : Prop := k.GoodHook σ F (k.hook σ F)

variable {k σ F}

lemma GoodHook.hooked {f} (h : k.GoodHook σ F f) : k.Hooked σ F :=
  Classical.epsilon_spec ⟨_, h⟩

end Helix

/-- Identity junction on a family, for a helix over the identity branch. -/
def fixedTwist (S : I → WireSys K) (i : I) : (S i).Junction S where
  rel p y := p = y i

open Filter

lemma fixedTwist_valid (S : I → WireSys K) (i : I) :
    (fixedTwist S i).Valid ((UFrame.Branch.id U).over i) := by
  classical
  have pt (f : I → ℝ) : Tendsto f ((UFrame.Branch.id U).over i).f (nhds (f i)) :=
    fun s h => show f i ∈ s from mem_of_mem_nhds h
  refine {
    lifts := ?_
    top := rfl
    bot := rfl
    sup := fun h k => congrArg₂ (· ⊔ ·) h k
    inf := fun h k => congrArg₂ (· ⊓ ·) h k
    map := fun f _ _ h => congrArg ((S i).map f) h
    pre := fun f _ _ h => congrArg ((S i).pre f) h
    cyl := fun Y _ _ _ h => congrArg ((S i).ten.cyl Y) h
    rank := ?_
    close := ?_
  }
  · intro X p
    exact ⟨Function.update (fun _ => ⊥) i p, by simp [fixedTwist]⟩
  · rintro X p x (h : p = x i)
    subst p
    exact pt _
  · intro X p x y h e
    exact Eq.trans h (dist_eq_zero.mp (tendsto_nhds_unique (pt _) e))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
