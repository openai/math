module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Micron

/-!
Reel composition for microscopic checks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter
namespace Micron

variable {I J K : Type} {U : UFrame I} {V : UFrame J} {X : UFrame K}
variable {P Q R : Script} {b : U.Branch V} {c : V.Branch X}

def Pullable (r : Micron) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {F a}
    (b : U.Branch V), r.fast U F a → r.fast V F (a ∘ b.base)

/-- Reel composition through a branch, ignoring the frame association
of the second and third cables. -/
def ReelSplice (b : U.Branch V) (f : TimesCable b P Q)
    (g : (Q.theme J).Cable (R.theme K)) (h : (P.theme I).Cable (R.theme K)) : Prop :=
  ∀ᶠ i in U.f, ∀ w x y z,
    (f.line i).rel w x y →
    (∀ᶠ j in (b.over i).f, (g.line j).rel w (y j) z) →
    (h.line i).rel w x z

lemma ReelSplice.link
    {f : TimesCable b P Q} {g : TimesCable c Q R} {h : TimesCable (b.trans c) P R}
    {a m n o}
    (k : ReelSplice b f g h) (l : Link b f a m n) (l' : Link c g (a ∘ b.base) n o) :
    Link (b.trans c) h a m o := by
  filter_upwards [k, l, b.eventually_iff.mp l'] with i ki li li' w hw
  refine ki _ _ _ _ (li _ hw) ?_
  filter_upwards [li', b.back i] with j lj hj
  exact lj _ (by simpa [hj])


lemma liftBranch {r : TimesCable b P Q}
    (h : r.Works b) (a : I → Sigils) (m : (P.theme I).Records) :
    ∃ n, Link b r a m n := by
  classical
  let y (i w) := Classical.epsilon ((r.line i).rel w (m.plan i w))
  let n : (Q.theme J).Records :=
    fun j => { (default : Q.Record) with plan := fun w => y (b.base j) w j }
  refine ⟨n, Eventually.mono h ?_⟩
  intro i hi w _
  have hy : (r.line i).rel w (m.plan i w) (y i w) :=
    Classical.epsilon_spec (hi.lifts ..)
  refine hi.congr ?_ hy
  filter_upwards [b.back i] with j hj
  change _ = y (b.base j) w j
  rw [hj]

end Micron
end OAI.NumberTheory.Langlands.ArithmeticShtukas
