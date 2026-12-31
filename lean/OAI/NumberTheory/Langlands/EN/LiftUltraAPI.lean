module

public import OAI.NumberTheory.Langlands.EN.Lift.Mixes
public import OAI.NumberTheory.Langlands.LMS.Height.Rect
public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.EN.UltraWorld

/-!
# Gaussian lifts through entropy ultralimits

Interface. Gives a Lift again, and preserves
Mixes, the rectangle property, and (on tight states) joint Jensen tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Filter Rack

variable {V : Type} {K : LabelKit}

structure LiftPack (W : World K V) (n : V → ℝ) where
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  S : LMS.Stage C n
  rect : S.ht.Rect
  reg : SGFun K.groupoid (Row.core C)
  L : Lift W S reg
  mixes : L.Mixes

attribute [instance] LiftPack.tensor LiftPack.rows

variable {I : Type} {F : LabelFamily I} {E : LabLens F K} {s : ULScale I} {n : V → ℝ}
    {Ws : (i : I) → World (F.K i) V} {W : World K V}

structure LiftPack.JointUL (D : WorldUL E s Ws W)
    (ps : ∀ i, LiftPack (Ws i) n) (p : LiftPack W n) : Prop where
  joint (t : RefSite V) {Ω : Type} [Finite Ω] {J : JensenTest Ω}
      {gs : ∀ i, Gens ((ps i).S.sys t) Ω}
      (hg : ∀ᶠ i in F.U.f, Joint J _ (gs i)) :
    ∃ g, Joint J (p.S.sys t) g ∧
      ∀ {A} (x : Ω → State (W.geo t) A)
        (xs : ∀ i, Ω → State ((Ws i).geo t) (E.seq A i)),
        (∀ a, (D.geo t).Rep (fun i => xs i a) (x a)) →
        (∀ a, (p.L.geo t).Tight (x a)) →
        (∀ᶠ i in F.U.f, (fun a => ((ps i).L.geo t).map (xs i a)) ∈ gs i _) →
        (fun a => (p.L.geo t).map (x a)) ∈ g _

class LiftUltraAPI : Prop where
  lift {V I : Type} {F : LabelFamily I} {K} {E : LabLens F K} {s} {n : V → ℝ} {Ws W}
      (D : WorldUL E s Ws W) [F.U.CI]
      [∀ i, WorldLaw (Ws i)] [WorldLaw W] (ps : ∀ i, LiftPack (Ws i) n) :
    ∃ p : LiftPack W n, LiftPack.JointUL D ps p

alias WorldUL.lift := LiftUltraAPI.lift

end OAI.NumberTheory.Langlands.EN
