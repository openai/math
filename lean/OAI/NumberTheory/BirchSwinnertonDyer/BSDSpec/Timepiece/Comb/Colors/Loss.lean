module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Choose


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

universe v u

/-- The mask loss bound on a phase, in the tuned-approved case or the transitive case. -/
theorem Colors.precise {C : Type u} [Category.{v} C] [Abelian C]
    [Length C] [Length.Complete C]
    {X : C} {I : Type} {p : Nat.Primes}
    {G : Grid (End X)} {W : Weft G} {F : G.Frame I} {B : ℝ}
    (K : Colors p W F B)
    (hk : ((p : ℕ) : End X) = 0) (large : Fin ((p : ℕ) + 1) ↪ I)
    (e : Bool ↪ I) (q : Phase p)
    (seek : (Nonempty (Tuning p W) ∧ Approves p W (F.along e) q) ∨ W.TransitiveAt p q)
    {r : ℝ} (hr : 0 < r) (he : phase p r = q) :
    Loss (F.along e) (K.paint e r).mask (B * (r / (p : ℝ))) := by
  exact Girth.precise K hk large e q seek hr he

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
