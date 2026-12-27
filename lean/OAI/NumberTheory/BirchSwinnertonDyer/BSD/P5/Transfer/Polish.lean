module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Covered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic

/-!
# The ribbon families on which to prove the square estimates

Skinny; critical and above nominal; negligible allowance loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 BSD.Bound

variable {I J : Type} {C : Context} {u t : I → ℝ} {X : I → Ribbon}

structure Polished (C : Context) (t u : I → ℝ) (X : I → Ribbon) : Prop
    extends Ribbon.Skinny C u X where
  critical (i) : (X i).Critical
  loss : ∃ δ, Flat t δ ∧ (∀ i, 0 ≤ δ i) ∧
    ∀ i, (X i).Funds (fun _ => δ i) (fun _ => δ i)
  over (i j) : C.R.ref ≤ (X i).base j
  nominal (i j) : j ∉ (X i).leaves → (X i).base j = C.R.ref
  unit (i) : (X i).scale = 1

lemma Polished.comp (p : Polished C t u X) (e : J → I) : Polished C (t ∘ e) (u ∘ e) (X ∘ e) :=
  let ⟨_,h,n,f⟩ := p.loss
  ⟨p.toSkinny.comp e,fun _ => p.critical _,⟨_,h.comp e,fun _ => n _,fun _ => f _⟩,
   fun _ => p.over _,fun _ => p.nominal _,fun _ => p.unit _⟩

lemma Polished.mono (p : Polished C t u X) {v} (e : Lin v u) : Polished C t v X :=
  { p with toSkinny := p.toSkinny.mono e }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
