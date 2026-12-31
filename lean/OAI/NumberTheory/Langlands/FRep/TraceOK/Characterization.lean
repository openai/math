module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
import OAI.NumberTheory.Langlands.FRep.WeightBlock
import OAI.NumberTheory.Langlands.FRep.OK

/-!
# Moduli characterize the weight decomposition

For trace members, equality to the canonical family as soon as a jointly spanning family has the required moduli.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X : FRep (QpBar p) (AbsGal F)}

theorem TraceOK.eq_weightSub (h : X.TraceOK) (S : ℕ → X.Subrep)
    (span : (⨆ w, S w) = ⊤)
    (moduli : ∀ (w : ℕ) (v : FinPlace F), X.BigGood v → (X.sub (S w)).WeightAt v w) :
    S = X.weightSub := by
  have wt (i : ℕ) : (X.sub (S i)).GoodWeight i := h.eventually_bigGood.mono (moduli i)
  funext w
  refine le_antisymm (le_weightSub (wt w)) ?_
  obtain ⟨r,hr⟩ := h.semisimple.exists_leftInverse _ (X.subtype_injective (X.weightSub w))
  let f := (X.subtype (X.weightSub w)).comp r
  have id (x : X) (hx : x ∈ X.weightSub w) : f x = x :=
    congrArg (X.subtype _) (hr ⟨x,hx⟩)
  have z : ⊤ ≤ ((X.mkQ (S w)).comp f).ker := by
    rw [← span]
    refine iSup_le fun i x hx => (X.mkQ_eq_zero _).mpr ?_
    change f x ∈ S w
    rcases eq_or_ne i w with rfl|ne
    · rwa [id x (le_weightSub (wt i) hx)]
    have hz : r x = 0 := DFunLike.congr_fun
      ((wt i).hom_zero (X.weightBlock_good w) (by exact_mod_cast ne)
        (r.comp (X.subtype (S i)))) ⟨x,hx⟩
    have hu : f x = 0 := congrArg (X.subtype _) hz
    rw [hu]; exact (S w).zero_mem
  intro x hx
  rw [← id x hx]
  exact (X.mkQ_eq_zero _).mp (z (by trivial))

end OAI.NumberTheory.Langlands.FRep
