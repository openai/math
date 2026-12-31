module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Simulcast
import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-!
# Voting from passive wire kernels

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair
open PIT Cuisine Tide Supply Anchor
open UV Origin

variable {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
variable {l : S.Scope q} {a : S.QuakeShape} {o : Origin l a} {B : Blueprint l}
variable {t : Stereo.Twin} {σ : Strait t} {Ω : Plaque S}

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {U : UFrame I} {L : Lamps M}

/-- Invariance under endomorphism tapes. -/
def Untorn {A : Batch M.N} (V : Sb (meal U L A)) : Prop :=
  ∀ f : Tape M A A, (mealMap U L f).push V ≤ V

def Unfrayed (o : Origin l a) (s : Station I) (w : Qty → Prop)
    (r : Fleet l s.U L) : Prop :=
  ∀ {x A}, w x → UnitSwell M s x A →
    ∀ f, o.Valid f → Untorn (cut r x A f)

lemma unfrayed {s : Station I} {w : Qty → Prop} {r : Fleet l s.U L}
    (h : ∀ f, o.Valid f → ∃ fee, Recipe.Good s (r f) w fee) :
    Unfrayed o s w r := by
  rintro x A wide ⟨_,_,sx⟩ f valid t
  obtain ⟨_,g⟩ := h f valid
  exact g.sends wide sx wide sx le_rfl (Filter.Eventually.of_forall fun _ => le_rfl) t _

variable {H : Ac.{0}} [Abel H] [Measured H] {X : H} {A : Batch M.N}

def Draws (φ : Shade X (meal U L A)) : Prop :=
  ∀ V, Untorn V → ∃ D, φ.sub D = V

lemma Draws.vote {φ : Shade X (meal U L A)} (d : Draws φ)
    {r : Fleet l U L} {x}
    (h : ∀ f, o.Valid f → Untorn (cut r x A f)) :
    Nonempty (Vote o x r φ) := by
  have ex (f : Pose l) : ∃ D, o.Valid f → φ.sub D = cut r x A f := by
    by_cases hv : o.Valid f
    · obtain ⟨D,e⟩ := d _ (h f hv)
      exact ⟨D, fun _ => e⟩
    · exact ⟨⊥,fun k => (hv k).elim⟩
  choose V e using ex
  have rep (f) : ∃ D, ballot U L A D = φ.sub (V f) :=
    (plank U L).totalSub_surjective (glow L A) _
  choose D rep using rep
  exact ⟨V,D,e _,fun f => (rep f).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
