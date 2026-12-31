module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Blueprint
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.TinyQuote

/-!
# Full quota implies translucence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter PIT Supply Cuisine Tide Anchor Origin

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

variable {U : UFrame I} {L : Lamps M} {T : Theme I}
variable {o : Origin l a} {t : Stereo.Twin} {σ : Strait t}

theorem Blueprint.translucent {b : Blueprint l}
    (h : b.Good o σ) {m : T.Records}
    {P : StripPair l U L} {r : Recipe U L (Plaque S)}
    (base : P.BaseAt o σ m r) {fee}
    (good : Recipe.Good (m.station U t.face) r σ.Wide fee)
    (quota : ∀ d : ℝ, 0 < d → b.Quota o σ m fee P d) :
    Translucent o m σ P.x P.y r := by
  intro x A y B _ _ _ _ _ _ _ _ c hx hy sa sb sc
  have wide : σ.Wide (x+y) :=
    ⟨sc.white, hx.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (hy.1.nonneg _))),
      hy.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_left (hx.1.nonneg _)))⟩
  have earn := good.earns wide sc
  have showBase := base hx hy sa sb sc
  intro Ω X Y xe ye
  constructor
  · rintro _ ⟨f,g,i,rfl⟩
    exact showBase Ω f g i _ _ (xe f i.left) (ye g i.right)
  intro z hz
  refine earn.le_of_tiny_quote fun ε he => ?_
  filter_upwards [h hx hy he] with Ω' hk le
  obtain ⟨D,offer,d,pos,ap⟩ := hk
  have cost := quota d pos hx hy sa sb sc ap le_rfl X Y xe ye
  rw [mul_assoc] at cost
  refine ⟨_, ?_, ?_, cost⟩
  · exact Finset.le_inf fun i hi => hz ⟨i.1,i.2,(offer i hi).mono le,rfl⟩
  · exact Finset.le_inf fun i hi => showBase Ω' _ _ (offer i hi) _ _
      (xe _ (offer i hi).left) (ye _ (offer i hi).right)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
