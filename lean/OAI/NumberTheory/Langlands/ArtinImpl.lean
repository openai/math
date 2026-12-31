module

public import OAI.NumberTheory.Langlands.ArtinLine
public import OAI.NumberTheory.Langlands.ArtinInduction
public import OAI.NumberTheory.Langlands.Param.GalBrauer
public import OAI.NumberTheory.Langlands.GlobalTateAPI
import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra
import OAI.NumberTheory.Langlands.EulerData.IsInduction.Induction
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Artin completion via Hecke (with Hecke twist)

Apply Brauer induction on the finite-image representation, with the
unitary idelic character carried along and pulled by norm.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Langlands

@[expose] public def HasPulls : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : F →+* E) {χ : HeckeChar F}, χ.IsUnitary →
    ∃ η, ArtinPull χ f η ∧ η.IsUnitary

variable {F : Type} [Field F] [NumberField F]

namespace EulerData

structure Works (D : EulerData F) : Prop where
  cont : D.HasContinuation
  order : D.completed.QuotOrderOne
  fe : ∃ ε, D.HasFE ε

lemma Works.one : Works (1 : EulerData F) :=
  ⟨hasContinuation_one, by rw [completed_one]; exact MerUnits.quotOrderOne_one,
    1,hasFE_one⟩

lemma works_mul {A B : EulerData F} (hb : B.Works) : (A*B).Works ↔ A.Works := by
  constructor
  · intro hab
    have hc := hab.cont.of_mul hb.cont
    obtain ⟨_,e⟩ := hab.fe
    obtain ⟨_,e'⟩ := hb.fe
    refine ⟨hc, ?_, _, e.of_mul e' hab.cont hb.cont⟩
    simpa [hc.completed_mul hb.cont] using hab.order.div hb.order
  · intro ha
    obtain ⟨_,e⟩ := ha.fe
    obtain ⟨_,e'⟩ := hb.fe
    refine ⟨ha.cont.mul hb.cont, ?_, _, e.mul e' ha.cont hb.cont⟩
    rw [ha.cont.completed_mul hb.cont]
    exact ha.order.mul hb.order

lemma IsInduction.works {E : Type} [Field E] [NumberField E]
    {f : F →+* E} {A : EulerData F} {B : EulerData E}
    (h : A.IsInduction f B) (ha : A.Tempered) (hb : B.Works) : A.Works where
  cont := h.hasContinuation ha.growth hb.cont
  order := by rw [h.completed_eq ha.growth hb.cont]; exact hb.order
  fe := hb.fe.imp fun _ ↦ (h.hasFE_iff ha.growth hb.cont _).mpr

end EulerData

variable [LocalReciprocity] [GlobalReciprocity] [LocalRamificationLaw]
  [ParamFamily.EulerTheory] [ParamFamily.InductionTheory] [LocalWeil.IndFiniteAPI]
  [Param.FiniteBrauer.{0}] [GlobalTate]

lemma artinWorks (H : HasPulls) {χ : HeckeChar F} (hχ : χ.IsUnitary) :
    ∀ P, (artinEuler P χ).Works := by
  refine Param.galBrauer _ ?_ ?_ ?_
  · rw [artinEuler_zero]; exact .one
  · intro A B hb
    rw [artinEuler_add,EulerData.works_mul hb]
  intro E _ _ f ψ
  obtain ⟨η,h,hη⟩ := H f.base hχ
  refine (ArtinPull.euler f h _).works (artinEuler_tempered _ _ hχ) ?_
  obtain ⟨ξ,hξ,e⟩ := artinEuler_of_dim_one (Param.dim_lineUnit ψ) hη
  rw [e]
  exact ⟨GlobalTate.continuation _, GlobalTate.quotOrderOne _, _, GlobalTate.hasFE hξ⟩

public theorem ArtinTheory.of_pulls (H : HasPulls) : ArtinTheory where
  artinEuler_one χ := artinEuler_one' χ
  artinLaws P χ := {
    roots := artinEuler_roots P χ
    card_roots_le :=
      ParamFamily.eulerLaws.card_roots_le (artinFamily_compatibleDim P χ)
    arch_real := artinEuler_arch_real P χ
    arch_complex := artinEuler_arch_complex P χ
    artin := artinFamily_artin P χ
    conductor := artinEuler_conductor P χ
    almostUnramified := artinFamily_almostUnramified P χ
    eventually_inv := eventually_artinInv P χ
    eventually_exponent := eventually_artinExponent P χ
    unitary := artinFamily_unitary P χ
    tempered := artinEuler_tempered P χ
    continuation h := (artinWorks H h P).cont
    quotOrderOne h := (artinWorks H h P).order
    hasFE h := (artinWorks H h P).fe
  }

end OAI.NumberTheory.Langlands
