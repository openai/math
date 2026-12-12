module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.CountableRequests
import OAI.NumberTheory.Transcendence.Arith.Place.Infinity

/-!
# Moving to larger rehearsal districts (cf. Tail.PacketField)

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds VolumeComparison PriceSelection Groups Grid Transport Filter Nonstandard

private lemma larger {I : Type} {L : Leaf I} (d e : PacketField L) :
    ∃ w : PacketField L, d.K ≤ w.K ∧ e.K ≤ w.K := by
  let K := d.K ⊔ e.K
  have step : d.K ≤ K := le_sup_left
  have : NumberField K := {}
  let i : OAI.NumberTheory.Transcendence.Arith.RootI K := ⟨⟨_,step d.ii⟩, Subtype.ext Complex.I_sq⟩
  have : NumberField.IsTotallyComplex K := ⟨i.isComplex⟩
  exact ⟨⟨K,d.le.trans step,step d.ii,step d.sqrt⟩,step,le_sup_right⟩

section
variable [M : World] [Arith M] (S : Scale)

def zones : Filter (PacketFields S) :=
  ⨅ d : PacketFields S, principal {e : PacketFields S | ☆(d.K ≤ e.K)}

lemma larger_event (d : PacketFields S) : ∀ᶠ e : PacketFields S in zones S, ☆(d.K ≤ e.K) :=
  mem_iInf_of_mem d (mem_principal_self _)

/-- PacketField and meeting hall. -/
abbrev LocalSample := Σ d : PacketFields S, InternalChoices S d

def sampleFilter : Filter (LocalSample S) :=
  (zones S).bind fun d => (costFilter d).map fun h => ⟨d,h⟩

lemma sampleFilter_mem (P : LocalSample S → Prop) :
    (∀ᶠ s in sampleFilter S, P s) ↔
      ∀ᶠ d in zones S, ∀ᶠ h in costFilter d, P ⟨d,h⟩ := Iff.rfl

end

lemma venues_neBot : ∀ᵂ M, ∀ S : Scale, S.Good → (sampleFilter S).NeBot := by
  eventually M =>
  intro S h
  have : Nonempty (PacketFields S) := by
    obtain ⟨d,_⟩ : ∃ d : PacketFields S, ☆(d.Covers ∅) := by transfer; exact PacketField.exists_covers ..
    exact ⟨d⟩
  have : (zones S).NeBot := by
    refine iInf_neBot_of_directed ?_ (fun d => principal_neBot_iff.mpr ⟨d,?_⟩)
    · intro d e
      obtain ⟨w,hw⟩ : ∃ w : PacketFields S, ☆(d.K ≤ w.K ∧ e.K ≤ w.K) := by
        transfer; exact larger d e
      refine ⟨w, principal_mono.mpr ?_, principal_mono.mpr ?_⟩ <;>
        simp only [Set.ofPred_subset_ofPred]
      · transfer [hw]; exact fun _ => hw.1.trans
      · transfer [hw]; exact fun _ => hw.2.trans
    · simp only [Set.mem_ofPred_eq]
      transfer; exact le_rfl
  have := ‡proper_box S h
  apply forall_mem_nonempty_iff_neBot.mp
  intro X hX
  obtain ⟨d,hd⟩ := ((sampleFilter_mem S (· ∈ X)).mp hX).exists
  obtain ⟨w,hw⟩ := hd.exists
  exact ⟨_,hw⟩

end OAI.AlgebraicGeometry.ZilberPink.Lengths
