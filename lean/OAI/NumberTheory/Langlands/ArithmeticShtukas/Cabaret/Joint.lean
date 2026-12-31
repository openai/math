module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted

/-!
Binary anchor redemption pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}]

variable {Fdy : Foundry B S} {shop : Fdy.Shop}

abbrev Cutwork (K : Career shop U W) (M : Meeting S W) (wide : PIT.Qty → Prop) :=
  ∀ t, K.Covers wide t → ∀ Ω, ∃ p, K.Reads M t Ω p ∧
    ∀ᶠ i in U.f, Slot.Tatted ((K.note M.b.x M.b.z t i).unload S (W i) (p i))

abbrev Joint (K : Career shop U W) (M N : Meeting S W)
    (wide : PIT.Qty → Prop) (μ ν : PIT.Qty → ℝ) :=
  K.Audited M wide μ ∧ K.Audited N wide ν ∧ K.Coupled M N wide ∧
    Cutwork K M wide ∧ Cutwork K N wide

abbrev dye (S : FieldSetup F) (W : I → WireSys B.N) (s : I → Shipment) : Policy S W s :=
  fun i z => Slot.Tatted ((s i).unload S (W i) z)


variable {b : Pins} {p q : Program S W J b} {K : Career shop U W}
    {wide : PIT.Qty → Prop} {μ ν : PIT.Qty → ℝ}

lemma joint
    (hp : K.Audited p.meeting wide μ)
    (hq : K.Audited q.meeting wide ν)
    (h : ∀ t, K.Covers wide t →
      Share U (dye S W (K.note p.meeting.b.x p.meeting.b.z t)) (K.diary p.meeting t) (K.diary q.meeting t)) :
    Joint K p.meeting q.meeting wide μ ν := by
  refine ⟨hp,hq,fun t w Ω => ?_,fun t w Ω => ?_,fun t w Ω => ?_⟩
  · obtain ⟨x,-,a,b⟩ := h t w Ω
    exact ⟨x,a,b⟩
  · obtain ⟨x,c,a,-⟩ := h t w Ω
    exact ⟨x,a,c⟩
  · obtain ⟨x,c,-,b⟩ := h t w Ω
    exact ⟨x,b,c⟩


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
