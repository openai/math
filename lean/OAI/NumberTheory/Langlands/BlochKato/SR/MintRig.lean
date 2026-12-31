module

public import OAI.NumberTheory.Langlands.BlochKato.SR.FleetBind
public import OAI.NumberTheory.Langlands.BlochKato.SR.Relay
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryMetric

/-! # MintRig: mints recovering a deck -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter _root_.MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure MintRig (R : Spectrum ι) (D : Deck) where
  I : Type
  U : UFrame I
  [ci : U.CI]
  Ω : I → Type
  [meas : ∀ i, MeasurableSpace (Ω i)]
  μ : ∀ i, Measure (Ω i)
  lab : ∀ i, Ω i → R.Time
  B : ∀ i, Mint R.M (μ i) (lab i)
  law i : (B i).Law
  path : UltraRealization U D.X (fun i => (B i).X)
  units i : path.scale i = 1
  grades : ∃ ch cv, path.RecoversPair D.d (fun i => (B i).d) ch cv
  intercept : Lower U.f (fun i => (B i).χ) 0

attribute [instance] MintRig.ci MintRig.meas

variable {R : Spectrum ι} {D : Deck}

def MintRig.relay (A : MintRig R D) : Relay R D where
  I := A.I
  U := A.U.f
  Ω := A.Ω
  μ := A.μ
  lab := A.lab
  B := A.B
  law := A.law
  Here := A.path.Realizes
  sep hx hy := by simpa only [A.units, one_mul] using hx.tendsto_dist hy
  rep := A.path.rep
  here := A.path.realizes_rep

structure Armada (L : Layer R D) where
  h : L.Uses Device.Ripe
  F (i) : Fleet R.M (L.s i).μ (L.s i).label (L.s i).X
  sails i : (L.s i).Sails (F i)

variable {L : Layer R D}

theorem Layer.Uses.armada (h : L.Uses Device.Ripe) : Nonempty (Armada L) := by
  choose F hs using h.good
  exact ⟨⟨h,F,hs⟩⟩

namespace Armada

variable (A : Armada L)

abbrev I := (i : L.I) × (A.F i).I
abbrev U : UFrame A.I := L.U.bind (fun i => (A.F i).U)

def rig : MintRig R D where
  I := A.I
  U := A.U
  ci := by let := A.h.ci; infer_instance
  Ω p := (L.s p.1).Ω
  μ p := (L.s p.1).μ
  lab p := (L.s p.1).label
  B p := (A.F p.1).B p.2
  law p := (A.sails p.1).ready.law p.2
  path := (L.realization A.h.iso).bind fun i => (A.F i).path
  units := by
    rintro ⟨i,j⟩
    change (L.s i).scale * (A.F i).path.scale j = 1
    rw [(A.sails i).ready.scale, mul_inv_cancel₀ (L.s i).scale_pos.ne']
  grades := by
    obtain ⟨ch,cv,h⟩ := A.h.recover
    choose dh dv hd using fun i => (A.sails i).ready.grades
    exact ⟨_, _, h.bind (dh := dh) (dv := dv) (.of_forall hd)⟩
  intercept := A.h.baseline.bind (.of_forall fun i => (A.sails i).ready.intercept)

abbrev relay := A.rig.relay

end Armada
end OAI.NumberTheory.Langlands.BlochKato.SR
