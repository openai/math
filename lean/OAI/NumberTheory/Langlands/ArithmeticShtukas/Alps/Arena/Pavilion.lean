module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Oars.Manning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Port

/-! Tent and sponsorship criterion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena


variable [AddCommGroup D]

abbrev Trail.Control (k : a.Trail) :=
  Port (a.edict a.beta) a.office k.dose (a.rd.storage a.v a.j.L)
    ((x.pose a.v k.policy).reel a.j U a.rd)

variable [VelocityKit.{0}]

structure Pavilion (a : Arena x t s U f D ι) : Prop where
  ground : a.Ground
  adj : a.old.st.Adjusted
  pad : 0 ≤ a.old.st.pad
  valid : a.old.head.Valid a.old.st.F
  roof : a.office.Roof (a.edict a.beta) a.sleeve
  writes : HarborWrites (a.edict a.beta) a.office
  oars (k : a.Trail) : k.Oars
  control (k : a.Trail) : k.Control

namespace Pavilion
variable (pav : a.Pavilion)
include pav

theorem tent : a.vase.Tent a.rd a.v a.H a.beta := by
  refine ⟨pav.roof, ?_⟩
  refine pav.ground.covers ?_
  intro k
  have h := Port.checks (pav.control k) pav.roof pav.writes.laws pav.adj pav.pad pav.valid (pav.oars k).orders
  exact h

theorem sponsor : a.Sponsor where
  tent := pav.tent
  backs h e σ := by
    obtain ⟨k,rfl,rfl⟩ := pav.ground.has e σ
    obtain ⟨_,m,r⟩ := h k
    exact (pav.oars k).earns m ((pav.oars k).approves.motion _ _ r)
  backsEndorsed h e σ := by
    obtain ⟨k,rfl,rfl⟩ := pav.ground.has e σ
    obtain ⟨_,m,r⟩ := h k
    exact (pav.oars k).earns m r
  late ok d w h := by
    have u := pav.writes.late _ _ _ ok d w
    refine pav.tent.late ok u ?_
    intro e σ
    obtain ⟨k,rfl,rfl⟩ := pav.ground.has e σ
    obtain ⟨_,m,c,r⟩ := h k
    exact Port.late (pav.control k) pav.roof pav.adj ok ((pav.oars k).cures m c r) u

end Pavilion
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
