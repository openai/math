module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Slide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Stay

/-!
# Single recut step
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

abbrev Step (d : Index g K) (l r k) :=
  let v : Visit g K := ⟨d.1,l,r⟩
  let w : Visit g K := ⟨d.1,k,k⟩
  v.OK → w.OK → ∃ δ, ∀ X s,
    (∀ a ∈ s, v.Fits (X a)) → (∀ a ∈ s, w.Fits (X a)) →
      t.Slide d l r k k X s δ

variable {t} {v : Vista g K} {d : Donor K} {l r k : Fold g.d.Leg} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

omit [GenericKit.{0}] [VelocityKit.{0}] in
private theorem entry (h : (County.absolute (v.wall d l r)).Eligible U x) :
    (Visit.mk (g := g) d l r).OK ∧
      ∀ᶠ i in U.f, ∀ a ∈ x.shape, (Visit.mk d l r).Fits (x.colors i a) := by
  have mem : Visit.mk d l r ∈ (v.wall d l r).extra := by simp [Vista.wall]
  refine ⟨h.mild.stable.abs.visit (AbsPlan.visits_mem mem), ?_⟩
  exact h.mild.abs_fits.mono fun _ hi a ha => (hi a ha).visit (AbsPlan.visits_mem mem)

theorem step_lets {q : Fuel}
    (hp : (County.absolute (v.wall d l r)).Eligible U x)
    (hq : (County.absolute (v.cut d k)).Eligible U x)
    (h : ∀ d' : Index g K, t.Step d' l r k) :
    (t.bureau q).Lets U (County.absolute (v.wall d l r)).district
      (County.absolute (v.cut d k)).district x := by
  let D : Index g K := ⟨d,(entry hp).1.good⟩
  obtain ⟨δ,H⟩ := h D (entry hp).1 (entry hq).1
  apply lets_slide (d := D) (r := δ)
  filter_upwards [(entry hp).2,(entry hq).2] with _ hi hj
  exact H _ _ hi hj

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
