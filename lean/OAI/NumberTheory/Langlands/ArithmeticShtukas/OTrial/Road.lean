module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Success
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Grade

/-!
RR at rank, through an eligible excursion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

variable [VelocityKit.{0}]
variable {W : Pallas g} {S : Finset Nat.Primes} {hS : g.S₀ ⊆ S}
    {τ : Hall.Fold W.T s.Axis}
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
    {p : I → (W.bg.script g.setup (W.gsys S s)).Plan}
    {L : Loupe I}
    {e : Excursion g W.T.K s I}

omit [VelocityKit] in
lemma mounts
    (hd : e.d.p ∉ g.S₀) (k) (j) :
    Mounts ((direct W S τ x e hd k).site j)
      (g.lag s (e.pre j.1)) (x.colors j.1) :=
  fun _ => rfl

/-- Original RR test, at the template units and nominal calibrated volumes. -/
theorem Success.grade (h : Success W S hS τ x p L)
    (eligible : e.Eligible S L.frame x)
    {A : Badges} (sub : A ⊆ L.pool) (single : A.slots.card = 1) :
    Tendsto (fun i => grade W.bg.gears (template (x.colors i))
      (L.letters A i) (rk (show W.bg.Cuts g.setup (W.gsys S s) _ from p i (L.letters A i)))) L.f (𝓝 0) := by
  obtain ⟨k, hk⟩ := Sweep.available I s.Packet
  obtain ⟨_, v⟩ := h.run eligible k (hk _)
  obtain ⟨z, tz⟩ := eligible.ok.lim
  have u := (v.verdict _ sub single).grade_pre x.colors
    (((g.continuous_lag s).tendsto _).comp tz) (mounts _ _)
  exact u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

