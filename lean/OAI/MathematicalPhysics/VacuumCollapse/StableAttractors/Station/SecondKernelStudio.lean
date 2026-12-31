module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeakerAdj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRelayData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Amp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelHistory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailLinPullEst

-- internal

/-!
# Further properties of forward and adjoint solutions

Inputs to the dark-field representation. In particular the
`potential` estimate records a useful low-order version of the
echo observation lemma, specialized to a metric variation
that agrees with a Lie derivative outside a compact set.
This is sufficient to derive gauge orthogonality.

These results are requested assuming a lobby,
so one has the full relay. In particular the adjoint trace along
a whole emitting ray experiences only transverse singularities
at the horizon, and vanishes strongly (local representative zeros
for all sufficiently late indices) beyond it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section
noncomputable section

open Kernel Beat Weak ER Veil MeasureTheory Set Filter Topology

variable {c : Source.Config} (s : Station c)

/-- Properties used in studying both dark spaces: `integrable` to
`potential` are about the forward dynamics; `finish` onward are
ingredients for the adjoint ray transform. -/
structure Studio (R : ℝ) : Prop where
  integrable (b) {p} : s.Inlet R p →
    IntegrableOn (rate s.glass (s.unstableField b) p) (Iic p.time)
  unstable_smooth (b) : COn ⊤ (s.unstableField b) (inside s)
  unstable_linear {x} : x ∈ inside s →
    IsLinearMap ℝ (fun b => s.unstableField b x)
  /-- Late readings approach the potential if the field is Lie
  modulo a compact in the clear domain. -/
  potential {f : TenF} {v : VecF} {K : Set Pt} :
    Transient c f → COn 3 v (Cyl.tube 1) →
    (∃ t, ∀ x ∈ Cyl.tube 1, x 0 < t → v x = 0) →
    IsCompact K → K ⊆ s.clear →
    (∀ y ∈ Cyl.tube 1 \ (s.orbit.phi '' K),
      (s.orbit.ret f).g y = JPhys logScale s.orbit.g v y) →
    ∀ p, s.Inlet R p →
    Tendsto (fun n : ℕ =>
      s.C p ((s.orbit.act ^ n) (s.orbit.retU f)) -
        (p.q s.glass p.time ⬝ᵥ v (p.shift (n*s.L)).1)) atTop (𝓝 0)

  finish {p} : (∃ t, s.Exit p t) → s.Exit p (s.finish p) ∧ CAt ⊤ s.finish p
  zero (v) {x} : x ∈ s.clear → 0 < hgap s x →
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop, Weak.seq (s.adjointField v z.1) z.2 = 0
  front (v) {p T} : s.Exit p T →
    ∀ t ∈ Icc p.time T, ∀ ξ, WF (s.adjointField v) (p.hit s.glass t) ξ →
      hgap s (p.hit s.glass t) = 0 ∧ ξ ⬝ᵥ p.l s.glass t ≠ 0
  point [Tick] (v) {x} : x ∈ s.clear → ∀ q f,
    stressPair (s.orbit.pull x) (s.adjointField v x) f (x 0) =
      Listener.field (s := s) (some v) q x ⬝ᵥ toAccel (s.orbit.pull x) f

variable [c.Ready] {s} {R : ℝ}

-- begin internal

open Tail in
private lemma field_smooth (hs : s.Good) (b) : COn ⊤ (s.unstableField b) (inside s) := by
  intro x hx
  change s.airGap x < 0 at hx
  obtain ⟨D, hd, -⟩ := hs.exists_deck
  have hm := interior_subset (hd.air_inside hx)
  obtain ⟨t, ht⟩ := exists_gt (x 0)
  have hc : LinClear .ordinary s.v D (s.deckPlay D) (Iio t)
      (fun v => Real.exp (-s.v.κ*v)) 0 (s.orbit.continued b) := by
    obtain ⟨a, r, c, d, e⟩ := hd.continued_clear b t
    exact ⟨a, r, c, d, e⟩
  have hg := hd.linPull_clear (Ev.all ⟨isOpen_Iio, isLowerSet_Iio _⟩) hc
  exact (hg.ucAt (Ev.all hd.sound) (x := x) (Ev.all ⟨ht, hm⟩)).cAt

-- end internal

theorem Good.studio (h : s.Good) (hl : s.Lobby R) : s.Studio R := /-impl-/
  { integrable := fun b {_} hp => ((Console.inlet h hl hp).hear b).heard.integrable
    unstable_smooth := field_smooth h
    unstable_linear := by
      intro x hx
      have hw : x ∈ s.orbit.slab univ := ⟨clear_subset_tube (h.clear_inside hx), trivial⟩
      have e := h.host.solves
      have d := h.host.dynamics
      have reg b := (d.continued b).reg
      constructor
      · intro a b
        exact (e.linPull_congr (reg (a + b)) hw ((reg a).add (reg b)) uniqueDiffWithinAt_univ
          (d.continued_add ..)).trans (e.linPull_add (reg a) hw (reg b))
      · intro r a
        exact (e.linPull_congr (reg (r • a)) hw ((reg a).smul r) uniqueDiffWithinAt_univ
          (d.continued_smul ..)).trans (e.linPull_smul (reg a) hw r)
    potential := fun hf hv hz hK hc he _ hp => Aerial.late (Console.inlet h hl hp) hf hv hz hK hc he
    finish := Door.finish h
    zero := Amp.zero h
    front := fun v {_ _} x _ ht _ hw =>
      Latch.bass_front h hl v x ht (Amp.front h v (Door.route x ht).stop hw)
    point := fun _ v {_} hx => Amp.point v hx }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
