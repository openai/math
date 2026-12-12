module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizationTheorem
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Routing
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.RadialBounds
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.InfinitesimalLoss
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Slack
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index

/-!
Bake music.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

open Adapter

private theorem fit :
    ∀ᵂ M, ∀ {S : Scale}, S.Good → ∀ {N : ★ ℕ} {η β : ★ ℝ},
      S.C ≤ N → Tiny η → 0 < η → β ≤ S.b₁ →
      ☆(ModeEstimates.Fit ⬡(S.k) η (pitch ⬡(S.k) ⬡(S.C) β) N) := by
  eventually M =>
  intro S g N η β high tiny pos b
  have b1 := b.trans (g.b₁.lt_of_st_lt .one (by simpa using g.upper)).le
  have k : 2 ≤ S.k := by simpa using (g.k 2).le
  have e := tiny.limited.lt_of_st_lt .one (by simp [tiny.st_zero])
  have c := g.C_one
  transfer [b1,k,e,c,pos,high]
  have k1 := one_le_two.trans k
  have k0 := zero_le_one.trans k1
  exact ⟨k, pos, e.le, (Real.rpow_le_self_of_one_le k1 b1).trans (le_mul_of_one_le_left k0 c),
    Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (c.trans high)),
    mul_le_mul_of_nonneg_right high k0⟩

set_option maxHeartbeats 400000 in
private theorem sing :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale} {P : Protocol S}
      {n : Ix} {R : ★ Region} {y : P.Sample (stereo n R)}
      {b : pack n R} {N : ★ ℕ} {η J A δ : ★ ℝ},
      S.Good → Finite n.E → (∀ q, ValuedLattice.size (y q) ≤ budget S.ρ n R) →
      Clear b N η y → Limited J → 0 ≤ J → Limited (bellVol n R S.k J P.t.width) →
      bellVol n R S.k J P.t.width ≤ A → 0 < st δ →
      ∀ (q : P.GridSite), ∃ z : SystemData n R q.thermalData.arena,
        (∀ θ, SampleMatch y q (z.play θ) θ) ∧
        ☆(Lit (a := ⬡(q.thermalData)) ⬡(sound b q) z N η J ⬡(P.t.width) A δ) := by
  eventually M =>
  have := ‡IndexWorld.event
  intro _ S P n R y b N η J A δ g _ cheap h jl j vl v d q
  obtain ⟨z,hz⟩ := h.writes q
  refine ⟨z,fun θ => (hz θ).2,?_⟩
  have see := ‡sight (δ:=δ) n.standard g.k h.tiny jl P.good.limited vl d (h.shines q)
  have spd := ‡speed_tiny h.std h.tiny
  have quiet (θ) := (hz θ).1.quiet J _ _ j jl d spd
  have gent (θ) := ‡heard_gentle cheap (hz θ).2 jl j (quarter_st d)
  transfer +merge [v,see,quiet,gent]
  exact ⟨v,gent,fun _ => see,fun θ _ => quiet θ⟩

set_option maxHeartbeats 600000 in
theorem carol [Tangent.Current] (bakes : TransportSynthesis) : Gates := by
  eventually M =>
  intro _ S g P W timed R f n x y seed
  obtain ⟨b,N,η,h⟩ := ‡bakes g timed f seed
  obtain ⟨d₀,route⟩ : ∃ d₀ : S.Dist, ∀ d : S.Dist, ☆(d₀.K ≤ d.K) → ☆(b.Routed d) := by
    transfer; exact b.district _
  refine .mk d₀ (fun d le => ⟨?_⟩)
  intro p hp J jl j
  have vl := ‡bellVol_limited g f n seed.fin jl P.good.limited
  let A := max 1 (bellVol n R S.k J P.t.width)
  have al : Limited A := Limited.one.max vl
  refine ⟨A,le_max_left ..,al,?_⟩
  intro t τ t0 l s
  obtain ⟨δ,dpos,r⟩ := ‡rest h.std h.tiny (zero_le_one.trans (le_max_left ..)) al
    j P.good.width_pos.le t0 l s
  obtain ⟨c,u⟩ : ∃ c : S.SampleContract n d p, ☆(b.Posts d ⬡(S.k) ⬡(S.C) η N c) := by
    have got := route d le
    transfer [got]; exact got ..
  have ready {β} (w : β ∈ Set.Icc S.b₀ S.b₁) :=
    ‡fit g h.high h.tiny h.pos w.2
  have charge := h.charge
  refine ⟨c, ?_, ?_, ?_⟩
  · convert ‡fee_std h.std using 1
    transfer [u]
    exact u.fee
  · intro β w
    have ft := ready w
    transfer [u,charge,ft]
    exact u.paid _ _ charge ft
  intro q
  obtain ⟨z,heard,lit⟩ := ‡sing g seed.fin seed.cheap h jl j vl
    (le_max_right (1 : ★ ℝ) _) dpos q
  let song : JointSamples n q.thermalData.arena := ☆(MeshData.keys ⟨n,R⟩ ⬡(q.thermalData) z)
  refine ⟨song, ?_, fun θ => ?_⟩
  · have ft := ready q.d.window
    have air := h.air q
    unfold song
    transfer +merge [u,charge,ft,air,r,lit,hp]
    exact u.works _ _ _ _ _ _ _ _ _ _ _ charge ft air r lit hp
  · have e : note R song θ = z.play θ := by
      unfold song
      transfer +merge; exact MeshData.play_key ⟨n,R⟩ _ _ _
    rw [e]; exact heard θ

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
