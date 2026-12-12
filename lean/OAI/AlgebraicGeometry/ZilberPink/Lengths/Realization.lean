module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Measurements
public import OAI.AlgebraicGeometry.ZilberPink.Transport.DiscSampling
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
# Entering showcase with a report

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds FourierGates Groups Grid Wire Wire.Register ValuedLattice
open Transport Protocol Nonstandard
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

section
variable [M : World] [Arith M]

abbrev Staged {n : ★ FI} {R : ★ Region} {A B Y Z : Wire}
    (p : Pattern ((stereo n R).prod (A.prod B)) Y)
    (q : Pattern Y Z) (m : ★(LengthDiagram n)) :=
  ☆(m = HodgeEstimate.stage n R A B Y Z p q)

abbrev atRotation (S : Scale) (β : ★ ℝ) (θ : ★ Spin) :=
  ☆(swirl ⬡(S.k ^ β) θ)

end

lemma enter :
    ∀ᵂ M, ∀ {S : Scale} {d : S.Dist} {n : ★ FI} {sl : ★ TestPlan}
      (R : ★ Region) {A B Y Z : Wire}
      (p : Pattern ((stereo n R).prod (A.prod B)) Y)
      (q : Pattern Y Z)
      {m : ★(LengthDiagram n)}, Staged p q m →
      ∀ {T J τ : ★ ℝ} {t : ★ unitInterval} {c : S.SampleContract n d sl}
        {H : InternalChoices S d} {β tol C output : ★ ℝ}
        {i : S.Packet} (pick : S.PacketPick i) (s : GridParameters S) (song : JointSamples n s.arena),
        ☆(pick = H.pick i) → ☆(s = H.thermalData i) →
        ☆(c.Plays β s (d.sel pick) R J T t τ song) →
      ∀ (u : Temp) (y : Y.Field s.arena),
        u.lo = 0 → u.width = T → y.WireDisk (S.radius β) →
        (∀ z, cnorm z ≤ S.radius β → (y z).Caps u) →
        D (y 0) (y 0) ≤ tol * S.ρ →
        (∀ z, cnorm z ≤ sExp (-C*S.k) → rd (y z) (y 0) ≤ tol * sSqrt S.ρ) →
        temp u (q.eval (y 0)) / S.ρ = output →
        (∀ θ, (note R song θ).Caps u ∧
          shake (.id _) (note R song θ) (note R song θ) ≤ tol * sSqrt S.ρ ∧
          rd (y (atRotation S β θ)) (p.eval (pack (note R song θ)
            (pack (cold _ u A) (hot _ u B)))) ≤ tol * sSqrt S.ρ) →
        ☆(Realizable m T J τ t c H β tol C output) := by
  eventually M =>
  intro S
  transfer
  intro d n sl R A B Y Z p q m hm T J τ t c H β tol C output
    i pick s song hp hs play u y lo width disk caps error near reads notes
  subst m
  refine ⟨i,pick,s,R,song,⟨hs,hp,play⟩,y, ?_⟩
  have hi : u.u = T := by simpa [Therm.width,lo] using width
  rw [lo,hi] at notes caps
  have hT : 0 ≤ T := lo ▸ hi ▸ u.le
  refine ⟨?_, ?_, ⟨disk, ?_⟩,error, ?_,near, ?_⟩
  · rintro θ ⟨⟩ r ⟨⟩
    by_cases h : r = R
    · subst r; exact (notes θ).1
    have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
    rw [play.cold θ r h]
    exact Arena.caps_anchor _ le_rfl hT

  · intro θ
    dsimp only
    rw [HodgeEstimate.stage_self]
    rw [DigitWindows.PairedData.tr_id] at notes
    exact (notes θ).2.1
  · intro z hz; exact caps z (by simpa [specDom] using hz)
  · intro θ
    rw [HodgeEstimate.stage_sample]
    exact (notes θ).2.2
  · rw [lo,zero_mul,sub_zero] at reads
    exact reads

end OAI.AlgebraicGeometry.ZilberPink.Lengths
