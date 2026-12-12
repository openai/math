module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Synchronization
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Wire

/-!
Taking a limit to synchronize families presented on sufficiently wide bounded wires.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard Availability Filter

lemma fit_bounded : ∀ᵂ M, ∀ [Band.BandWireKit M] {S : Scale} {J : Band},
    J.Bounded S.ρ → Fit S J := by
  eventually M =>
  intro _ S J h
  refine ⟨?_, fun _ _ => h.small _⟩
  have r := limited_trim.mp h.2
  have l := limited_trim.mp h.1
  have p : 0 < st (sLog (2 : ★ ℝ)) := by
    rw [st_log (by norm_num), st_ofNat]; exact Real.log_pos (by norm_num)
  convert (r.sub l).div (y := sLog 2) (fun t => p.ne' t.st_zero) using 1
  transfer
  rw [show (J.len : ℝ) = J.hi - (J.lo : ℝ) by exact_mod_cast J.len_int,
    ← sub_div, ← sub_mul, div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

section
variable [Tangent.Current] [M : World] [Arith M] [Band.BandWireKit M] [RegisterKit M]
variable {S : Scale} {P : Protocol S} (W : P.Lineup)

/-- The limiting criterion: for sufficiently large J,
an implication for any link serving all seeds at J. -/
def Spreads (L : P.Link) : Prop :=
  ∀ {A} {y : P.Sample A} {J₀ : Band}, J₀.Bounded S.ρ →
    (∀ J : Band, J.Bounded S.ρ → J₀ ≤ J →
      ∀ L' : P.Link, Seeds W J L' → L'.sample.Sync y) →
    L.sample.Sync y

end

lemma spreads [Tangent.Current] (hs : Synchronization) :
    ∀ᵂ M, ∀ [Band.BandWireKit M] [RegisterKit M] {S : Scale} {P : Protocol S}
      {W : P.Lineup}, S.Good → Timed W → ∃ L, Spreads W L := by
  eventually M =>
  intro _ _ S P W g t
  let D := {J : Band // J.Bounded S.ρ}
  have : Nonempty D :=
    let ⟨J,b,_⟩ := Band.exists_holds g.k.log .zero
    ⟨⟨J,b⟩⟩
  have : IsDirectedOrder D :=
    ⟨fun ⟨J,b⟩ ⟨J',b'⟩ => ⟨⟨_, b.sup b' g.k.log.nonneg⟩,
      le_sup_left (a := J), le_sup_right (a := J)⟩⟩
  have served (j : D) : ∃ L, Seeds W j.val L :=
    ‡hs g t (‡fit_bounded j.property)
  choose L h using served
  refine ⟨limLink atTop L, fun {_ _ J} b r => (limLink_sample ..).mpr ?_⟩
  filter_upwards [eventually_ge_atTop (⟨J,b⟩ : D)] with j le
  exact r _ j.property le _ (h j)

section
variable [Tangent.Current] [M : World] [Arith M] [Band.BandWireKit M] [RegisterKit M]
variable {S : Scale} {P : Protocol S} {W : P.Lineup} {L : P.Link}

/-- Holds-width residue criterion. -/
lemma Spreads.residue (h : Spreads W L) {A} {y : P.Sample A}
    (g : Huge S.ρ) (d : ℕ)
    (r : ∀ J : Band, J.Bounded S.ρ → J.Holds S.ρ d →
      ∃ (n : Ix) (x : S.PhaseSection n) (z : P.Sample (J.wire n)),
        Seed W J x z ∧ ∃ p, ∀ q, ValuedLattice.residue p (z q) = y q) :
    L.sample.Sync y := by
  obtain ⟨_, b, w⟩ := Band.exists_holds g (Limited.natCast d)
  refine h b fun J v le _ seeds => ?_
  obtain ⟨_, _, _, seed, p, e⟩ := r J v (Band.holds_sup g.nonneg w le)
  exact ((seeds seed).residue p).congr e

end

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
