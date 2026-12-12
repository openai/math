module

public import OAI.NumberTheory.ABC.Effective.Fold.Network
public import OAI.NumberTheory.ABC.Effective.Fold.BoxScales
public import OAI.NumberTheory.ABC.Effective.Fold.Encoding
import OAI.NumberTheory.ABC.Effective.Fold.PaddedPath
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

-- Costs as in `CanExpand`.
private def cost (p : Params) (A B : ℝ) : p.Label → ℝ :=
  labelCost (p.q * B * exp A) (p.q * p.X ^ 610)

private def leak (p : Params) (A : ℝ) : ℝ :=
  2 * exp (-A / (64 * p.s))

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private abbrev Path (A B : ℝ) (d : ℕ) : Prop :=
  Routing.Shuttle b.routing (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
    (cost p A B) (leak p A) d

-- A leg out of the hub, given expansions to the pad and far scales.
private theorem leg {d : ℕ}
    (far : r.Path b r.hub r.far d)
    (pad : r.Path b r.hub r.pad d)
    {J : Type} [Fintype J] (hd : d ∣ Fintype.card J)
    (plus : J × b.I → Box p.s r.hub) (he : EvenFibers plus)
    (y : p.Label → ℤ)
    (hy : |(y none : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ)) :
    FamilyTrip P Subtype.val (fun _ j => (plus j).val)
      (fun i j => (plus j).val * central p.s (y i))
      (fun i => p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B)) := by
  -- Central translation as a foldable path (out, match, back).
  have hy' : |(y none : ℝ)| ≤ exp (r.far / 2) :=
    hy.trans (exp_le_exp.mpr (by scl only [p.bounds, r.bounds]))
  have hf : (p.s : ℝ) ^ 4 ≤ r.far := by scl only [p.bounds, r.bounds]
  have hm := boxTheorems.match_central (by scl only [p.s_lo]) hf _ hy'
  have shift := (Routing.Shuttle.of_match b.routing hm).enlarge far.pos far.right
  have path := (far.trans_same shift).trans_same
    (far.symm.leftTranslate (central p.s (y none)))
  -- Wrapped up at the pads.
  obtain ⟨x, hx⟩ := EvenFibers.exists_of_dvd (path.left.trans hd)
  have ht (j : J) : Tiny p.X (x j).val :=
    p.tiny_box (by scl only [p.bounds, r.bounds]) (x j)
  have middle := b.wrap y small cong ht (path.ride hd hx hx)
  -- Add a trip to reach the pads and another to return in the translated frame.
  have hd' : d ∣ Fintype.card (J × b.I) := by
    rw [Fintype.card_prod]
    exact hd.trans (dvd_mul_right _ _)
  have plain := FoldRide.plain (pad.ride hd' he (b.even.comp EvenFibers.snd))
  simp_rw [← central_comm]
  refine (((FamilyTrip.of_trip plain.forward).trans middle).trans
    ((FamilyTrip.of_trip plain.backward).leftTranslate (fun i => central p.s (y i)))).mono ?_ ?_
  · -- cost, target and replacements
    intro i
    let h := p.σ.zeta * p.height i / (8 * p.σ.n)
    have budget :
        cost p r.hub r.far i ≤ h / 6 ∧
        cost p r.hub r.pad none ≤ h / 6 ∧ connectorCost p i ≤ h / 6 := by
      dsimp only [h]
      cases i <;>
        simp only [cost, connectorCost, labelCost_none, labelCost_some, Params.height, Scale.zeta] <;>
        scl only [p.bounds, r.bounds]
    change _ ≤ h
    simp only [Pi.add_apply, Pi.zero_apply]
    linarith only [budget.1, budget.2.1, budget.2.2]
  · -- leakage
    let e := exp (-p.σ.kappa * p.σ.B)
    have h : leak p r.hub ≤ e / 7 ∧ exp (-r.far / (16 * p.s)) ≤ e / 7 ∧
        connectorLeak p ≤ e / 7 := by
      simp only [e, leak, neg_div, neg_mul]
      scl unfold [connectorLeak, Scale.kappa, Scale.B] only [p.bounds, r.bounds]
    change _ ≤ e
    linarith only [h.1, h.2.1, h.2.2]

-- Take the product of the three expansion lengths as a common multiple.
private theorem paths (expand : CanExpand p b.routing) :
    ∃ d : ℕ, log d ≤ p.X ^ 1200 ∧
      r.Path b r.start r.hub d ∧ r.Path b r.hub r.far d ∧ r.Path b r.hub r.pad d := by
  have grow {A B : ℝ} (grid : ∃ j, B = Expansion.level p.s A j)
      (bound : (p.s : ℝ) ^ 56 ≤ A ∧ A ≤ (p.s : ℝ) ^ 220 ∧ B ≤ p.X ^ 1000) :
      ∃ d : ℕ, log d ≤ p.X ^ 1100 ∧ r.Path b A B d := by
    obtain ⟨j, hj⟩ := grid
    exact expand _ _ _ bound.1 bound.2.1 hj bound.2.2
  obtain ⟨d₁, k₁, p₁⟩ := grow r.grid_hub (by scl only [p.bounds, r.bounds])
  obtain ⟨d₂, k₂, p₂⟩ := grow r.grid_far (by scl only [p.bounds, r.bounds])
  obtain ⟨d₃, k₃, p₃⟩ := grow r.grid_pad (by scl only [p.bounds, r.bounds])
  have hd := mul_pos (mul_pos p₁.pos p₂.pos) p₃.pos
  refine ⟨d₁ * d₂ * d₃, ?_,
    p₁.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    p₂.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    p₃.enlarge hd (dvd_mul_left _ _)⟩
  scl only [p.bounds, k₁, k₂, k₃, p₁.pos, p₂.pos, p₃.pos]

/-- Construct the network, using any pad supporting expansion. -/
public theorem realize (expand : CanExpand p b.routing)
    (y : p.Label → Fin p.σ.n → ℤ)
    (hy : ∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) :
    Nonempty (Network p P y) := by
  classical
  obtain ⟨d, k, first, far, pad⟩ := r.paths b expand
  have : NeZero d := ⟨first.pos.ne'⟩
  -- Family trips use the full index type Fin d × b.I. Also
  -- can transport on just Fin d (for the wrapped middle).
  have hd : d ∣ Fintype.card (Fin d) := by simp
  have hd' : d ∣ Fintype.card (Fin d × b.I) := by simp
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd')
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd')
  obtain ⟨via, hv⟩ := (FoldRide.plain (first.ride hd' hm hp)).forward
  choose leg good red using fun j =>
    r.leg b far pad hd plus hp (fun i => y i j) (hy j) (fun ℓ => small ℓ j) (fun ℓ => cong ℓ j)
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  refine ⟨{
    start := r.start
    hub := r.hub
    D := Fin d × b.I
    size := ?_
    size_minus := ?_
    size_plus := ?_
    minus := minus
    plus := plus
    minus_even := hm
    plus_even := hp
    via := via
    leg i j := leg j i
    via_good := ?_
    leg_good i j := good j i
    leg_cong ℓ j := red j ℓ }⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    have hI : 0 < Fintype.card b.I := Fintype.card_pos
    scl only [p.bounds, k, b.log_card, first.pos, hI]
  · refine (boxTheorems.log_card hs ?_).trans ?_ <;>
      scl unfold [Scale.B] only [p.bounds, r.bounds]
  · refine (boxTheorems.log_card hs ?_).trans ?_ <;>
      scl unfold [Scale.B, Scale.cmask] only [p.bounds, r.bounds]
  · intro i
    refine hv.mono ?_ ?_
    · cases i <;>
        simp only [cost, labelCost_none, Params.height, Scale.zeta] <;>
        scl only [p.bounds, r.bounds]
    · simp only [leak, neg_div, neg_mul]
      scl unfold [Scale.lam, Scale.B] only [p.bounds, r.bounds]

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
