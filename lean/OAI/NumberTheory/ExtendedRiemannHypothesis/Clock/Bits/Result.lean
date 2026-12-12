module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Chunks
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Expansion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowBudget
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

private lemma lowOK {X Bit K E : Type} [Fintype X] [Fintype Bit] [Field K] [NumberField K]
    {Q : DigitPrime K} {V : View Plane E} {p : Params} {C u n : ℕ}
    (hu : p.B ^ 500 ≤ u) (hu' : u ≤ p.m)
    (hM : p.M ≤ (p.m : ℝ) ^ C)
    (hX : Fintype.card X ≤ p.m ^ C) (hBit : Fintype.card Bit ≤ p.B ^ 3)
    {U : X → Cell}
    (hwall : ∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
      ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P)
    (L : Idx X n Bit p → Low Q E)
    (hh : ∀ k, (L k).h ≤ (p.B : ℝ) ^ 403)
    (hv : ∀ k, (L k).v = p.V)
    (hc : ∀ k, (L k).cell = U k.1)
    (hs : ∀ k, (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u)
    (hS : ∀ k, (L k).S.card = 1)
    (hholds : ∀ k, V.center.HoldsOn (L k).cell (L k).x) :
    LowOK V n L (p.m * (u : ℝ) ^ 10) ((p.m : ℝ) ^ (100 * (C + 1))) where
  holds := hholds
  budget := by
    have hz : 2 * p.V ≤ p.Z := by scl unfold [Params.V, Params.Z] only [p.lower]
    -- Group the costs by (lane, bit, chunk). For fixed such indices, each
    -- direction contributes for at most two entries by overlap. Summing
    -- these bounds loses only a further ≤ n * B^4 factor.
    have bound (j) : ∑ a, (L (a, j)).budget ≤ (2 : ℕ) * ((p.m * (u : ℝ) ^ 2) * 2) := by
      refine Low.sum_budget_le _ ?_ (by positivity) (fun a => ?_)
      · intro P
        obtain ⟨t, ht, hw⟩ := hwall P
        refine ⟨t, ht, fun a ha => ?_⟩
        rw [hv, hc]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hw a ha)
      · scl only [p.lower, hu, hh (a, j), hs (a, j), (L (a, j)).s_pos]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    scl only [p.lower, hu, hBit]
  card := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    scl only [p.lower, hX, hBit]
  v_le k := by rw [hv]; scl unfold [Params.V] only [p.lower, hM]
  inv_s_le k := by scl only [p.lower, hu', hs k]
  card_S_le k := by rw [hS]; scl only [p.lower]

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

private def pads (Q : DigitPrime K) {I : Type} [Finite I] (sites : I → Finset Plane) :
    View Plane (I → ZMod Q.q) :=
  View.pi (fun i => View.copies (sites i) id)

-- If the residue recovers the pad coordinate, putting in low copies
-- is simply tensoring with the enhanced pad view instead.
private lemma pads_withLows {I E : Type} [Finite I] {Q : DigitPrime K} (V : View Plane E)
    (L : I → Low Q (E × (I → ZMod Q.q)))
    (hr : ∀ k e, (L k).res e = e.2 k) :
    (V.prod (pads Q (fun k => (L k).cell.vertices))).withLows L =
      V.prod (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) := by
  ext
  simp only [pads, View.rel_withLows, View.rel_prod, View.rel_pi,
    View.rel_copies, id_eq, hr, Finset.mem_insert,
    or_imp, forall_and, and_assoc]
  exact and_congr_right fun _ => and_comm

-- Pad prices themselves are sums of widths times log q. The difference
-- due to the extra copies at each destination is exactly the low charge.
private lemma price {I E : Type} [Fintype I]
    {Q : DigitPrime K} (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (L : I → Low Q E) :
    J.center (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) =
      H.center (pads Q (fun k => (L k).cell.vertices)) + charge L := by
  unfold pads charge
  rw [Price.center_pi, Price.center_pi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Price.center_copies, Price.center_copies, Nat.card_zmod,
    ← Cell.width_hull, ← Cell.width_hull, Cell.hull_insert,
    Cell.hull_vertices, Low.charge_eq, sup_comm]
  ring

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

private def height (Q : DigitPrime K) (p : Params) : ℝ := (p.B : ℝ) ^ 2 + p.r * Q.c

private lemma low_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  scl unfold [height] only [hq, p.lower, Q.c_pos]

private lemma pad_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono (by scl only [hq, p.lower])

private lemma basic_bounds (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  scl unfold [height, Params.V, Params.r] only [hq, p.lower, hu, Q.c_pos]

end Bits.Build

/-! ### Construction -/

open Bits Build in
/-- Prepare the bits, pad extension and low signals. -/
public theorem bits_thm : BitsThm := by
  intro K _ _ Q
  have hlarge : ∀ᶠ B : ℕ in atTop, Q.C ≤ B ∧ Q.c ≤ B := by scl only
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlarge.and (expansion K))
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨hq, ⟨d⟩⟩ := hB₀ p.B hp
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  -- One pad per entry/lane/bit/chunk.
  let I := Idx X n d.Idx p
  let Fresh := I → ZMod Q.q
  let fresh : View Plane Fresh := pads Q (fun k : I => (U k.1).vertices)
  let bit a j b (e : E × Fresh) := d.bit b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (d.bit b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← (U k.1).convexHull_vertices]
    exact View.HoldsOn.convexHull fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  -- Mask bit with pad.
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun _ => Build.low_width hq (d.bits _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, pad, Function.comp_apply, map_add, map_mul,
      Q.res_eq_zero.mpr (Q.α_dvd_β hr), zero_mul, zero_add, Q.res_repOne]
  -- Assemble, applying the pricing and budget lemmas above.
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    freshPlus := pads Q (fun k => insert (L k).dest (L k).cell.vertices)
    Bit := d.Idx
    bit := bit
    c := d.c
    card_le := d.card_le
    rep := fun _ _ _ => d.rep _ (wx _ _ _)
    c_width := d.width
    bit_idem := fun _ _ _ _ => d.bits _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => Build.pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun _ _ _ _ _ => rfl
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    cover := ?_
    withLows_eq := pads_withLows V L res
    price := fun H J => Build.price H J L }⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact Build.lowOK hu hu' hM hX d.card_le hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k)
        (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
