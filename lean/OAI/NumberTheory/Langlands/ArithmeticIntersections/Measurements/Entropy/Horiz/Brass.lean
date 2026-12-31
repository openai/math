module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Arithmetic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.Mean.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Perturb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Variation

/-!
Proof of the arithmetic comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

open PF PF.Wide Arith
open scoped PrimeCentral

variable [VerticalSystem] [SaveAPI]

omit [VerticalSystem] [SaveAPI] in
private lemma finite_stats {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (f : Z → EReal) (h : f 0 ≠ ⊥)
    (cv : ∀ (w : Weight Bool) (z : Bool → Z),
      f (w.bary z) ≤ w.ebary (fun i => f (z i)))
    (x : Z) (hx : f x < ⊤) :
    ∃ t : ℝ, f x = t := by
  refine ⟨_,(EReal.coe_toReal hx.ne ?_).symm⟩
  intro e
  have k := cv (Weight.pair (1/2) ⟨by norm_num, by norm_num⟩)
    (fun b => cond b x (-x))
  erw [Weight.pair_bary, Weight.pair_ebary,
    show (1:ℝ) - 1/2 = 1/2 by norm_num] at k
  simp only [Bool.cond_false, Bool.cond_true, smul_neg, neg_add_cancel, e] at k
  rw [EReal.mul_bot_of_pos (by positivity), EReal.add_bot] at k
  exact h (le_bot_iff.mp k)


variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {I : Type} [Fintype I]
  {S : Station X} {a : Apt N} {E : Finset Nat.Primes} {r : I → Request}

private lemma high (V : Venue) (hr : ∀ i, (r i).Valid E)
    {L : Type} [Finite L] (x : Signals r L) (P : ℝ → V.B.Pack L)
    (dil : V.M.Dil P)
    {z p i} (hz : 0 < z)
    (h : (read V.B V.ap x P z p i).price ≠ ⊥) :
    V.B.price (P 1 * extensions V.B V.ap x 1) ≠ ⊥ := by
  intro e
  apply h
  refine le_bot_iff.mp ((V.B.le_price ..).trans ?_)
  have k := (dil.mul (extensions_dil V.ap V.M x)).price hz zero_le_one
  rw [mul_one,e,EReal.mul_bot_of_pos (by positivity)] at k
  refine le_trans (V.B.price_mono ?_) k.le
  rw [x.read_as,mul_assoc,← x.pack_ext,← Pad.pack_sup,← Pad.pack_sup]
  exact fun p i => mul_le_mul' le_rfl
    (Pad.pack_mono (V := V) (sup_le le_sup_left (x.branch_le hr z)) p i)


omit [SaveAPI] [Fintype I] in
lemma Reward.live (q : Reward S a E r) : Nonempty q.d.L := by
  cases isEmpty_or_nonempty q.d.L
  · have k : q.s.A.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun e => by simpa [e] using q.s.mass
    obtain ⟨i,m⟩ := k
    simpa [Probe.price_empty] using q.prices.1 i m
  · assumption



/-- N bridge at arbitrary samples, including the skinny vocabulary:
any compatible pair of tensor backgrounds, and sensor budget,
entitle the user to the arithmetic price bound from Support. -/
lemma invoice {D : Samples N} {M : PF.Market D} [M.Law] (w : M.Widen)
    {Y} (u : Support D a M E r Y)
    {L : Type} [Finite L] [Nonempty L] (b : Batch N L) (x : ∀ i, Signal (r i) L)
    {P Q : ℝ → D.Pack L} {Δ fee : ℝ}
    (c : M.Compatible E.card P Q) (v : b.Valid)
    (t : Tolerates D a x (b.grow D P) Δ)
    (k : b.Menu D (P 1 * extensions D a x 1) E Δ fee)
    {f : ∀ p, D.sample p → ℝ} (hb : ∀ p ∈ E, HasBound (f p))
    (hf : ∀ p ∈ E, ∀ i, (read D a x (b.grow D Q) 1 p i).price ≤ f p i)
    {p} (hp : p ∈ E) {z : ℝ} (hz : 0 < z)
    {s : Set (D.sample p)} (hs : 0 < (D.mean p).mass s)
    {g : D.sample p → ℝ} (hg : HasBound g)
    (lo : ∀ i ∈ s, (g i : EReal) ≤ (read D a x (b.grow D P) z p i).price) :
    (E.card / z) * (D.mean p (s.indicator g) / (D.mean p).mass s) ≤
      (∑ p ∈ E, D.mean p (f p)) + fee + ∑ᶠ i, (r i).charge E.card (Y i) :=
  u.average x t (b.link_menu w c v k (extensions_dil a M _)) hb hf hp hz hs hg lo

lemma Reward.bound (q : Reward S a E r) {M : PF.Market S.samples} [M.Law]
    (hm : Licensed S M) {Y} (u : Support S.samples a M E r Y) :
    q.Bound Y := by
  obtain ⟨Δ,tol,bgt⟩ := q.budget
  have := q.live
  have H := hm.compatible _ _
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,q.s.mem⟩))
    q.valid.supporting q.valid.measured q.valid.restrict
  exact invoice hm.widen u _ _ H q.valid.sensors tol bgt q.s.bounds q.prices.2
    q.s.mem q.s.pos q.s.mass q.s.bounded q.prices.1

/-- L in the budget criterion is finite under price finiteness.
In fact a single supporting price not −∞ suffices. -/
lemma bound_stats (M : PF.Market S.samples) [M.Law] (hm : Licensed S M)
    (tripod : Nonempty (Fin 3 ↪ N)) (hr : ∀ i, (r i).Valid E)
    (d : Input S a r) (hd : d.Valid E)
    (z : ℝ) (hz : 0 < z) (p i)
    (h : (d.supporting z p i).price ≠ ⊥) :
    ∀ φ : d.b.Param, (∀ g, (φ g).2 = 0) → ∃ t : ℝ, d.stats φ = t := by
  let V := venue S M a tripod ∅
  intro φ hφ
  let y t := S.play d.x t * extensions S.samples a d.requests t
  have dy := hm.dil _ hd.supporting
  have dy' : M.Dil y := dy.mul (extensions_dil a M _)
  let f ψ := S.samples.price (d.b.shiftAt S.samples (y 1) 1 ψ)
  suffices ∃ t : ℝ, f φ = t by simpa [f,Batch.shiftAt_one]
  apply finite_stats

  · unfold f
    rw [d.b.shiftAt_zero S.samples y]
    unfold Batch.grow y
    rw [mul_right_comm]
    have k : M.Dil d.left :=
      hd.sensors.dil hm.widen dy
    exact high V hr d.requests d.left k hz h
  · intro w u
    exact (d.b.blend_shiftAt S.samples (y 1) 1 w u).price
  · have k : M.Dil (fun t => d.b.shiftAt S.samples (y t) t (t • φ)) :=
      hd.sensors.dil_scores hm.widen dy' hφ
    simpa using (k.regular zero_le_one).lt_top

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
