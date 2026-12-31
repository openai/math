module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Wharf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Flotilla
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.TapePrimes

/-! Window embedding across slots. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) (I : Box L)

variable {H : Axes B.R} {w : ℝ}


section
variable {I} {K : Box L} {v a : ℝ} {s : Span B}
    (hp : s.r ∈ σ.split) (cr : Cross s.r 1 I K s.a s.b) (nn : 0 ≤ v)
include hp cr

lemma deckMono :
    (z.tape.cross s.r I K v s.a s.b).Monic := by
  have left := z.good.slip_monic z.d hp s.a s.b K (b.base+v)
  have right := (Y.valid 1).cross_monic cr (b.base+v)
  exact Mor.Monic.of_seq ((z.good.crossing z.d hp cr (b.base+v)).symm ▸ left.seq right)

include nn

lemma deckDebt :
    (z.tape.cross s.r I K v s.a s.b).push
      (s.sp (z.hull K v) (z.buoyTill K v a).demand) ≤ (z.buoyTill I v a).toll s := by
  change _ ≤ (s.red.map (z.tape.emit I v)).pull _
  rw [←Mor.push_le_iff,←Mor.seq_push]
  erw [z.tape.law.cross_emit hp cr nn]
  exact s.move (Mor.push_le_iff.mpr le_rfl)

lemma towing [B.Regular] [GroupingKit B.R]
    (big : 5 ≤ s.r.val) (ratio : 0.9999*σ.mass I ≤ σ.mass K) :
    Nonempty (Tow s (z.keel I v) (z.keel K v) (z.buoyTill I v a) (z.buoyTill K v a)) :=
  ⟨{ map := z.tape.cross s.r I K v s.a s.b
     mono := z.deckMono hp cr
     row := fun ζ d => z.good.packet_cross z.d hp big _ _ cr (b.base+v) (b.grid.index ())
       (dot_root _) (by simp [Site.Matched,Site.ofDyad,Site.frob]) d
     owe := z.deckDebt hp cr nn
     ratio := by rw [z.hull_rank,z.hull_rank]; exact ratio }⟩
end

variable {I R} (f : Wharf b p I w R)
open Filter

include f in
lemma seaworthy {ρ} (n : 0 < ρ) :
    ∀ᶠ r in cofinite, NoLeak (bay B r ρ) (z.trial I R) := by
  have pos : 0 < σ.mass I := z.tape.mass_pos I
  have high := ((tendsto_logPrime.const_mul_atTop n).atTop_mul_const pos).const_mul_atTop
    (show 0 < dribble from by norm_num [dribble])
  filter_upwards [high.eventually (eventually_ge_atTop ((z.trial I R).cash ⊤))] with r h
  apply no_leak (f.clean z)
  rw [sounding_time _ (show 0 ≤ ρ*Real.log r.val from mul_nonneg n.le (logPrime_pos r).le),z.hull_rank]
  exact h

variable [B.Valid] [GroupingKit B.R]
  [Nonempty G] [SectorTwist] [PNT.DiscBound]
  [ETape.StructureAPI] [ETape.DepthAPI] [TwistAPI]

/-- A pair of suitable boxes, one a crossing source. -/
structure JointPort (r : Nat.Primes) (ρ : ℝ) (b : Bobbin σ Unit) (p : Nat.Primes)
    (I K : Box L) (w R : ℝ) : Prop where
  high : Wharf b p K (r.val*w) R
  ratio : 0.9999*σ.mass I ≤ σ.mass K
  cross : Cross r 1 I K (-(ρ*Real.log r.val)) 0

include z in
lemma return_pair {n : ℕ} (pos : 0 < n) (f : Wharf b p I n R)
    {ρ} (lo : 0 < ρ) (hi : ρ < 0.0001)
    (j : ∀ r, ∃ K, JointPort r ρ b p I K n R)
    {c} (fit : b.center = fun _ => c)
    (h : ∀ {w}, 1 ≤ w → Ferryboat H w)
    {D} (g : BrLaw (B:=B) H D) :
    ∀ᶠ r in cofinite, r ∈ σ.split → Compared H D σ.ray p R c n ρ r := by
  have ev : ∀ᶠ r : Nat.Primes in cofinite, 5 ≤ r.val :=
    ((Set.finite_Iio 5).preimage Subtype.val_injective.injOn).subset
      (fun r h => show r.val < 5 from lt_of_not_ge h)
  filter_upwards [z.seaworthy f lo,ev] with r safe big
  intro hp
  obtain ⟨K,hk⟩ := j r
  obtain ⟨v⟩ := z.towing (a:=sonar R) (s:=bay B r ρ) hp hk.cross f.pier_pos.le big hk.ratio
  unfold Compared
  rw [Nat.cast_mul]
  dsimp only
  intro y y' u u'
  have nw : 1 ≤ (n : ℝ) := by exact_mod_cast pos
  have f₁ := h nw
  have f₂ := h (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (r.val : ℝ) from by exact_mod_cast r.prop.one_lt.le) nw)
  exact confluent g
    (z.route (pier R) f₁ f.toFit hp big) (z.route (pier R) f₂ hk.high.toFit hp big)
    (f.load z f₁ fit (TwistAPI.translation f₁.law z.d.ray c) g u hp big)
    (hk.high.load z f₂ fit (TwistAPI.translation f₂.law z.d.ray c) g u' hp big)
    v safe lo hi rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
