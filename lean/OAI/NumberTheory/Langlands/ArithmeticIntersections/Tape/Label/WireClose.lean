module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WireAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ClosePrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.Horizon

/-!
# Wire closing criterion

Both directions, paid by a common early bill, on the reversal.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter _root_.MeasureTheory Packet Multiplicative

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {r : Reversal R S} {w : ℝ} {m : PrimeMotion P G} {m' : PrimeMotion Q G}

/-- The reversal identity used to transport closing inequalities across.
The specialized epoch gap at depth D equals the primal evaluated gap
at [-D,0] for matching evaluations, swapping arguments. -/
@[expose] public def ReversedGap (l : t.Label G) (r : Reversal R S) (w : ℝ)
    (m' : PrimeMotion Q G) : Prop :=
  ∀ (p) (_ : p ∈ m'.retained) (k : r.Reflects (P.place p) (Q.place p))
    (e : P.Eval p) (D : ℝ) (_ : 0 ≤ D) (f g : Profile G),
    let sp := (Q.spec p).sp 0 D (l.wire r w).bundle
    let X := sp ((l.wire r w).slot f)
    let Y := sp ((l.wire r w).slot g)
    (k.eval e).len (X ⊔ Y).obj - (k.eval e).len Y.obj =
      e.gap (l.spKernel p w (-D) 0 g) (l.spKernel p w (-D) 0 f)

variable [EvalSimplex]
variable (hr : m'.ReverseOf m r) (hm' : m'.Valid) (rev : l.ReversedGap r w m')

include hr hm' rev

private lemma bound {b : Cell G} {n D : ℝ} {p} (hp : p ∈ m'.retained) (hd : 0 ≤ D)
    (f g A : Profile G)
    (pay : ∀ e ∈ EpochWire.mask m b n p,
      e.gap (l.spKernel p w (-D) 0 g) (l.spKernel p w (-D) 0 f) ≤
        l.evalDebt p w (-D) 0 A e) :
    EpochWire.gap Q p (EpochWire.mask m' b n p) D (l.wire r w).bundle
      ((l.wire r w).slot f) ((l.wire r w).slot g) ≤
      ∫ e, l.evalDebt p w (-D) 0 A e ∂P.law p := by
  let M := EpochWire.mask m' b n p
  have mm : IsOpen M :=
    b.isOpen.preimage (continuous_const.prodMk (hm'.continuous hp)).inv
  let k := hr.reflects p hp
  let sp := (Q.spec p).sp 0 D (l.wire r w).bundle
  let X := sp ((l.wire r w).slot f)
  let Y := sp ((l.wire r w).slot g)
  let L := fun e : Q.Eval p => e.len (X ⊔ Y).obj - e.len Y.obj
  have c : Continuous L :=
    (Place.Eval.continuous_len ..).sub (Place.Eval.continuous_len ..)
  have i : Integrable (L ∘ k.eval) (P.law p) :=
    (c.comp k.continuous_eval).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j : Integrable (l.evalDebt p w (-D) 0 A) (P.law p) :=
    (l.evalDebt_continuous ..).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (k.measurePreserving_eval.setIntegral_preimage_emb
    k.evalHomeo.measurableEmbedding L M).symm.trans_le ?_
  refine le_trans (setIntegral_mono_on i.integrableOn j.integrableOn
    (mm.preimage k.continuous_eval).measurableSet ?_)
    (setIntegral_le_integral j (Eventually.of_forall fun _ => evalDebt_nonneg ..))
  intro e he
  refine (rev p hp k e D hd f g).trans_le (pay e ?_)
  change ((_,m'.h p (k.eval e)) : TimeGroup G)⁻¹ ∈ b.set at he
  rw [hr.eq_h_eval hp e] at he
  exact he

variable [LengthComplete R.G] [EvalRank] [R.Excess] [HaveTapeRank]
  [T2Space G] [SecondCountableTopology G]

public lemma wire_close (h : l.Phase m) (hw : 0 < w) : (l.wire r w).ClosePitch m' := by
  intro M
  let M' := max M 1
  have pos : 0 < M' := zero_lt_one.trans_le (le_max_right ..)
  let δ := min L (w/M')
  have dp : 0 < δ := lt_min h.tape.pos (div_pos hw pos)
  refine ⟨_, Cell.pitchBand L dp (min_le_left ..), ?_⟩
  rintro x y mx my ⟨X,lx⟩ ⟨Y,ly⟩ b d hd
  have fee (x : Strip G) (u : x.age ≤ M) (X : x.cell.Band L) (lx : X.I.len ≤ δ) :
      x.age * X.I.len ≤ w := by
    have u' : x.age ≤ M' := u.trans (le_max_left ..)
    refine (mul_le_mul_of_nonneg_right u' X.I.len_pos.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp (lx.trans (min_le_right ..))
  have fx := fee x mx X lx
  have fy := fee y my Y ly
  obtain ⟨C,bill⟩ := h.host_price X fx
  have v {p} (hp : p ∈ m'.retained) : l.ValidAt p (m.h p) :=
    ⟨h.tape,h.label,h.subset (hr.subset hp),h.localAt (hr.subset hp)⟩
  have nn (s p) : 0 ≤ d * (Real.exp s * deltaPrime p) :=
    (mul_pos hd (mul_pos (Real.exp_pos _) (deltaPrime_pos _))).le
  constructor
  · refine fun fit => ⟨C, Eventually.of_forall fun n p hp s => ?_⟩
    refine (bound hr hm' rev (b := b) (n := n) hp (nn s p) (lifted x (s-n)) (lifted y s)
      (host x X (s-n)).profile ?_).trans (bill p (hr.subset hp) _ _ _)
    intro e mask
    exact ((v hp).both_paid h.interpolates (bin := b) (r := s) (n := n)
      X Y fx fy e mask hd ((zero_sub _).trans (neg_neg _))).1 fit
  · refine fun fit => ⟨C, Eventually.of_forall fun n p hp s => ?_⟩
    refine (bound hr hm' rev (b := b) (n := n) hp (nn s p) (lifted y s) (lifted x (s-n))
      (host x X (s-n)).profile ?_).trans (bill p (hr.subset hp) _ _ _)
    intro e mask
    exact ((v hp).both_paid h.interpolates (bin := b) (r := s) (n := n)
      X Y fx fy e mask hd ((zero_sub _).trans (neg_neg _))).2 fit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
