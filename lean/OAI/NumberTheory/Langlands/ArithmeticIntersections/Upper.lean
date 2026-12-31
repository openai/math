module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.UpperAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Baseline
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Upper finite test estimate
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ} [FocusSlopeAPI] {k : KernelSource R G} (hk : k.Good s m)
  {v h : ℝ}

include hk

lemma deviation_focus (hv : 0 < v) (A : R.Bundle) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing v 1, (k.residue v F).dAbs (v-F.moment) * A.rank ≤ k.focal F * ε := by
  have ha := k.aims_focusing v 1
  have hc := hk.concentration ha hv tendsto_const_nhds
  rw [scale_one,mul_one] at hc
  have ht := ((hc.div_const k.mult).add ha.moment).mul_const A.rank
  rw [zero_div, zero_add, zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε), hk.eventually_focal hv 1] with F h hf
  obtain ⟨hp,_,_,hr⟩ := hf
  have hd := (abs_le.mp ((k.residue v F).dAbs_lipschitz (v-F.moment) v)).2
  rw [hr, show v-F.moment-v = -F.moment by ring,abs_neg,abs_of_nonneg F.moment_nonneg] at hd
  rw [← div_le_iff₀' hp,mul_div_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (R.rank_nonneg _)) h
  dsimp only [id]
  rw [show ∀ x : ℝ, x / F.mass / k.mult = x / k.focal F from fun x => by
    simp [div_eq_mul_inv, focal, mul_assoc]]
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp]
  exact hd

variable [CoreAPI] [GermAPI] [Arith.EvalRank] [Arith.Excess R]
  [Arith.ChargeTensorAPI] [Arith.DeviationAPI] {A : R.Bundle}

private lemma both (ha : A.Neutral) (hv : 0 < v) (hh : 0 ≤ h)
    (q : Trial G A) (hq : q.Valid s) (g : Profile G)
    {X : ℝ → A.Cut} (hx : A.IsMask X) (htop : 0 < h → ∀ n, X n = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let J : CutTilt A.Cut := (⟨g.mass,g.mass_nonneg⟩,⊥)::q.tilt
    let D := A.degree + J.charges
    ∀ᶠ n in atTop, ∃ p : Placement G A, p.trial = q ∧
      let r := rk ((tRight (k.T v).gen).sub (X n) ⊓
        (tLeft A.gen).sub (k.ker v (g.right (tauBack n))) ⊓ p.cut k s v) / k.mult
      r ≤ D.capacity (X n) v + q.error (s.err m) + A.rank * √q.squares + 5*ε ∧
      (0 < h → ∀ Z ≤ X n, A.Rational Z →
        s.Proxy A Z h (D.capacity (X n) (v+h) + D.capacity (X n) (v-h) - A.testBid J v Z - r
          + q.error (s.err m) + 2 * A.rank * √q.squares + 9*ε)) := by
  intro J D
  have := CanFocus.neBot hk.canFocus hv 1
  obtain ⟨F,⟨hp,hr,hf,hrk⟩,hl,hd,he,hb⟩ := ((hk.eventually_focal hv 1).and
    ((k.aims_focusing v 1).lsc.and ((hk.deviation_focus hv A hε).and
      ((hk.convert_moment v 1 (rk (⊤ : (A.tensor (k.T v)).Cut)) hε).and
        (hk.book_mask ha hv hh q hq g hx htop hε))))).exists
  obtain ⟨M,hker,hpull⟩ := hk.sample.sound.market_cyl A _ hr
  have ht : (A.tensor (k.T v)).degree.capacity M.p.ker F.moment = 0 := by
    dsimp only [id] at hl
    rw [hker, ha.capacity_tLeft,hk.focusSlope.slope hl hv.le,mul_zero]
  have hc := hk.ker_core hv.le F
  have hc' : s.Core _ M.p.ker := hker.symm ▸ hk.sample.action.core_tLeft hc ha
  rw [residue_eq hr] at hd hrk
  filter_upwards [hb M _ (by simp) hpull] with n hb
  let P (Y : (A.tensor (k.T v)).Cut) := ∃ p : Placement G A, p.trial = q ∧
    (tRight (k.T v).gen).sub (X n) ⊓
      (tLeft A.gen).sub (k.ker v (g.right (tauBack n))) ⊓ p.cut k s v = Y
  have hs := M.settle hk.sample.action hrk hp hk.mult_pos hh hε ht hc' (fun Y => by
    have h := (abs_le.mp (he (rk Y) (rk_nonneg _) (rk_mono le_top))).1
    rw [scale_one] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]) hd
      (J := J) (X := X n) (p := P) (sq := q.squares) (e := q.error (s.err m)) (fun b =>
        let ⟨p,he,hc⟩ := hb b
        ⟨_, ⟨p,he,rfl⟩,hc⟩)
  obtain ⟨_,⟨p,hep,rfl⟩,hu,hproxy⟩ := hs
  refine ⟨p,hep,hu,fun hpos Z hz hr => ?_⟩
  obtain ⟨W,hw,hw',h⟩ := hproxy hpos
  rw [hker] at hw'
  refine ⟨_,_,_,hf.symm ▸ hp,hc,hw,hw',?_⟩
  rw [hf, ← hpull]
  exact h Z hz hr

end KernelSource.Good

namespace Arith.Bundle
variable {R : Arith} [Coherent R] (A : R.Bundle) (J : CutTilt A.Cut)
    (b : NNReal) (X : A.Cut) (v : ℝ)

omit [Coherent R] in
lemma testBid_charge_bot :
    A.testBid ((b,⊥)::J) v X = A.testBid J (v-b) X := by
  simp only [testBid, CutTilt.charge_cons, gap, inf_bot_eq, Sb.rk_bot]
  ring

lemma capacity_charge_bot :
    (A.degree + CutTilt.charges ((b,⊥)::J)).capacity X v =
      (A.degree + J.charges).capacity X (v-b) := by
  apply le_antisymm
  · obtain ⟨_,hy,hr,h⟩ := A.exists_testBid ((b,⊥)::J) X v
    rw [h,testBid_charge_bot]
    exact A.testBid_le _ _ hr hy
  · obtain ⟨_,hy,hr,h⟩ := A.exists_testBid J X (v-b)
    rw [h, ← testBid_charge_bot]
    exact A.testBid_le _ _ hr hy

end Arith.Bundle

set_option backward.isDefEq.respectTransparency.types false in
lemma UpperAPI.of_tests [FocusSlopeAPI] [CoreAPI] [GermAPI] [Arith.EvalRank]
    [Arith.ChargeTensorAPI] [Arith.DeviationAPI] [SuccessiveAPI]
    (ex : ∀ (R : Arith) [Arith.Ambient R], Arith.Excess R) :
    UpperAPI := by
  constructor
  · intro G _ _ _ _ _ _ _ _ R _ P s m k hk A ha v hv q hq g X hx ε hε
    have := ex R
    filter_upwards [hk.both ha hv (le_refl 0) q hq g hx (by simp)
      (ε := ε/5) (by positivity)] with n h
    obtain ⟨p,hp,hu,_⟩ := h
    rw [A.capacity_charge_bot,show 5*(ε/5) = ε by ring] at hu
    exact ⟨p,hp,hu⟩
  · intro G _ _ _ _ _ _ _ _ R _ P s m k hk A ha v h hv hh q hq X hx ε hε
    have := ex R
    obtain ⟨n,p,hep,_,hp⟩ := (hk.both ha hv hh.le q hq 0 ha.top_mask (by simp)
      (ε := ε/9) (by positivity)).exists
    apply (hp hh X le_top hx).mono
    rw [A.capacity_charge_bot,A.capacity_charge_bot,A.testBid_charge_bot]
    have hl := hk.lower ha hv.le p (hep.symm ▸ hq)
    rw [hep] at hl
    rw [Degree.capacity_top, Degree.capacity_top]
    change q.value (v+h - (0 : Profile G).mass) + q.value (v-h - (0 : Profile G).mass)
      - A.testBid q.tilt (v - (0 : Profile G).mass) X - _ + _ + _ + _ ≤ _
    simp [hk.ker_zero hv.le]
    linarith only [hl]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
