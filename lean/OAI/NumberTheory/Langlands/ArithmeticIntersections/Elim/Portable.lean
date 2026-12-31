module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeCriterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Cash
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Plate compactness

We want to take limits of spectators whose bundles are nearly neutral.
Here is the compactness property that we require; we will supply it by
arithmetic ultralimits. We also show how it gives run compactness, and add
a lemma towards cash.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith Filter
open scoped Topology

variable {O : Arith} {ι : Type} {U : UFrame ι}
  {h : ι → Hub O} (P : ∀ i, (h i).R.Bundle)
  {k : Hub O} (Q : k.R.Bundle)

@[expose] section

/-- Cuts pass (if degree is not unbounded below in the limit),
and degree is upper semicontinuous. -/
def PlateLimit.Usc (L : PlateLimit U h (fun i => (P i).gen) k Q.gen) : Prop :=
  ∀ {A : O.B} (p : ∀ i, (h i).Cut (P i).gen A)
    {a : EReal}, ⊥ < a →
    Tendsto (fun i => (h i).d (P i) (p i)) U.f (𝓝 a) →
    ∃ q, L.rel p q ∧ a ≤ k.d Q q

/-- Compactness for nearly neutral spectators. -/
def Zone.Portable (Z : Zone O) : Prop :=
  ∀ {ι : Type} (U : UFrame ι) [U.CI] {h : ι → Hub O}, (∀ i, Z (h i)) →
  ∀ (P : ∀ i, (h i).R.Bundle), (∀ i, (P i).rank = 1) →
    Tendsto (fun i => (P i).dAbs 0) U.f (𝓝 0) →
    ∃ k : Hub O, Z k ∧ ∃ (H : k.R.Spectator)
      (L : PlateLimit U h (fun i => (P i).gen) k H.obj.gen), L.Usc P H.obj

end

variable {P Q}

theorem PlateLimit.Usc.obtain_lower {L : PlateLimit U h (fun i => (P i).gen) k Q.gen}
    (usc : L.Usc P Q) {A : O.B} (p : ∀ i, (h i).Cut (P i).gen A)
    (f : ι → ℝ) {c : ℝ} (hf : Tendsto f U.f (𝓝 c))
    (hle : ∀ i, ↑(f i) ≤ (h i).d (P i) (p i)) :
    ∃ q, L.rel p q ∧ ↑c ≤ k.d Q q ∧
      limUnder U.f (fun i => (h i).d (P i) (p i)) ≤ k.d Q q := by
  let d := fun i => (h i).d (P i) (p i)
  have hd : Tendsto d U.f (𝓝 (U.ultra.map d).lim) := (U.ultra.map d).le_nhds_lim
  have lb := le_of_tendsto_of_tendsto'
    ((continuous_coe_real_ereal.tendsto _).comp hf) hd hle
  obtain ⟨q, rel, iq⟩ := usc p ((EReal.bot_lt_coe c).trans_le lb) hd
  exact ⟨q, rel, lb.trans iq, hd.limUnder_eq.le.trans iq⟩

theorem Hub.d_nonpos (H : k.R.Spectator) {A : O.B} (ha : Bundle.Neutral A)
    (p : k.Cut H.obj.gen A) : k.d H.obj p ≤ 0 :=
  (H.neutral.tensor ((k.strong.neutral_bundle_iff A).mpr ha)).nonpos p

variable {Z : Zone O}

theorem Zone.Portable.compact [Spectator.PriceAPI] [Trust O]
    (hc : Z.Portable) : Z.Compact := by
  intro I x ι U _ y zy xy
  obtain ⟨k, zk, H, L, usc⟩ := hc U zy (fun i => (y i).H.obj) (fun i => (y i).rank)
    (tendsto_const_nhds.congr fun i =>
      (((y i).H.obj.neutral_iff_dAbs).mp (y i).H.neutral).symm)
  have pass (A : O.B) (a : I A) :=
    usc (A := A) (fun i => (y i).seed a) (show (⊥ : EReal) < 0 from EReal.bot_lt_zero)
      (tendsto_const_nhds.congr fun i => Eq.symm ((y i).valid.clear a))
  choose s rel lb using pass
  have reach : Reach x k (H := H.obj.gen) (fun a => s _ a) :=
    Reach.limit L xy (fun a => rel _ a)
  let w : Run I := {
    toHub := k
    H := H
    seed a := s _ a
    valid := reach.valid fun a =>
      le_antisymm (Hub.d_nonpos H (x.valid.neutral a) _) (lb _ a)
  }
  have xw : x.To w := reach
  refine ⟨w, zk, xw, ⟨{
    rel := L.rel
    seed a := rel _ a
    pre := L.pre
    cyl := L.cyl
    inf := L.inf
    rank := L.rank
    obtain_limit := ?_
  }⟩⟩
  rintro A a p hp ⟨c, low⟩
  obtain ⟨q, rq, bq, lq⟩ := usc.obtain_lower p (fun _ => c) tendsto_const_nhds low
  refine ⟨q, w.mem_compat.mpr ⟨((EReal.bot_lt_coe c).trans_le bq).ne', ?_⟩, rq, lq⟩
  have fits (i : ι) := ((y i).mem_compat.mp (hp i)).2
  unfold Run.Fits
  rw [xw.plan_eq]
  refine L.fits (s := fun i => (y i).seed) (fun a => rel _ a) rq (fun i => ?_)
  rw [← (xy i).plan_eq]
  exact fits i

namespace Hub

variable {I : O.B → Type} {x : Run I} {l : Hub O} {P₀ : l.R.Bundle}
  {f : Tile.Sheet l.F I P₀.gen}

theorem Bankable.seed_rat (hf : l.Bankable P₀ x f) {A : O.B} (a : I A) :
    l.Rat P₀ (f a) :=
  ((EReal.bot_lt_coe _).trans_le (hf.pair_le a)).ne'

theorem coe_d {A : O.B} {p : l.Cut P₀.gen A} (hp : l.Rat P₀ p) :
    ↑(l.d P₀ p).toReal = l.d P₀ p :=
  EReal.coe_toReal (Bundle.d_ne_top _ _) hp

private theorem diff_nonneg (d : EReal → ℝ)
    (ht : 0 ≤ Slab.whole.diff d) (hn : ∀ v : Slab, v.diff d ≤ 0) (s : Slab) :
    0 ≤ s.diff d :=
  sub_nonneg.mpr (((sub_nonpos.mp (hn ⟨s.b, _, le_top⟩)).trans
    (sub_nonneg.mp ht)).trans (sub_nonpos.mp (hn ⟨_, s.a, bot_le⟩)))

/-- Having payments in the zone, make actual runs. -/
theorem cash_payments (hf : l.Bankable P₀ x f) (c : l.Account P₀)
    (pay : ∀ s, 0 < l.mass P₀ s →
      ∃ k, Z k ∧ ∃ H, Nonempty (Payment c x f s k H))
    (s : Slab) (hs : 0 < l.mass P₀ s) :
    ∃ y : Run I, Z y.toHub ∧
      ∃ g : Hub.Payment c x f s y.toHub y.H, (∀ {A : O.B} (i : I A), g.grade (f i) = y.seed i) := by
  obtain ⟨k, zk, H, ⟨g⟩⟩ := pay s hs
  suffices good : GoodSeeds k.m H fun i => g.grade (f i) from
    ⟨{ toHub := k, H := H, seed := _, valid := good }, zk, g, fun _ => rfl⟩
  refine g.reach.valid ?_
  intro A i
  have hi := hf.seed_rat i
  have ha := x.valid.neutral i
  have pos : 0 ≤ s.diff (c.reserve (f i)) := by
    apply diff_nonneg
    · refine le_trans (sub_nonneg.mpr ?_) (c.total _ hi)
      rw [← EReal.coe_le_coe_iff, coe_d hi]
      exact hf.pair_le i
    · intro v
      have : 0 ≤ l.mass P₀ v :=
        sub_nonneg.mpr (rk_mono (P₀.hn.geE_antitone v.le))
      rcases this.eq_or_lt with hv|hv
      · exact c.null v hv.symm _ hi
      · obtain ⟨j, -, K, ⟨g'⟩⟩ := pay v hv
        exact (g'.paid _ hi).trans (mul_nonpos_of_nonneg_of_nonpos hv.le
          (EReal.toReal_nonpos (d_nonpos K ha _)))
  refine le_antisymm (d_nonpos H ha _) ?_
  change 0 ≤ k.d H.obj _
  rw [← coe_d (g.rat _ hi), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact nonneg_of_mul_nonneg_right (pos.trans (g.paid _ hi)) hs

end Hub
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
