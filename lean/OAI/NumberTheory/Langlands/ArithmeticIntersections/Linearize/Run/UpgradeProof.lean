module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
import OAI.NumberTheory.Langlands.RunMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.WireSys.Emb.EmbTopology
import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Proof of the price upgrade

We have exact compactness by ultralimits. Conditioning to exact child
trials follows from ultralimits of approximate tickets. We apply
`Elim.Criterion` with all rational cuts as compatible cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run

open Elim
open Filter Topology

variable {C : Ac.{0}} [Tensor C] {W : WireSys C} {S : Symbols C} {I : Initial S W}
  {A B : C} {T : Run I 0}

namespace Pulse

variable {a : T.Pulse A}

theorem Stable.covered (ul : HasUL C) (h : a.Stable) (s : Slab) :
    a.Covered s 0 := by
  intro hs
  obtain ⟨ε, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let k (i : ℕ) : a.Ticket s (ε i) := (h.covered_pos (pos i) s hs).some
  have small := lim.mono_left UFrame.omega_le_atTop
  obtain ⟨m⟩ := exists_UL ul _ (fun i => (k i).U) small
  exact ⟨{
    U := m.run
    cut z := m.q.cls (fun i => (k i).cut z)
    mono hz := m.q.cls_le (.of_forall fun i => (k i).mono hz)
    old q := m.q.cls_congr (.of_forall fun i => (k i).old q)
    pre f p := (m.q.cls_le (.of_forall fun i => (k i).pre f p)).trans_eq (m.q.cls_pre f _)
    cyl Z p := (m.q.cls_congr (.of_forall fun i => (k i).cyl Z p)).trans (m.q.cls_cyl Z _)
    rank z := tendsto_nhds_unique ((m.q.tendsto_rk _).const_mul _)
      (tendsto_const_nhds.congr fun i => ((k i).rank z).symm)
    pay y z hz := by
      have tn := ((small.mul_const (a.share z s)).const_sub
        (s.diff (a.reserve y z))).div_const (a.mass s)
      have lb := m.lower y (fun i => (k i).cut z) (EReal.tendsto_coe.mpr tn)
        (.of_forall fun i => by
          obtain ⟨ok, hpay⟩ := (k i).pay y z hz
          exact (EReal.coe_le_coe_iff.mpr ((div_le_iff₀' hs).mpr hpay)).trans_eq
            (EReal.coe_toReal (Degree.ne_top _ _) ok))
      have ok := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) lb
      refine ⟨ok, (div_le_iff₀' hs).mp ?_⟩
      exact EReal.coe_le_coe_iff.mp (lb.trans_eq (EReal.coe_toReal (m.ne_top _ _) ok).symm)
  }⟩
end Pulse

theorem narrowTest (T : Run I 0) : NarrowTest T.price := by
  intro U A p K test B q hq
  obtain ⟨x, hx⟩ := I.N_exists B
  obtain ⟨ε, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have lt (i) : (T.price.degree x).hn.InRange 0 (0 + ε i) := by
    change (T.D x).hn.InRange _ _
    rw [(T.neutral hx).hn_eq_zero, zero_add]
    exact ⟨le_rfl, Score.constant_mono (pos i).le⟩
  simpa using ge_of_tendsto' ((lim.const_mul K).mul_const (T.V.mass B))
    (fun i => test (ε i) (pos i) x 0 (lt i) q hq)

def trial (T : Run I 0) : Trial S (fun A => {p : W.pred A // I.P.Rational p}) T.V where
  price := T.price
  compat := T.price.rational
  rational := id
  seed i := T.e i.val
  seed_mem i := T.old_rat i.property
  discrepancy_seed _ i := T.V.discrepancy_eq_zero_iff.mpr (T.even i.val _)
  hn_mem x J _ := T.price.rational_hn_ge x J
  narrow := T.narrowTest

def UL.limit {ι : Type} {U : UFrame ι} [U.CI] {f : ι → Run I 0}
    (m : UL (ε := fun _ => 0) U f) :
    Trial.Limit U (fun i => (f i).trial) m.run.trial where
  rel p q := m.q.cls p = q
  seed _ := rfl
  pre g _ _ h := by subst h; exact m.q.cls_pre g _
  cyl B _ _ h := by subst h; exact m.q.cls_cyl B _
  inf h h' := by subst h; subst h'; exact m.q.cls_inf _ _
  rank h := by subst h; exact m.q.tendsto_rk _
  obtain_limit x p _ lb := by
    obtain ⟨_, lb⟩ := lb
    obtain ⟨_, hc, tc⟩ := m.upper x p
    refine ⟨_, ?_, rfl, tc.limUnder_eq.trans_le hc⟩
    exact (m.run.price.rational_iff x _).mpr
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ((ge_of_tendsto' tc lb).trans hc))

def pulse (b : Pivot T.trial A) : T.Pulse A :=
  ⟨b.label, b.tilt⟩

theorem stable (b : Pivot T.trial A) (h : Stable trial b) : (pulse b).Stable := by
  intro U f old lower
  refine h U f {
    degree := fun x _ _ => lower x _
    seed := fun _ => old _
    mem := fun hp => ne_bot_of_le_ne_bot hp (lower _ _)
  }

def budget (b : Pivot T.trial A) : b.Budget where
  reserve := (pulse b).reserve
  total x z _ := ((pulse b).total x z).ge
  null _ hs x z _ := ((pulse b).reserve_zero hs x z).le

def child (b : Pivot T.trial A) (s : Slab) (k : (pulse b).Ticket s 0) :
    Pivot.Child (budget b) s k.U.trial where
  grade := k.cut
  rational z hz := (k.pay _ z hz).1
  mono _ _ h := k.mono h
  pay x z hz := by
    have h := (k.pay x z hz).2
    rw [zero_mul, sub_zero] at h
    exact h
  rank z _ := k.rank z
  mem hp := (k.pay _ _ (T.price.rational.lcyl A hp)).1
  seed _ := (k.old _).le
  pre f p _ := k.pre f p
  cyl A' p _ := (k.cyl A' p).le

theorem optimizable (ul : HasUL C) : Optimizable (trial (I := I)) where
  exists_trial := ⟨I.start⟩
  mass_eq T U A := (T.mass_eq A).trans (U.mass_eq A).symm
  compact U _ f := by
    obtain ⟨m⟩ := exists_UL ul U (ε := fun _ => 0) f tendsto_const_nhds
    exact ⟨_, ⟨m.limit⟩⟩
  condition T _ b h := by
    refine ⟨budget b, fun s hs => ?_⟩
    obtain ⟨k⟩ := (stable b h).covered ul s hs
    exact ⟨_, ⟨child b s k⟩⟩

public theorem upgradeAPI_of [Criterion] (ul : ∀ (C : Ac.{0}) [Tensor C], HasUL C) :
    UpgradeAPI where
  upgrade {C} _ _ W I := by
    obtain ⟨T, U, _, h⟩ := Criterion.exists_full _ (optimizable (I := I) (ul C))
    have mem {A} (p : W.pred A) : U.mem (T.e p) :=
      (U.metricClosed_of_complete A).preimage T.e.continuous |>.closure_subset
        (closure_mono (fun _ hp => h.seed ⟨_, hp⟩) (I.denseRat A p))
    exact ⟨U.sys, inferInstance, T.price.restrict U.incl, U.lift T.e mem, {
      lower := T.lower
      total := T.total
      change := T.change
      neutral := fun hx => ⟨fun p => (T.neutral hx).1 (U.incl p), (T.neutral hx).2⟩
    }, h.full⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run
