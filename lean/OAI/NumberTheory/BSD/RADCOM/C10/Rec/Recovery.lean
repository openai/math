module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Witness
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Reading
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit

/-!
# Recovery

Approximate witnesses in a weak realization model give, by compactness,
a minorizing form in contact at the axes. The same argument applies after
any change of probes; thus the form agrees everywhere by frame rigidity.
Specialize to the weak model from a run at each visible cut, then realize
the witnesses using cofinality.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology QMat

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  {G : Sheet} [G.Length] {A : G.Cut}

namespace Run

def Limit (r : Run s Ω a G.Cut) (A : G.Cut) (Q : HMat D) : Prop :=
  ∃ (q : ℕ → HMat D) (ε : ℕ → ℝ), (∀ n, r.Witness A (q n) (ε n)) ∧
    Tendsto q atTop (𝓝 Q) ∧ Tendsto ε atTop (𝓝 0)

variable {r : Run s Ω a G.Cut} {Q : HMat D} {h : QCol D → Deg G.Cut ℝ}

lemma Model.exists_limit [s.Law] [s.WingLift] [s.Freeze]
    [Fintype D] [Nonempty D] [Finite C] (hr : r.Model h A)
    (ha : ∀ d, (h (unitCol d)).Reg A) :
    ∃ Q, r.Limit A Q ∧ ∑ d, (h (unitCol d)).deg A ≤ Q.tr := by
  obtain ⟨ε, haε, hpε, htε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hw ht using fun n => hr.exists_witness ha (hpε n)
  let t := ∑ d, (h (unitCol d)).deg A
  have hb (n) : q n ∈ Metric.closedBall 0 (ε 0 - t) := by
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_neg]
    apply (HMat.norm_le_tr (neg_nonneg.mpr (hw n).nonpos)).trans
    rw [HMat.tr_neg]
    unfold t
    linarith only [ht n, haε.antitone (Nat.zero_le n)]
  obtain ⟨Q, -, φ, hφ, hQ⟩ := (isCompact_closedBall ..).tendsto_subseq hb
  have ht' := htε.comp hφ.tendsto_atTop
  refine ⟨Q, ⟨_, _, fun n => hw (φ n), hQ, ht'⟩, ?_⟩
  exact (sub_zero t).symm.trans_le (le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub ht') ((HMat.continuous_tr.tendsto Q).comp hQ)
    (fun n => ht (φ n)))

lemma Witness.realize [s.Law] {ε : ℝ} {R : Reading D G.Cut} {host}
    (hw : r.Witness A Q ε) (hr : r.Law R host) :
    ∃ (i : r.Idx) (U : (r.stage i).Tpl),
      (r.stage i).Strong 0 U Q ∧ dist (r.eval i U) A ≤ ε := by
  obtain ⟨i, U, T, e, V, hs, hd⟩ := hw
  obtain ⟨j, e', he⟩ := hr.cofinal i e
  have h := (r.stage j).zero_mem_dom
  refine ⟨j, _, hs.lift e' h, (dist_triangle _ (r.eval i U) _).trans ?_⟩
  refine Eq.trans_le ?_ hd
  rw [← he, e.trans_lift, Sheet.Cut.dist_eq, hr.d1_eq, e'.dist_lift h, add_comm]

end Run

lemma tendsto_quad {Q : HMat D} {q : ℕ → HMat D}
    (hq : Tendsto q atTop (𝓝 Q)) (x : QCol D) :
    Tendsto (fun n => (q n).quad x) atTop (𝓝 (Q.quad x)) := by
  simp only [← HMat.inner_cov]
  exact hq.inner tendsto_const_nhds

variable {R : Reading D G.Cut} {host : G.Cut}

lemma tendsto_q_of_minor [Finite D] (hr : R.Law host) (ha : R.OK A)
    {b : ℕ → G.Cut} {q : ℕ → HMat D} (hb : ∀ n, R.OK (b n))
    (hm : ∀ n x, (q n).quad x ≤ (R.h x).deg (b n))
    (htb : Tendsto b atTop (𝓝 A)) (htq : Tendsto q atTop (𝓝 (R.q A))) :
    Tendsto (fun n => R.q (b n)) atTop (𝓝 (R.q A)) := by
  have hle (n) : q n ≤ R.q (b n) :=
    HMat.le_iff.mpr fun x => (hm n x).trans_eq (hr.quadratic (hb n) x).symm
  have hquad (x) :
      Tendsto (fun n => (R.q (b n)).quad x) atTop (𝓝 ((R.q A).quad x)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      exact ((tendsto_quad htq x).eventually (lt_mem_nhds hc)).mono fun n hcn =>
        lt_of_lt_of_le hcn (HMat.le_iff.mp (hle n) x)
    · intro c hc
      rw [hr.quadratic ha] at hc
      filter_upwards [htb.eventually ((hr.full x).usc.eventually fun _ => hc)] with n h
      rw [hr.quadratic (hb n)]
      exact h ((hb n).reg x)
  have htr : Tendsto (fun n => (R.q (b n)).tr) atTop (𝓝 (R.q A).tr) := by
    let := Fintype.ofFinite D
    simp only [HMat.tr_fintype, ← HMat.quad_unitCol]
    exact tendsto_finsetSum _ fun i _ => hquad _
  have hd : Tendsto (fun n => R.q (b n) - q n) atTop (𝓝 0) := by
    apply squeeze_zero_norm fun n => HMat.norm_le_tr (sub_nonneg.mpr (hle n))
    simpa [HMat.tr_sub, Function.comp_def] using
      htr.sub ((HMat.continuous_tr.tendsto _).comp htq)
  simpa using hd.add htq

namespace Run

variable {r : Run s Ω a G.Cut} {Q : HMat D} {h : QCol D → Deg G.Cut ℝ}
variable [s.Law]

lemma Law.model (hr : r.Law R host) (ha : R.Visible A) : r.Model R.h A where
  nonpos := hr.deg_nonpos
  cost_limit := (hr.full _).tendsto_pinCost_diag
  cost_detect hk :=
    let ⟨h, h'⟩ := (hr.full _).closedLaw.pinCost_diag_le_iff.mp hk
    ⟨h, neg_le_neg_iff.mp h'⟩
  dist_eq i U V := (hr.d1_eq i U V).symm
  flat i U x _ ht := by
    rw [← hr.pin i U x ht ht]
    exact (hr.full x).feasible.abs_sub_pinCost_diag_le ht _ _
  nonempty := hr.nonempty
  fine i _ hε := by
    obtain ⟨_, ⟨k, V, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hr.dense ha) _ hε
    obtain ⟨j, hij, e, he⟩ := hr.directed i k
    exact ⟨j, e.lift V, hij, by rw [he, dist_comm]; exact hd⟩

variable [s.CostLimit]

lemma Witness.bound {ε} (hw : r.Witness A Q ε) (hr : r.Model h A)
    (x) {t : ℝ} (ht : 0 ≤ t) :
    (h x).pinCost A t t ≤ -Q.quad x + t * ε := by
  obtain ⟨i, U, T, e, V, hs, hd⟩ := hw
  have h := T.zero_mem_dom
  have hw := T.abs_F_sub_le h x V (e.lift U) ht ht
  rw [max_self, e.F_lift h x U ht ht] at hw
  linear_combination
    (abs_sub_le_iff.mp hw).2 +
    (abs_sub_le_iff.mp (hr.flat i U x ht)).2 +
    T.F_le_neg_h h x V ht ht + hs.le_h h x + t * hd

lemma Limit.minor (hl : r.Limit A Q) (hr : r.Model h A)
    (x) : (h x).Reg A ∧ Q.quad x ≤ (h x).deg A := by
  obtain ⟨q, ε, hw, hq, hε⟩ := hl
  apply hr.cost_detect
  intro t ht
  have hi := ge_of_tendsto' ((tendsto_quad hq x).neg.add (hε.const_mul t))
    (fun n => (hw n).bound hr x ht)
  simpa using hi

variable [s.WingLift] [s.Freeze] [Finite D] [Nonempty D] [Finite C]

lemma Model.exists_contact (hr : r.Model h A) (ha : ∀ d, (h (unitCol d)).Reg A) :
    ∃ Q, r.Limit A Q ∧ Contact (fun x => (h x).deg A) Q := by
  let := Fintype.ofFinite D
  obtain ⟨Q, hl, ht⟩ := hr.exists_limit ha
  have hm (x) := (hl.minor hr x).2
  refine ⟨Q, hl, hm, fun d => ?_⟩
  simp only [HMat.tr_fintype, ← HMat.quad_unitCol] at ht
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hm (unitCol i))).mp
    ((Finset.sum_le_sum (fun i _ => hm (unitCol i))).antisymm ht) d (Finset.mem_univ _)

lemma Model.complete (hr : r.Model h A) (ha : ∀ d, (h (unitCol d)).Reg A) :
    (∀ x, (h x).Reg A) ∧
      ∃ Q, r.Limit A Q ∧ ∀ x, Q.quad x = (h x).deg A := by
  obtain ⟨Q, hl, hc⟩ := hr.exists_contact ha
  have hreg (x) := (hl.minor hr x).1
  have hz : (h 0).deg A = 0 :=
    (hr.nonpos (hreg 0)).antisymm (by simpa using hc.minor 0)
  refine ⟨hreg, Q, hl, hc.eq hz ?_⟩
  intro E _ _ M
  obtain ⟨Q', -, hc'⟩ := (hr.reprobe M).exists_contact (fun _ => hreg _)
  exact ⟨Q', hc'⟩

lemma recovery (hr : r.Law R host) : r.Recovery R host := by
  have hq {A} (ha : R.OK A) :
      r.Limit A (R.q A) ∧ ∀ x, (R.q A).quad x = (R.h x).deg A := by
    obtain ⟨Q, hl, he⟩ := ((hr.model ha.visible).complete (fun _ => ha.reg _)).2
    rw [Reading.q_eq he]
    exact ⟨hl, he⟩
  have hin : R.Law host := {
    toInput := hr.toInput
    quadratic := fun _ ha => (hq ha).2
    dense ha := by
      refine closure_mono ?_ (hr.dense ha)
      rintro _ ⟨i, U, rfl⟩
      exact hr.ok i U
  }
  refine {
    toLaw := hin
    ok := hr.ok
    deg := hr.deg
    of_axes := fun ha ha' => ⟨ha, ((hr.model ha).complete ha').1⟩
    recover := ?_
  }
  intro A ha
  obtain ⟨q, ε, hw, ht, hε⟩ := (hq ha).1
  choose i t hs hd using fun n => (hw n).realize hr
  have ht' := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hd hε)
  refine ⟨i, t, q, hs, ht', ht,
    tendsto_q_of_minor hin ha (fun n => hr.ok _ _) ?_ ht' ht⟩
  intro n x
  rw [hr.deg]
  exact (hs n).le_h (r.stage _).zero_mem_dom x

end Run

public theorem recoveryService [FreezeService] : RecoveryService where
  out s _ _ _ := by
    have := FreezeService.out s
    exact ⟨Run.recovery⟩

end OAI.NumberTheory.BSD.RADCOM.C10
