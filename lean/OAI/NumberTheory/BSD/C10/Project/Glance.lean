module
public import OAI.NumberTheory.BSD.C10.Project.CapFinite
public import OAI.NumberTheory.BSD.C11.B.QDegree
import OAI.NumberTheory.BSD.C10.Project.Cone

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Project

open QHerm

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {L : Type*} [RankLat L]

variable (W : QCol I → ℝ → Penalty L → ℝ)

/-- Approximate recovery inequalities at a list of probes `Y`. -/
structure Glance (a : L) (Y : Matrix I J ℍ) (e : ℝ) (Q : QHerm J) : Prop where
  nonpos : Q ≤ 0
  trace : (∑ j, -capSup len (W (Y * QCol.e j)) a) - e ≤ Q.trace
  eval (x : QCol J) (u : ℝ) (hu : 0 ≤ u) :
    Q.eval x ≤ -capCost len (W (Y * x)) a u u + u * e

namespace Glance

variable (a : L) (Y : Matrix I J ℍ)

omit [Fintype I] in
theorem closed : IsClosed {z : ℝ × QHerm J | Glance W a Y z.1 z.2} := by
  have h (e : ℝ) (Q : QHerm J) : Glance W a Y e Q ↔ Q ≤ 0 ∧
      (∑ j, -capSup len (W (Y * QCol.e j)) a) - e ≤ Q.trace ∧
      ∀ x : QCol J, ∀ u : ℝ, 0 ≤ u →
        Q.eval x ≤ -capCost len (W (Y * x)) a u u + u * e :=
    ⟨fun h => ⟨h.nonpos, h.trace, h.eval⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [h, ofPred_and, ofPred_forall]
  refine (isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le (continuous_const.sub continuous_fst) (continuous_trace.comp continuous_snd)).inter
      (isClosed_iInter fun x => isClosed_iInter fun u => isClosed_iInter fun hu => ?_))
  exact isClosed_le (by fun_prop) (continuous_const.add (continuous_const.mul continuous_fst))

omit [Fintype I] in
theorem eventually {s : Set (QHerm J)} (hs : IsOpen s)
    (h : ∀ Q, Glance W a Y 0 Q → Q ∈ s) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ Q, Glance W a Y e Q → Q ∈ s := by
  obtain ⟨u, v, hu, -, hu0, hv, H⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (pd_one.isCompact_cut (0 : QHerm J) ((∑ j, -capSup len (W (Y * QCol.e j)) a) - 1))
    (((closed W a Y).isOpen_compl).union (hs.preimage continuous_snd))
    (by
      rintro ⟨e, Q⟩ ⟨(rfl : e = 0), -⟩
      exact (em (Glance W a Y 0 Q)).symm.imp_right (h Q))
  filter_upwards [hu.mem_nhds (hu0 rfl), ge_mem_nhds zero_lt_one] with e he he' Q hQ
  have hvQ : Q ∈ v := hv ⟨hQ.nonpos, by
    rw [inner_one]
    exact (sub_le_sub_left he' _).trans hQ.trace⟩
  exact (H (a := (e, Q)) ⟨he, hvQ⟩).resolve_left (fun hn => hn hQ)

omit [Fintype I] in
theorem exact_of_pos (h : ∀ e, 0 < e → ∃ Q, Glance W a Y e Q) :
    ∃ Q, Glance W a Y 0 Q := by
  by_contra! hn
  obtain ⟨e, he, h'⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and
    ((eventually W a Y isOpen_empty hn).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨Q, hQ⟩ := h e he
  exact h' Q hQ

variable {W a Y} {Q : QHerm J}

omit [Fintype I] in
theorem finite (h : Glance W a Y 0 Q) (x : QCol J) :
    CapFinite len (W (Y * x)) a :=
  ⟨-Q.eval x, fun u hu => le_neg_of_le_neg (by simpa using h.eval x u hu)⟩

omit [Fintype I] in
theorem le (h : Glance W a Y 0 Q) (x : QCol J) :
    Q.eval x ≤ -capSup len (W (Y * x)) a :=
  le_neg_of_le_neg (capSup_le (fun u hu => le_neg_of_le_neg (by simpa using h.eval x u hu)))

end Glance

variable [DecidableEq I]

/-- Approximate recovery hypothesis on visible cuts. -/
structure CanRecover (vis : L → Prop) : Prop where
  pressure (x : QCol I) : PressureOK len (W x)
  bot : vis ⊥
  top : vis ⊤
  inf {a b} : vis a → vis b → vis (a ⊓ b)
  sup {a b} : vis a → vis b → vis (a ⊔ b)
  glance {a} (ha : vis a) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      (Y : Matrix I J ℍ)
      (hy : ∀ j, CapFinite len (W (Y * QCol.e j)) a)
      (e : ℝ) (he : 0 < e) :
    ∃ Q, Glance W a Y e Q

/-- The vertical degree records regularity and degrees via caps. -/
structure Records (vis : L → Prop) (D : QDegree I L) : Prop where
  reg (a) : D.reg a ↔ vis a ∧ ∀ i, CapFinite len (W (QCol.e i)) a
  finite {a} : D.reg a → ∀ x, CapFinite len (W x) a
  eval {a} : D.reg a → ∀ x, (D.d a).eval x = -capSup len (W x) a

variable {W} {vis : L → Prop}

namespace CanRecover

variable (h : CanRecover W vis) {a : L}

include h

theorem eval (ha : vis a) {Q : QHerm I} (hq : Glance W a 1 0 Q) (x : QCol I) :
    Q.eval x = -capSup len (W x) a := by
  refine eq_minorant (h := fun z => -capSup len (W z) a)
    (fun z => by simpa using hq.le z)
    (by simpa using hq.trace) ?_ x
  intro Y
  obtain ⟨P, hP⟩ := Glance.exact_of_pos W a Y
    (h.glance ha Y (fun j => by simpa using hq.finite (Y * QCol.e j)))
  exact ⟨P, hP.nonpos, hP.le, by simpa using hP.trace⟩

theorem exists_records [Nonempty I] :
    ∃ D : QDegree I L, Records W vis D := by
  let reg a := vis a ∧ ∀ i, CapFinite len (W (QCol.e i)) a
  have rb : reg ⊥ := ⟨h.bot, fun _ => .bot (h.pressure _)⟩
  have rt : reg ⊤ := ⟨h.top, fun _ => .top (h.pressure _)⟩
  have ri {a b} (ha : reg a) (hb : reg b) : reg (a ⊓ b) :=
    ⟨h.inf ha.1 hb.1, fun i => (ha.2 i).inf (h.pressure _) (hb.2 i)⟩
  have rs {a b} (ha : reg a) (hb : reg b) : reg (a ⊔ b) :=
    ⟨h.sup ha.1 hb.1, fun i => (ha.2 i).sup (h.pressure _) (hb.2 i)⟩
  have H (a) (ha : reg a) : ∃ Q : QHerm I, Glance W a 1 0 Q :=
    Glance.exact_of_pos _ _ _ (h.glance ha.1 1 (by simpa using ha.2))
  choose! d hd using H
  have finite {a} (ha : reg a) (x) : CapFinite len (W x) a := by
    simpa using (hd a ha).finite x
  have e {a} (ha : reg a) := h.eval ha.1 (hd a ha)
  refine ⟨.of reg d rb rt ri rs (ext_eval fun x => ?_) ?_
    ⟨0, fun a ha => (hd a ha).nonpos⟩, ⟨fun _ => Iff.rfl, finite, ?_⟩⟩
  · rw [e rb, capSup_bot (h.pressure x), neg_zero, eval_zero]
  · intro a b ha hb x
    rw [eval_add, eval_add, e ha, e hb, e (ri ha hb), e (rs ha hb), ← neg_add, ← neg_add]
    exact neg_le_neg ((finite ha x).submod (h.pressure _) (finite hb x))
  · intro a ha x
    change reg a at ha
    rw [QDegree.d_of ha, e ha]

end CanRecover

namespace Records

variable {D : QDegree I L} {a b : L} (hr : Records W vis D)

include hr

/-- Vertical degree at a neighboring regular cut also yields an approximate
glance, if it dominates a glanced matrix. -/
theorem glance_of_le (h : CanRecover W vis) {e : ℝ} {Q : QHerm I}
    (hq : Glance W a 1 e Q) (hb : D.reg b)
    (hd : dist b a ≤ e) (hle : Q ≤ D.d b) :
    Glance W a 1 e (D.d b) where
  nonpos := by
    intro x
    rw [eval_zero, hr.eval hb]
    exact neg_nonpos.mpr ((hr.finite hb x).nonneg (h.pressure x))
  trace := hq.trace.trans (trace_le hle)
  eval x u hu := by
    rw [Matrix.one_mul, hr.eval hb]
    have hdiff := (lipschitz_capCost (h.pressure x) hu).dist_le_mul a b
    rw [Real.dist_eq, dist_comm a b] at hdiff
    have hdiff' := (le_abs_self _).trans (hdiff.trans
      (mul_le_mul_of_nonneg_left hd hu))
    rw [← sub_le_iff_le_add', sub_neg_eq_add, neg_add_eq_sub]
    exact (sub_le_sub le_rfl ((hr.finite hb x).le hu)).trans hdiff'

/-- Small recovery errors force every glanced matrix near vertical degree. -/
theorem exists_small (h : CanRecover W vis) (ha : D.reg a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ Ioo 0 ε, ∀ Q : QHerm I, Glance W a 1 e Q → dist Q (D.d a) < ε := by
  have ht := Glance.eventually W a (1 : Matrix I I ℍ)
    (s := Metric.ball (D.d a) ε) Metric.isOpen_ball
    (fun Q hq => by
      have e := ext_eval fun x =>
        (h.eval ((hr.reg a).mp ha).1 hq x).trans (hr.eval ha x).symm
      exact e.symm ▸ Metric.mem_ball_self hε)
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists

end Records

end OAI.NumberTheory.BSD.C10.Project
