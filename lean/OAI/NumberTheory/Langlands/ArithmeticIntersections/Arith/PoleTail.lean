module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Tail control from pole distance; pole bounds via relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


open Filter

theorem Bridge.tendsto_dPlus' (b : Bridge p A B) {t : I → ℝ} {x : ℝ}
    (ht : Tendsto t U.f (𝓝 x)) :
    Tendsto (fun i => (A i).dPlus (t i)) U.f (𝓝 (B.dPlus x)) := by
  have := p.coherent
  have := p.coherent_src
  simpa only [Bundle.tiltSup_nil, EReal.tendsto_coe] using b.tendsto_tiltSup_nil ht

theorem Bridge.tendsto_escape' (b : Bridge p A B) {t : I → ℝ} {x : ℝ}
    (ht : Tendsto t U.f (𝓝 x)) :
    Tendsto (fun i => (A i).escape (t i)) U.f (𝓝 (B.escape x)) := by
  unfold Bundle.escape Bundle.dNeg
  exact (b.tendsto_dPlus' ht).add
    ((b.tendsto_dPlus' ht.neg).sub (b.tendsto_deg.sub (ht.neg.mul b.tendsto_rank)))

namespace Form

variable {P : S.G} {X Y : Form P} {ε : ℝ}

theorem d_le_of_edist (h : edist X Y < ENNReal.ofReal ε) (Z) :
    X.d Z ≤ Y.d Z + ε := by
  have t : edist X Y < ⊤ := h.trans ENNReal.ofReal_lt_top
  exact (d_le_add_pole t Z).trans (add_le_add le_rfl
    (EReal.coe_le_coe (ENNReal.toReal_lt_of_lt_ofReal
      ((pole_aid_le_edist ..).trans_lt h)).le))

variable [Coherent S]


theorem dPlus_le_of_edist (h : edist X Y < ENNReal.ofReal ε) (t) :
    X.rep.dPlus t ≤ Y.rep.dPlus t + ε := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← Bundle.tiltSup_nil, Bundle.tiltSup_nil_eq]
  refine iSup_le fun Z => le_trans (EReal.sub_le_sub (d_le_of_edist h Z) le_rfl) ?_
  rw [sub_eq_add_neg,add_right_comm]
  exact add_le_add (Y.rep.net_le_dPlus t Z) le_rfl

theorem escape_le_of_edist (h : edist X Y < ENNReal.ofReal ε) (t) :
    X.rep.escape t ≤ Y.rep.escape t + 3 * ε := by
  have hd : Y.rep.deg ≤ X.rep.deg + ε := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← Bundle.d_top, ← Bundle.d_top]
    exact d_le_of_edist ((edist_comm Y X).trans_lt h) ⊤
  unfold Bundle.escape Bundle.dNeg
  have hr : X.rep.rank = Y.rep.rank := rfl
  rw [hr]
  linarith [dPlus_le_of_edist h t,dPlus_le_of_edist h (-t)]

end Form

namespace Bundle

/-- Upper bound on pole of a relation. -/
def PoleLE (B D : S.Bundle) (r : RelA B.gen D.gen) (ε : ℝ) : Prop :=
  ↑(B.deg - ε) ≤ (B.bip D).d r.sb

theorem poleLE_asRel (B D : S.Bundle) (f : Mor B.gen D.gen) {ε : ℝ} (hε : 0 ≤ ε) :
    B.PoleLE D f.asRel ε ↔ B.form.pole D.form f ≤ ENNReal.ofReal ε := by
  rw [PoleLE, RelA.sb_asRel, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left (by simpa), Form.coe_pole, Bundle.bip_form,
    Bundle.d_form, Bundle.deg_form, EReal.coe_sub,
    EReal.sub_le_iff_le_add (by simp) (by simp), EReal.sub_le_iff_le_add (by simp) (by simp)]
  rw [add_comm]

end Bundle

namespace Bridge

section

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle} (a : Bridge p A B) (c : Bridge p C D)
  {r : ∀ i, RelA (A i).gen (C i).gen} {ε : ℝ}
  (h : ∀ᶠ i in U.f, (A i).PoleLE (C i) (r i) ε)

include a h

private theorem control (d : ℝ) (hd : d < B.deg - ε) :
    ∀ᶠ i in U.f, (d : EReal) ≤ ((A i).bip (C i)).d (r i).sb := by
  filter_upwards [h, (a.tendsto_deg.sub_const ε).eventually_const_le hd] with i t l
  exact (EReal.coe_le_coe l).trans t

theorem exists_rel_poleLE : ∃ z, a.Rel c r z := by
  obtain ⟨d,hd⟩ := exists_lt (B.deg - ε)
  obtain ⟨Y,g⟩ := (a.bip c).exists_Cut_of_tight (tight_of_bdd _ d (control a h d hd))
  exact ⟨RelA.ofSb Y,⟨by rw [RelA.sb_ofSb]; exact g⟩⟩

theorem rel_poleLE {z} (g : a.Rel c r z) : B.PoleLE D z ε := by
  rw [Bundle.PoleLE]
  by_contra! hn
  obtain ⟨d,hl,hd⟩ := EReal.exists_between_coe_real hn

  exact hl.not_ge (g.cut.le_d (control a h d (EReal.coe_lt_coe_iff.mp hd)))

end

/-- Choose relations realizing a graph, with eventual pole bounds. -/
theorem exists_graph {A C : ∀ i, (R i).Bundle} {B D : T.Bundle} {l : ALim U R s}
    (a : Bridge l.pass A B) (c : Bridge l.pass C D) (f : Mor B.gen D.gen) :
    ∃ r, a.Rel c r f.asRel ∧ ∀ ε : ℝ, 0 < ε →
      B.form.pole D.form f ≤ ENNReal.ofReal ε →
      ∀ᶠ i in U.f, (A i).PoleLE (C i) (r i) (2 * ε) := by
  obtain ⟨_,t⟩ := (a.bip c).exists_Cut f.asRel.sb
  obtain ⟨X,h,g⟩ := t.lower
  refine ⟨fun i => RelA.ofSb (X i),⟨by simpa⟩,fun ε he k => ?_⟩
  have H := (B.poleLE_asRel D f he.le).mpr k
  have z := EReal.tendsto_coe.mpr (a.tendsto_deg.sub_const (2 * ε))
  have hn : (↑(B.deg - 2 * ε) : EReal) < (B.bip D).d f.asRel.sb :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (show B.deg - 2 * ε < B.deg - ε by linarith)) H
  filter_upwards [z.eventually_lt g hn] with i ki
  rw [Bundle.PoleLE, RelA.sb_ofSb]
  exact ki.le

end Bridge

theorem Bundle.edist_reframe_le {P : S.G} (X : Form P) (D : S.Bundle)
    (e : IsoA P D.gen) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : X.rep.PoleLE D e.hom.asRel δ) (k : D.PoleLE X.rep e.inv.asRel δ) :
    edist X (D.form.reframe e.symm) ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
  rw [Bundle.poleLE_asRel _ _ _ hδ, Form.form_rep] at h k
  rw [Form.edist_eq, ← e.hom_inv]
  refine add_le_add ((X.pole_seq D.form _ _ _).trans ?_) ((Form.pole_seq _ D.form X _ _).trans ?_)
  · have t := Form.pole_eq_zero.mpr (D.form.integral_reframe_hom e.symm)
    simpa using (add_le_add h t.le)
  · have t := Form.pole_eq_zero.mpr (D.form.integral_reframe_inv e.symm)
    simpa using (add_le_add t.le k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
