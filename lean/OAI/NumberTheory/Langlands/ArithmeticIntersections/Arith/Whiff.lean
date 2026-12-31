module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PoleTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-! # Changing bridge through vanishing reframe -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

variable (e : ∀ i, IsoA (A i).gen (B i).gen)

def Whiff (U : UFrame I) (A B : ∀ i, (R i).Bundle) (e : ∀ i, IsoA (A i).gen (B i).gen) : Prop :=
  Tendsto (fun i => edist ((A i).form.reframe (e i)) (B i).form) U.f (𝓝 0)

variable {e}

namespace Whiff

lemma symm (h : Whiff U A B e) : Whiff U B A (fun i => (e i).symm) := by
  refine h.congr fun i => ?_
  rw [← Form.edist_reframe _ _ (e i).symm, edist_comm, ← Form.reframe_trans]
  simp

private lemma charge {S : Arith} [S.Coherent] (M : S.Bundle) {x : S.G} (u : IsoA M.gen x) (t) :
    (M.form.reframe u).rep.escape t = M.escape t := by
  let N := (M.form.reframe u).rep
  have h : M.form.reframe u = N.form := (Form.form_rep _).symm
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at h
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := h
  let i : IsoA M.obj N.obj := ⟨f,g, M.map_injective M (by
    rw [Bundle.map_seq (B := N), hf,hg, Bundle.map_aid, u.hom_inv]),
    N.map_injective N (by
    rw [Bundle.map_seq (B := M), hg,hf, Bundle.map_aid, u.inv_hom]; rfl)⟩
  exact congrArg₂ (· + ·) (M.dPlus_iso N i t).symm (M.dNeg_iso N i _).symm

lemma ui [∀ i, (R i).Coherent] (h : Whiff U A B e) (u : UI U A) : UI U B := by
  obtain ⟨c,k⟩ := u.rank
  refine UI.of_escape ⟨c,k.mono fun i h => ((R i).rank_iso (e i)).ge.trans h⟩ ?_
  intro ε he
  obtain ⟨t,ht⟩ := (u.eventually_escape (ε/2) (by positivity)).exists
  have pos : 0 < ENNReal.ofReal (ε/6) := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨t,(ht.and (h.eventually (gt_mem_nhds pos))).mono ?_⟩
  rintro i ⟨hi,lo⟩
  have g : ((B i).form.reframe (.refl _)).rep.escape t ≤
      ((A i).form.reframe (e i)).rep.escape t + 3 * (ε/6) :=
    Form.escape_le_of_edist (by rw [Form.reframe_refl,edist_comm]; exact lo) _
  rw [charge,charge] at g
  linarith

lemma liftable (h : Whiff U A B e) : Liftable U A B (fun i => (e i).hom.asRel) := by
  constructor
  · simp
    refine tendsto_const_nhds.congr fun i => Eq.symm ?_
    simpa only [Length.sb_top, add_eq_left] using! (len _).sb_add_quot (⊤ : Sb (A i).gen)
  · simp
    exact tendsto_const_nhds.congr fun i => ((len _).sb_bot (B i).gen).symm
  · have w : Tendsto (fun i => (A i).form.pole (B i).form (e i).hom) U.f (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
      intro i
      dsimp only
      rw [← Mor.seq_aid (e i).hom]
      apply (Form.pole_seq _ ((A i).form.reframe (e i)) ..).trans
      rw [Form.pole_eq_zero.mpr ((A i).form.integral_reframe_hom (e i)),zero_add]
      exact Form.pole_aid_le_edist ..
    have v := (EReal.tendsto_coe_ennreal.mpr w).neg
    rw [EReal.coe_ennreal_zero, neg_zero] at v
    refine v.congr fun i => ?_
    rw [Form.coe_pole, Bundle.bip_form,Bundle.d_form, Bundle.deg_form,
      EReal.neg_sub, RelA.sb_asRel]
    · rw [add_comm]; rfl
    all_goals simp

variable [RelAPI]

private lemma zig {a : Bridge p A X} {b : Bridge p B Y} {f g}
    (hf : a.Lifts b (fun i => (e i).hom.asRel) f)
    (hg : b.Lifts a (fun i => (e i).inv.asRel) g) :
    f ≫ₐ g = aid _ := by
  have h : a.Lifts a (fun i => (e i).hom.asRel ≫ᵣ (e i).inv.asRel) (aid _) := by
    simpa [← RelA.seq_asRel, Bridge.mor_aid,Bundle.map_aid] using a.lifts_mor a (fun _ => aid _)
  exact X.map_injective X (Mor.graph_injective (congrArg RelA.sb ((hf.seq hg).rel.unique h.rel)))

lemma switch [∀ i, (R i).Coherent] (h : Whiff U A B e) (a : Bridge p A X) :
    ∃ b : Bridge p B X, a.Lifts b (fun i => (e i).hom.asRel) (aid _) ∧
      b.Lifts a (fun i => (e i).inv.asRel) (aid _) := by
  let b := p.bridge (h.ui a.ui)
  obtain ⟨f,hf⟩ := a.exists_lifts b h.liftable
  obtain ⟨g,hg⟩ := b.exists_lifts a h.symm.liftable
  let v : IsoA _ X.obj := ⟨g,f,zig hg hf,zig hf hg⟩
  have m := b.via_mor b (Z := _) (W := X) (.refl _) v (fun _ => aid _)
  have n := b.via_mor b (Z := X) (W := _) v (.refl _) (fun _ => aid _)
  simp [Bridge.mor_aid] at m n
  refine ⟨b.via v,?_,?_⟩
  · have s := hf.seq (b.lifts_mor (b.via (B' := X) v) (fun _ => aid _))
    rw [m, show f ≫ₐ v.hom = aid _ from v.inv_hom] at s
    simpa [Bundle.map_aid] using s
  · have s := ((b.via (B' := X) v).lifts_mor b (fun _ => aid _)).seq hg
    rw [n, show v.inv ≫ₐ g = aid _ from v.inv_hom] at s
    simpa [Bundle.map_aid] using s

end Whiff
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
