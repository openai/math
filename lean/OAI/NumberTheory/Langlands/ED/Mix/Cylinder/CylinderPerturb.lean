module

public import OAI.NumberTheory.Langlands.ED.Mix.ForecastApprox
public import OAI.NumberTheory.Langlands.AF.Generates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor
import OAI.NumberTheory.Langlands.ED.Mix.RotateSpan
import OAI.NumberTheory.Langlands.AF

/-! # Patch prices are stable under small vertical perturbations -/

namespace OAI.NumberTheory.Langlands.ED.Mix.Cylinder

noncomputable section
open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G}
  (D : Cylinder F G) (L : Form D.X.gen)

private def switch : Cylinder F G :=
  { D with X := L.rep, A := D.A }

private theorem cut_switch (h : M.Valid) (near : edist D.X.form L < ⊤) :
    ((D.switch L).patch M).u = (D.patch M).u := by
  have rat : D.X.Rat L.rep (aid _) :=
    Bundle.pole_lt_top.mp (Form.edist_lt_top.mp (by rwa [Form.form_rep]))
  have e := (h.square_iff ..).mp (rotate_whisker h D.P D.X L.rep (aid _).asRel rat)
  simp only [AF.relMap_asRel, AF.map_aid] at e
  erw [AF.map_aid, RelA.aid_asRel, RelA.aid_asRel, RelA.refl_seq, RelA.seq_refl] at e
  have k : M.gen L.rep D.P = M.gen D.X D.P := by
    refine Mor.ext fun x => ?_
    exact RelA.asRel_rel _ |>.mp (by rw [e]; exact rfl)
  unfold patch carry switch
  dsimp
  rw [k]

@[expose] public def factor (a : ℝ) : ℝ :=
  S.rank D.Y.gen * S.rank (G.bundle D.P).gen * (a.toNNReal + 1 : NNReal)

public theorem continuous_factor : Continuous D.factor := by
  unfold factor; fun_prop

private theorem dist_switch {a b ε : ℝ} (h : m.Affine a b)
    (he : edist D.X.form L ≤ ENNReal.ofReal ε) :
    edist (D.patch M).V.form ((D.switch L).patch M).V.form ≤
      ENNReal.ofReal (D.factor a * ε) := by
  unfold patch switch
  dsimp only
  rw [← Bundle.tensor_form, ← Bundle.tensor_form, ← Bundle.tensor_form,
    ← Bundle.tensor_form, ← AddMap.form_bundle, ← AddMap.form_bundle, Form.form_rep]
  have q := (h.lipschitz_form _).edist_le_mul D.X.form L
  refine (Form.edist_tensor_right_le ..).trans ((mul_le_mul_right
    ((Form.edist_tensor_right_le ..).trans (mul_le_mul_right (q.trans
      (mul_le_mul_right he _)) _)) _).trans ?_)
  rw [factor, mul_assoc, mul_assoc, ENNReal.ofReal_mul (S.rank_nonneg _),
    ENNReal.ofReal_mul (S.rank_nonneg _), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

private theorem err {X : S.G} {A B : Form X} {e : ℝ} (he : 0 ≤ e)
    (h : edist A B ≤ ENNReal.ofReal e) (x : Sb X) : A.d x ≤ B.d x + e :=
  (Form.d_le_add_pole (h.trans_lt ENNReal.ofReal_lt_top) x).trans (add_le_add_right
    (EReal.coe_le_coe_iff.mpr ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((A.pole_aid_le_edist B).trans h)).trans_eq (ENNReal.toReal_ofReal he))) _)

private theorem near_switch {a b ε : ℝ} (h : m.Affine a b) (ok : M.Valid)
    (pos : 0 < ε) (he : edist D.X.form L ≤ ENNReal.ofReal ε) :
    (D.patch M).Near ((D.switch L).patch M) (D.factor a * ε) := by
  have hd := D.dist_switch L (M := M) h he
  have e := D.cut_switch L ok (he.trans_lt ENNReal.ofReal_lt_top)
  have hp : 0 ≤ D.factor a * ε := mul_nonneg
    (mul_nonneg (mul_nonneg (S.rank_nonneg _) (S.rank_nonneg _)) (NNReal.coe_nonneg _)) pos.le
  have le V : (D.patch M).V.d V ≤ ((D.switch L).patch M).V.d V + ↑(D.factor a * ε) := by
    erw [← Bundle.d_form, ← Bundle.d_form]
    exact err hp hd V
  have ge V : ((D.switch L).patch M).V.d V ≤ (D.patch M).V.d V + ↑(D.factor a * ε) := by
    erw [← Bundle.d_form, ← Bundle.d_form]
    exact err hp ((edist_comm ..).trans_le hd) V
  have r : (D.patch M).rank = ((D.switch L).patch M).rank := by
    rw [Patch.rank, Patch.rank, e]
    rfl
  constructor
  · exact r
  · intro n u q k
    refine ⟨r ▸ k.rank, ?_, ?_⟩
    · erw [e, ← Bundle.d_ne_bot]
      intro bad
      exact Bundle.d_ne_bot.mpr k.rat (le_bot_iff.mp ((le _).trans_eq (by
        rw [bad, EReal.bot_add])))
    · intro V hv
      rw [e] at hv
      rw [add_right_comm, EReal.coe_add]
      exact (ge V).trans (add_le_add_left (k.sub V hv) _)
  · rw [Patch.d, Patch.d, e]
    exact le _
  · rw [Patch.d, Patch.d, e]
    exact ge _

/-- A vertical bundle literally presented as a subquotient of a wire. -/
@[expose] public def Framed : Prop :=
  ∃ X, (F.bundle X).form.Interval D.X.form

public theorem approx {c} (gen : F.FormGenerates c) {ε : ℝ} (he : 0 < ε) :
    ∃ D' : Cylinder F G, D'.Framed ∧
      ∀ {m : AddMap R S} {M : m.Mover F G} {a b}, m.Affine a b → M.Valid →
        (D.patch M).Near (D'.patch M) (D.factor a * ε) := by
  obtain ⟨L,⟨X,hX⟩,near⟩ := EMetric.mem_closure_iff.mp (gen.dense _ D.X.form)
    _ (ENNReal.ofReal_pos.mpr he)
  refine ⟨D.switch L, ⟨X, ?_⟩, fun h ok => D.near_switch L h ok he near.le⟩
  unfold switch
  simpa only [Form.form_rep] using hX

end
end OAI.NumberTheory.Langlands.ED.Mix.Cylinder
