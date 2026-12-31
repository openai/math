module

public import OAI.NumberTheory.Langlands.TFun.PFCoh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.GenMeasure
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-! A system of symbols interpreted by forms via an exact tensor functor -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

structure PFSource {g : Gen} {R : Arith} (j : TFun g.G R.G) where
  exactGen : j.Exact
  rank : ∀ X, R.rank (j X) = g.rank X
  Sym : g.G → Type
  nil : Sym 0
  unit : Sym (tUnit _)
  plus {X Y} : Sym X → Sym Y → Sym (bip X Y)
  tensor {X Y} : Sym X → Sym Y → Sym (X ⊗ₒ Y)
  eval {X} : Sym X → Form (j X)
  eval_unit : eval unit = j.pfUnit
  eval_plus {X Y} (x : Sym X) (y : Sym Y) : eval (plus x y) = j.pfBip (eval x) (eval y)
  eval_tensor {X Y} (x : Sym X) (y : Sym Y) : eval (tensor x y) = j.pfMul (eval x) (eval y)

namespace PFSource

variable {g : Gen} {R : Arith} {j : TFun g.G R.G} (S : PFSource j)
    {X Y : g.G} (x : S.Sym X) (y : S.Sym Y)

def d (U : Sb X) : EReal := (S.eval x).d (j.sub U)

theorem d_plus (W : Sb (bip X Y)) :
    S.d (S.plus x y) W =
      ((S.eval x).bip (S.eval y)).d ((j.bipIso ..).hom.push (j.sub W)) := by
  rw [d, S.eval_plus, TFun.pfBip, Form.d_reframe, IsoA.pull_eq_push]
  rfl

theorem d_graph (f : Mor X Y) :
    S.d x ⊤ ≤ S.d (S.plus x y) f.graph ↔ (S.eval x).Integral (S.eval y) (j.map f) := by
  rw [d_plus, AF.sub_graph, Form.integral_iff_le_d_graph, d, AF.sub_top, Form.d_top]

theorem d_iso {e : IsoA X Y} (h : (S.eval x).reframe (j.iso e) = S.eval y) (U : Sb X) :
    S.d y (e.hom.push U) = S.d x U := by
  have k : j.sub (e.hom.push U) = (j.iso e).hom.push (j.sub U) :=
    j.sub_push_of_monic e.hom_monic U
  rw [d, d, k, ← h, Form.d_reframe_push]

@[instance_reducible]
def protoAdd : ProtoAdd g.G where
  Sym := S.Sym
  plus := S.plus
  nil := S.nil
  d := S.d
  d_ne_top _ _ := by exact Form.d_ne_top _ _
  d_bot _ := by rw [d, AF.sub_bot, Form.d_bot]
  d_top_ne_bot _ := by rw [d, AF.sub_top]; simp
  d_super _ _ _ := by
    unfold d
    rw [S.exactGen.sub_sup, S.exactGen.sub_inf]
    exact Form.d_add_d_le ..
  d_plus _ _ _ _ := by rw [d_plus, AF.sub_prod, Form.d_prod]; rfl
  d_swap _ _ := S.d_iso _ _ (by rw [S.eval_plus, S.eval_plus, j.pf_swap])
  d_assoc _ _ _ := S.d_iso _ _ (by simp only [S.eval_plus, j.pf_assoc])
  d_diag _ := by rw [S.d_graph, AF.map_aid]; exact Form.integral_aid _

theorem respects {e : IsoA X Y} (h : (S.eval x).reframe (j.iso e) = S.eval y) :
    S.protoAdd.Respects x y e := by
  obtain ⟨h,k⟩ := (Form.reframe_eq_iff ..).mp h
  exact ⟨(S.d_graph ..).mpr h, (S.d_graph ..).mpr k⟩

include S in
theorem rank_sub (U : Sb X) : R.rank (j.sub U).obj = g.rank U.obj :=
  ((len R.G).precomp_sb S.exactGen U).symm.trans (S.rank _)

@[instance_reducible]
def proto : ProtoTensor g where
  toProtoAdd := S.protoAdd
  unit := S.unit
  tensor := S.tensor
  lunit _ := S.respects _ _ (by rw [S.eval_tensor, S.eval_unit, j.pf_lunit])
  runit _ := S.respects _ _ (by rw [S.eval_tensor, S.eval_unit, j.pf_runit])
  braid _ _ := S.respects _ _ (by rw [S.eval_tensor, S.eval_tensor, j.pf_braid])
  assoc _ _ _ := S.respects _ _ (by simp only [S.eval_tensor, j.pf_tassoc])
  distrib _ _ _ := S.respects _ _ (by simp only [protoAdd, S.eval_tensor, S.eval_plus, j.pf_distrib])
  d_rect x y U V hu hv := by
    change S.d _ (U.tensor V) = _
    rw [d, S.eval_tensor, j.sub_tensor S.exactGen.rightExact, TFun.pfMul,
      Form.d_reframe_push, Form.d_tensor _ _ hu hv, S.rank_sub, S.rank_sub]
    rfl
  d_strip x y U U' V V' u v hu hU hv hV := by
    let δ := S.d (S.tensor x y)
    change δ (U.tensor V' ⊔ U'.tensor V) + δ (U.tensor V) =
      δ (U.tensor V') + δ (U'.tensor V)
    simp only [δ, d, S.eval_tensor, S.exactGen.sub_sup, j.sub_tensor S.exactGen.rightExact,
      ← Mor.push_sup, TFun.pfMul, Form.d_reframe_push]
    exact Form.d_strip _ _ (j.sub_mono u) (j.sub_mono v) hu hU hv hV

end PFSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
