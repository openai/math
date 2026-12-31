module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Fees
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Retrieve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Adjoin tag forms

The tag fees are a full pricing, realizing every balanced modification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {R : Arith}

open Elim

section
variable [Coherent R] [NeutralTensor R] [FormScales R] [Input R]

namespace Tag

variable {A B : R.Bundle}

theorem fee_sum_at {x : Tag A} {y : Tag B} {H M N} (m : x.Has H M) (n : y.Has H N)
    (p) : (x.sum y).fee p =
      (M.bip N).d (((tRight H.X).bipIso _ _).hom.push ((tRight H.X).sub p)) := by
  rw [(m.sum n).fee, Sb.tensor_top]
  exact (Routes.d rfl (stacking M N)).symm

theorem fee_sum (x : Tag A) (y : Tag B) (p : A.Cut) (q : B.Cut) :
    (x.sum y).fee (p.prod q) = x.fee p + y.fee q := by
  obtain ⟨H,M,N,m,n⟩ := common x y
  rw [fee_sum_at m n, m.fee, n.fee, Sb.tensor_top, Sb.tensor_top, AF.sub_prod]
  exact ((M.rep.bip N.rep).d_form _).trans (M.rep.d_prod N.rep ..)

theorem fee_tensor (x : Tag A) (y : Tag B) (p : A.Cut) (q : B.Cut)
    (hp : x.fee p ≠ ⊥) (hq : y.fee q ≠ ⊥) :
    (x.tensor y).fee (p.tensor q) =
      x.fee p * ↑(Ranked.rk q) + y.fee q * ↑(Ranked.rk p) := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := y.rep
  rw [← m.model.cost] at hp
  rw [← n.model.cost] at hq
  rw [← (m.prod n).cost, m.rect, ← m.model.cost, ← n.model.cost,
    ← m.model.rank p, ← n.model.rank q]
  exact Bundle.d_tensor (Bundle.d_ne_bot.mp hp) (Bundle.d_ne_bot.mp hq)

end Tag
end

theorem old_prod (A B : R.B) (p : Sb (R.gen A)) (q : Sb (R.gen B)) :
    (old R).prod (X := A) (Y := B) p q = p.prod q := by
  change (R.gen.map bip.fst).pull p ⊓ (R.gen.map bip.snd).pull q = _
  rw [gen_map_fst, gen_map_snd]
  rfl

theorem old_cyl (A B : R.B) (p : Sb (R.gen A)) :
    (old R).ten.cyl (X := A) B p = (tRight (R.gen B)).sub p := by
  change (aid _ ≫ₐ R.gen.map (aid (A ⊗ₒ B))).push ((tRight (R.gen B)).sub p) = _
  rw [Mor.aid_seq, AF.map_aid, Mor.aid_push]

theorem old_lcyl (A B : R.B) (q : Sb (R.gen B)) :
    (old R).ten.lcyl (Y := B) A q = (tLeft (R.gen A)).sub q := by
  erw [R.wireSys.pull_lcyl ((TFun.id _).seq R.genT) A (Y := B) q]
  change (aid _ ≫ₐ R.gen.map (aid _)).push _ = _
  rw [Mor.aid_seq, AF.map_aid, Mor.aid_push]
  exact TensorPP.ofCategory_lcyl R.G (R.gen A) q

variable [Coherent R] [NeutralTensor R] [FormScales R] [Input R]

def pricing : Pricing (symbols R) (old R) where
  degree x := Tag.fee x
  same_rat x y p h := (Tag.fee_ne_bot y p).mpr ((Tag.fee_ne_bot x p).mp h)
  degree_prod x y p q := by
    rw [old_prod]
    exact Tag.fee_sum x y p q
  degree_match {A B x y e} h p := Tag.Carries.fee (e := R.gen.iso e) h p
  le_cyl {A B} x y p h := by
    rw [old_cyl, ← (old R).rk_top (X := B)]
    erw [← Sb.tensor_top]
    exact (Tag.fee_tensor x y p ⊤ h (Tag.fee y).top_ne_bot).ge

theorem standard : Standard (pricing (R := R)) :=
  Tag.fee_base

theorem full_pricing [IsDense R] (desc : DescendsCuts R) :
    (pricing (R := R)).Full := by
  apply full (R := R)
  intro A B x y
  obtain ⟨H,M,m⟩ := Tag.rep x
  obtain ⟨K,N,n⟩ := Tag.rep y
  refine ⟨⟨M.rep, N.rep, m.model, n.model, m.prod n, m.sharp desc, n.sharp desc,
    fun p => ?_, fun q => ?_⟩⟩
  · rw [old_cyl]
    exact m.sqL n p
  · rw [old_lcyl]
    exact m.sqR n q

open scoped ENNReal

theorem wins (A : R.Bundle) (H : Pad R) (M : Form (A.gen ⊗ₒ H.X))
    (fair : Fair H.form M) (near : edist M (A.form.tensor H.form) < ∞) :
    Wins pricing A H.obj M := by
  obtain ⟨x,m⟩ := Tag.exists_tag (A := A) (H := H) fair near
  have n := Tag.has_base M.rep H
  rw [Form.form_rep] at n
  have e : ((M.tensor H.form).deg : EReal) = M.deg := by
    rw [← Form.d_top, ← Form.d_top, ← Sb.top_tensor_top, Pad.cost]
  refine ⟨x, ?_, ?_⟩
  · change (x.tensor (Tag.base H.obj)).fee ⊤ = _
    rw [m.recovers.fee, Sb.top_tensor_top, Form.d_top, e]
  · change ((x.tensor (Tag.base H.obj)).sum (Tag.base M.rep)).fee (aid _).graph = _
    rw [Tag.fee_sum_at m.recovers n, AF.sub_graph, AF.map_aid, ← e, Form.d_graph_eq]
    exact Form.integral_aid _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open Elim
open scoped Ac ENNReal

variable {R : Arith}

theorem diag : DiagCriterion R := by
  intro X L M h d
  have g : L ≤ M := (Form.le_iff ..).mpr (Form.d_graph_eq.mp d)
  by_contra n
  exact (Form.deg_strictMono (lt_of_le_of_ne g n)).ne h

variable [Full R] [Input R] [FormScales R] [ECRetAPI] [WrapAPI] [WireLiftAPI]
  (ec : ∃ Λ, R.EC Λ) (desc : DescendsCuts R)

include ec desc

theorem descend_norm (A : R.Bundle) (H : Pad R)
    (M : Form (A.gen ⊗ₒ H.X)) (fair : Fair H.form M)
    (near : edist M (A.form.tensor H.form) < ∞) :
    ∃ L : Form A.gen, L.tensor H.form = M := by
  obtain ⟨Λ,h⟩ := ec
  let := h.trimmed
  obtain ⟨T,f,t,m,⟨v⟩⟩ := install standard (full_pricing desc)
  obtain ⟨N,g⟩ := v.solution diag standard (wins A H M fair near)
  rw [← H.eqn]
  exact retrieve_form (ECRetAPI.ret h m v.strong) _ _ M N g

theorem forms
    (ranks : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r) :
    DescendsForms R := by
  intro A B hb bp M near replica
  obtain ⟨C,hc,cr⟩ := ranks _ (inv_pos.mpr bp)
  have cp : 0 < C.rank := cr.symm ▸ inv_pos.mpr bp
  have t : Test B.form := fun h => (Form.integral_tRight_iff bp ..).mp h
  have hr : (B.tensor C).rank = 1 := (R.rank_tensor ..).trans
    (show B.rank * C.rank = 1 by rw [cr, mul_inv_cancel₀ bp.ne'])
  let H : Pad R := ⟨B.tensor C, hb.tensor hc, hr, B.form.tensor C.form,
    (B.tensor_form C).symm⟩
  have fair := ((fair_iff.mpr replica).grows C.form).fair t
  have e (L : Form A.gen) :
      edist (grow M C.form) (L.tensor H.form) =
        edist (M.tensor C.form) ((L.tensor B.form).tensor C.form) := by
    have h : grow (L.tensor B.form) C.form = L.tensor H.form := roll ..
    rw [← h, grow, grow, Form.edist_reframe]
  have fin : edist (grow M C.form) (A.form.tensor H.form) < ∞ := by
    rw [e]
    exact (Form.finite_tRight_iff cp ..).mpr near
  obtain ⟨L,q⟩ := descend_norm ec desc A H (grow M C.form) fair fin
  have qa := e L
  rw [q, edist_self] at qa
  have g := (Form.eq_tRight_iff cp ..).mp (edist_eq_zero.mp qa.symm)
  exact ⟨L,(Form.finite_tRight_iff bp ..).mp (g ▸ near), g.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
