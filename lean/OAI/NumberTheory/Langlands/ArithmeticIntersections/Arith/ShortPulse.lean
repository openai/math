module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NearShort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse
public import OAI.NumberTheory.Langlands.Air
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormsSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ED.Framed.Pull
import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic

/-!
# Approximate pencil exactness in glints
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED Division FundamentalCurve Forms
open scoped Ac

variable {k : Type} [Field k] {R : Arith} {s : k →+* R.k}

namespace Signal.Station

variable {A : CommAlgCat.{0} k} {x : Signal s A} (S T U : Station x)

lemma leg_mul (a b : A) : S.leg T a ≫ₐ T.leg U b = S.leg U (b*a) := by
  simp [leg,x.hom_mul]

lemma leg_add (a b : A) : S.leg T a + S.leg T b = S.leg T (a+b) := by
  simp [leg,x.hom_add,Mor.seq_add,Mor.add_seq]

lemma leg_one : S.leg S 1 = aid _ := by simp [leg,x.hom_one]

variable {a b c d : A}

lemma in_monic (h : IsCoprime a b) :
    (bip.lift (S.leg T a) (S.leg T b)).Monic := by
  obtain ⟨u,v,e⟩ := h
  have eq : bip.lift (S.leg T a) (S.leg T b) ≫ₐ bip.desc (T.leg S u) (T.leg S v) = aid _ := by
    rw [bip.lift_desc,leg_mul,leg_mul,leg_add,e,leg_one]
  intro p q h
  rw [← Mor.aid_apply p,← Mor.aid_apply q,← eq,Mor.seq_apply,Mor.seq_apply,h]

lemma out_epic (h : IsCoprime c d) :
    (bip.desc (-T.leg U d) (T.leg U c)).Epic := by
  obtain ⟨u,v,e⟩ := h
  have eq : bip.lift (-U.leg T v) (U.leg T u) ≫ₐ bip.desc (-T.leg U d) (T.leg U c) = aid _ := by
    rw [bip.lift_desc,Mor.neg_seq,Mor.seq_neg,neg_neg,leg_mul,leg_mul,leg_add,mul_comm c,
      mul_comm d,add_comm,e,leg_one]
  intro p
  exact ⟨_,by rw [← Mor.seq_apply,eq,Mor.aid_apply]⟩

lemma leg_short (h : IsCoprime a b) (k : IsCoprime c d) (e : d*a = c*b) :
    ShortExactA (bip.lift (S.leg T a) (S.leg T b))
      (bip.desc (-T.leg U d) (T.leg U c)) := by
  refine ⟨in_monic S T h, Measured.faithful.exact_of_rk_add ?_ ?_, out_epic T U k⟩
  · rw [bip.lift_desc,Mor.seq_neg,leg_mul,leg_mul,e,neg_add_cancel]
  · erw [(len _).rk_monic (in_monic S T h), (len _).rk_epic (out_epic T U k),
      ← R.rank_eq_len, R.rank_bip,R.rank_iso S.e,R.rank_iso T.e,R.rank_iso U.e]

lemma leg_bound (hx : x.Good) (rk : x.rank = 1)
    (h : IsCoprime a b) {m} (q : hx.dais.Charge a b m)
    (f : Mor S.B.obj (T.B.bip T.B).obj)
    (hf : S.B.map (T.B.bip T.B) f = bip.lift (S.leg T a) (S.leg T b)) :
    (T.B.bip T.B).d (S.B.map (T.B.bip T.B) f).range ≤ ↑(T.B.deg - m) := by
  let B := T.B.bip T.B
  let i := S.e.inv ≫ₐ S.B.map B f
  have hi : i.Monic := S.e.inv_monic.seq (hf.symm ▸ in_monic S T h)
  obtain ⟨M,hd,k⟩ := Bundle.slice hi (S.rat.inv.seq (S.B.rat_map B f))
  have eq : i.range = (S.B.map B f).range := by
    unfold i; rw [ Mor.range_seq,S.e.inv_epic.range,Mor.push_top]
  rw [eq] at hd
  have reach (u : A) (g : Mor B.obj T.B.obj)
      (e : S.B.map B f ≫ₐ B.map T.B g = S.leg T u) : u ∈ hx.dais.reach M T.chart := by
    erw [← pin_chart M, chart, hx.pin_dais]
    have hM : M.val.rep.Integral B i := by
      rw [← Bundle.integral_form, Form.form_rep]
      exact (k M).mp le_rfl
    simpa [i,e,leg] using hM.seq (B.integral_map T.B g)
  have le := q.le (reach a bip.fst (by simp [B,hf])) (reach b bip.snd (by simp [B,hf]))
  rw [chart,hx.d_pin] at le
  change m ≤ T.B.deg / x.rank - M.deg/x.rank at le
  rw [rk,div_one,div_one] at le
  exact hd.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))

end Signal.Station

namespace Glint

variable [Division] [Algebra K0 k]
  {x : Glint s} (hx : x.Good)

@[implicit_reducible] def perch (hx : x.Good) (W : Width Unit) : x.act.openAir.Station where
  B := x.D W
  e := x.e W
  rat := hx.rat W

abbrev plume (x : Glint s) := x.frame.map x.act.inc.hom

lemma leg_perch {V W} (a : Arrow V W) :
    (perch hx V).leg (perch hx W) (plume x |>.eval a) = x.eval a := by
  change _ ≫ₐ x.act.openAir.hom (x.act.inc _) ≫ₐ _ = _
  rw [x.act.hom_inc]
  rfl

variable [Points k] [Points.FramesAPI k] [Points.HeightAPI k]
  [Signal.Prices s] [RateLaw s] [Laws]

open Laws

lemma charge (W : Width Unit) :
    hx.brief.openAir.dais.Charge (x.plume.eval (Division.s W ()))
      (x.plume.eval (t W ())) (2 * x.cost) := by
  have h := (hx.brief.rate x.plume W (Pi.single () 1)).charge
  simp only [Framed.nib,sqS_single,sqT_single,Framed.eval_castArrow] at h
  rw [show (Pi.single () 1 : Unit → GaussRat) = 1 by funext ⟨⟩; simp,
    show x.plume.phi 1 = Phi.map x.act.inc x.pt from x.frame.phi_map _ _,
    hx.brief.q_inc] at h
  exact h

public lemma pencil_near (hx : x.Good) (rk : x.rank = 1) (W : Width Unit) :
    let V := W + axis ()
    let U := V + axis ()
    let B := (x.D V).bip (x.D V)
    ∀ (f : Mor (x.D W).obj B.obj) (g : Mor B.obj (x.D U).obj),
    (x.D W).map B f = bip.lift (x.eval (Division.s W ())) (x.eval (t W ())) →
    B.map (x.D U) g = bip.desc (-x.eval (t V ())) (x.eval (Division.s V ())) →
    (x.D W).NearShort B (x.D U) f g
      ((x.D V).deg - 2*x.cost - (x.D W).deg) := by
  intro V U B f g hf hg
  rw [← leg_perch hx, ← leg_perch hx] at hf hg
  have hw := x.plume.coprime_axis W ()
  constructor
  · rw [hf,hg]
    refine Signal.Station.leg_short _ _ _ hw (x.plume.coprime_axis ..) ?_
    rw [mul_comm,← x.plume.eval_comp,mul_comm, ← x.plume.eval_comp]
    refine congrArg _ (symbol_injective ?_)
    rw [symbol_comp,symbol_comp,symbol_s W,symbol_s V,symbol_t W,symbol_t V,mul_comm]
  · rw [add_sub_cancel]
    exact Signal.Station.leg_bound (perch hx W) (perch hx V) hx.brief.openAir rk hw
      (charge hx W) f hf
