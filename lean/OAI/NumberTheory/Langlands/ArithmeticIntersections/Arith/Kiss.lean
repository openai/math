module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShortPulse
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Bind

/-!
# Landing a focused pulse
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED Division FundamentalCurve Forms Topology Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R S : Arith}

lemma unitor_tScalar {C : Ac} [Tensor C] (a : Mor (tUnit C) (tUnit C)) (X : C) :
    (tLUnit X).hom ≫ₐ tScalar a X = a ▷ₐ X ≫ₐ (tLUnit X).hom :=
  (tScalar_slide a (tLUnit X).hom)

lemma Bridge.mor_scalar {p : Passage U (fun _ => R) S} {X : I → R.Bundle} {Y}
    (b : Bridge p X Y) (a : Mor (tUnit R.C) (tUnit R.C)) :
    b.mor b (fun i => tScalar a (X i).obj) = tScalar (p.unit.mor p.unit (fun _ => a)) Y.obj := by
  apply (tLUnit Y.obj).hom_isIso.cancel_left.mp
  rw [unitor_tScalar, ← b.mor_tLUnit, ← Bridge.mor_seq]
  simp only [unitor_tScalar]
  erw [Bridge.mor_seq _ (p.unit.tensor b), Bridge.mor_tMap, b.mor_aid]

variable {k : Type} [Field k] [Division] [Algebra K0 k] {s : k →+* R.k}

namespace Glint

variable (x : Glint s) {V W Z : Width Unit}

lemma eval_one (V) : x.eval (Division.id V) = aid _ := by
  simp [eval, move, Framed.eval_id, Signal.hom_one]

lemma eval_comp (a : Arrow V W) (b : Arrow W Z) :
    x.eval (comp a b) = x.eval a ≫ₐ x.eval b := by
  rw [eval, Framed.eval_comp,mul_comm]
  simp [eval,move, Signal.hom_mul]

lemma eval_add (a b : Arrow V W) : x.eval (a+b) = x.eval a + x.eval b := by
  simp [eval,move,Framed.eval_add,Signal.hom_add,Mor.seq_add,Mor.add_seq]

lemma eval_scalar (a : K0) :
    x.eval (a • Division.id V) =
      (x.D V).map (x.D V) (tScalar (R.kEnd (s (algebraMap K0 k a))) _) := by
  rw [Bundle.map_scalar, eval, move, Framed.eval_smul, Framed.eval_id, Algebra.smul_def, mul_one,
    Signal.hom_algebraMap,genericScalar,tScalar_nat]
  simp
  rfl

def hull (a : Arrow V W) : Mor (x.D V).obj (x.D W).obj := by
  classical
  exact if h : x.Integral a then Bundle.Integral.lift h else 0

variable [Points k] [Points.FramesAPI k]

namespace Pulse

variable {x : I → Glint s} {q} (h : Pulse U.f x q)
include h

lemma hull (a : Arrow V W) :
    ∀ᶠ i in U.f, ((x i).D V).map ((x i).D W) ((x i).hull a) = (x i).eval a := by
  filter_upwards [h.integral a] with i hi
  erw [Glint.hull,dite_eq_left hi,Bundle.Integral.map_lift]

lemma ui [R.Coherent] (hf : Focused U.f x q) (V) :
    UI U (fun i => (x i).D V) where
  rank := ⟨1,Eventually.of_forall (fun i => (h.rank_D i V).le)⟩
  upper ε hε := by
    refine ⟨(V.unary:ℝ)*q, ?_⟩
    filter_upwards [(hf V).eventually (gt_mem_nhds hε)] with i hi
    rw [Bundle.tiltSup_nil, EReal.coe_le_coe_iff]
    exact (Bundle.dPlus_le_dAbs ..).trans hi.le
  lower ε hε := by
    refine ⟨-((V.unary:ℝ)*q),?_⟩
    filter_upwards [(hf V).eventually (gt_mem_nhds hε)] with i hi
    rw [neg_neg,Bundle.tiltSup_nil,EReal.coe_le_coe_iff,neg_mul]
    exact sub_le_iff_le_add'.mp ((Bundle.dNeg_le_dAbs _ _).trans hi.le)

variable {p : Passage U (fun _ => R) S}
  {Y : Width Unit → S.Bundle} (b : ∀ V, Bridge p (fun i => (x i).D V) (Y V))

include b in
lemma deg_target (V) : (Y V).deg = (V.unary:ℝ)*q :=
  tendsto_nhds_unique (b V).tendsto_deg (h.deg V)

include b in
lemma rank_target (V) : (Y V).rank = 1 :=
  tendsto_nhds_unique (b V).tendsto_rank (by simp [h.rank_D])

include b in
lemma firm [R.Coherent] [S.Coherent] (hf : Focused U.f x q) (V) :
    (Y V).Firm ((V.unary:ℝ)*q) := by
  let c := (V.unary:ℝ)*q
  have tt := (b V).tendsto_tiltSup_nil (tendsto_const_nhds (x := c))
  simp only [Bundle.tiltSup_nil] at tt
  have tp : (Y V).dPlus c = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' (EReal.tendsto_coe.mp tt) (hf V)
      (fun _ => Bundle.dPlus_le_dAbs ..)) (Bundle.dPlus_nonneg ..)
  exact ⟨h.rank_target b V, by simp [Bundle.dAbs,Bundle.dNeg,h.deg_target b,
    h.rank_target b,show (Y V).dPlus ((V.unary:ℝ)*q) = 0 from tp]⟩

omit h in
def take (a : Arrow V W) : Mor (Y V).obj (Y W).obj :=
  (b V).mor (b W) (fun i => (x i).hull a)

omit h in
def dropped : Diagram Unit S.B := ⟨fun W => Y W, take b⟩

lemma take_one : take b (Division.id W) = aid _ := by
  rw [take, ← (b W).mor_aid]
  apply Bridge.mor_congr
  filter_upwards [h.hull (Division.id W)] with i hi
  exact Bundle.map_injective _ _ (by rw [hi,eval_one,Bundle.map_aid])

lemma take_comp (a : Arrow V W) (c : Arrow W Z) :
    take b (comp a c) = take b a ≫ₐ take b c := by
  unfold take
  rw [← Bridge.mor_seq]
  apply Bridge.mor_congr
  filter_upwards [h.hull a,h.hull c,h.hull (comp a c)] with i ha hc hd
  exact Bundle.map_injective _ _ (by rw [Bundle.map_seq _ ((x i).D W),ha,hc,hd,eval_comp])

lemma take_add (a c : Arrow V W) : take b (a+c) = take b a + take b c := by
  unfold take
  rw [← Bridge.mor_add]
  apply Bridge.mor_congr
  filter_upwards [h.hull a,h.hull c,h.hull (a+c)] with i ha hc hd
  exact Bundle.map_injective _ _ (by rw [Bundle.map_add,ha,hc,hd,eval_add])

lemma take_scalar (a : K0) :
    take b (a • Division.id W) =
      tScalar (p.unit.mor p.unit (fun _ => R.kEnd (s (algebraMap K0 k a)))) _ := by
  rw [← (b W).mor_scalar]
  apply Bridge.mor_congr
  filter_upwards [h.hull (a • Division.id W)] with i hi
  exact Bundle.map_injective _ _ (by rw [hi,eval_scalar])

lemma lands [RelAPI] : Lands p (fun i => (x i).D) (dropped b) := by
  refine ⟨⟨b,?_⟩⟩
  intro V W a
  refine ((b V).lifts_mor (b W) (fun i => (x i).hull a)).congr ?_
  filter_upwards [h.hull a] with i hi
  rw [hi, (h.good i).rel]

variable [Points.HeightAPI k] [Signal.Prices s] [RateLaw s] [Laws]

lemma take_short (W) :
    ShortExactA
      (bip.lift (take b (Division.s W ())) (take b (t W ())))
      (bip.desc (-take b (t (W+axis ()) ())) (take b (Division.s (W+axis ()) ()))) := by
  let V := W + axis ()
  have e : ∀ U : Width Unit, (U+axis ()).unary = U.unary + 2 := by
    intro U
    rw [Width.unary_add]
    congr 1
    simp [Width.unary,axis,Width.sq,Rat.smul_def]
    rfl
  have hd := ((h.deg V).sub (h.cost.const_mul 2)).sub (h.deg W)
  rw [show (V.unary:ℝ)*q - 2*q - W.unary*q = 0 by unfold V; rw [e]; push_cast; ring] at hd
  unfold take
  rw [← Bridge.mor_lift, ← Bridge.mor_neg, ← Bridge.mor_desc]
  refine Bridge.mor_nearShort _ _ _ ?_ hd ?_
  · filter_upwards [h.hull (Division.s W ()),h.hull (t W ()),
      h.hull (t V ()),h.hull (Division.s V ())] with i a c d g
    exact pencil_near (h.good i) (h.rank i) W _ _
      (by rw [Bundle.map_lift,a,c]) (by rw [Bundle.map_desc,Bundle.map_neg,d,g])
  · have eq : ((Y V).bip (Y V)).deg = (Y V).deg + (Y V).deg := S.deg_bip ..
    rw [eq,h.deg_target b,h.deg_target b,h.deg_target b]
    simp only [V,e]
    push_cast
    exact le_of_eq (by ring)

theorem horizontal {r : Scalar S}
    (hr : ∀ a, r a = p.unit.mor p.unit (fun _ => R.kEnd (s (algebraMap K0 k a)))) :
    r.Horizontal (dropped b) where
  pencil := {
    domain := ⟨⟨0,trivial⟩, fun _ _ _ _ => trivial⟩
    id _ _ := h.take_one b
    comp _ _ _ _ _ _ := h.take_comp b
    add _ _ _ _ := h.take_add b
    scalar W _ a := by
      change take b (a • _) = tScalar (r a) (Y W).obj
      rw [hr]
      exact h.take_scalar b a
    pencil W _ i := by cases i; exact h.take_short b W
  }
  pos := by change 0 < (Y 0).rank; rw [h.rank_target b]; exact zero_lt_one

public theorem kiss [R.Coherent] [S.Coherent] [RelAPI]
    (hf : Focused U.f x q) {r : Scalar S}
    (hr : ∀ a, r a = p.unit.mor p.unit (fun _ => R.kEnd (s (algebraMap K0 k a)))) :
    ∃ A : Diagram Unit S.B, Lands p (fun i => (x i).D) A ∧ r.Horizontal A ∧
      ∀ W, Bundle.Firm (R := S) (A W) ((W.unary:ℝ)*q) := by
  let b := fun V => p.bridge (h.ui hf V)
  exact ⟨_, h.lands b,h.horizontal b hr,h.firm b hf⟩
