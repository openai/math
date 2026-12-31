module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic
import OAI.NumberTheory.Langlands.FormsFocus

/-!
# Concentration of pulses

We compare the two-copy lattices at split widths (D,-D) and (0,0).
From the first take a pencil with row (b,-a); from the second take row
(a,-b). If `D = 2(a²-b²)` these pencils have common target. From there,
the pencil (a,b) leads to split width (4a²,4b²). Its price tends to
`2(a+b)²q`, leaving `2(a-b)²q` residual. We can make a-b small.

The focus lemma now gives an upper bound on positive deviation at (D,-D)
from base concentration. The tensor lower deviation inequality extracts
concentration at D.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse

open ED Mix Division FundamentalCurve Forms Topology Filter

def row (a b : ℚ) : Two → GaussRat := Sum.elim (a • 1) (b • 1)
def diag (q : ℚ) : Width Unit := Width.diag (fun _ => q)

lemma unary (q) : (diag q).unary = q := by
  simp [diag,Width.diag_val,Width.unary]

lemma neg_diag (q) : -(diag q) = diag (-q) := by
  apply Width.unary_injective
  rw [unary]
  exact congrArg Neg.neg (unary q)

lemma route₁ (a b : ℚ) (U : Width Unit) (e : U.unary = 2*(a^2-b^2)) :
    U.sum (-U) + twice (row b (-a)) = Mix.base + twice (row a (-b)) := by
  rw [show U = diag (2*(a^2-b^2)) from Width.unary_injective (by rw [unary,e]),
    neg_diag, base_zero,zero_add]
  apply Width.ext
  rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) <;>
    simp [twice,row,diag,Width.diag_val,Rat.smul_def] <;> ring

lemma route₂ (a b : ℚ) :
    Mix.base + twice (row a (-b)) + twice (row a b) =
      (diag (4*a^2)).sum (diag (4*b^2)) := by
  rw [base_zero,zero_add]
  apply Width.ext
  rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) <;>
    simp [twice,row,diag,Width.diag_val,Rat.smul_def] <;> ring

variable {k : Type} [Field k] [Division] [Algebra K0 k] [Division.Laws]
  [Points k] [Points.FramesAPI k]
  {R : Arith} {s : k →+* R.k} [Signal.Prices s] {I : Type} {l : Filter I}
  {x : I → Glint s} {q} (h : Pulse l x q)
  (p : ∀ i, Framed k Two ((x i).stage (x i).toBrief))
  (hp : ∀ i, (x i).Dance (x i).toBrief (p i))

abbrev stop (h : Pulse l x q) (i : I) := (h.good i).stop (h.good i)
abbrev deck (h : Pulse l x q) (i : I) := (h.good i).deck (h.good i)
abbrev reaches (h : Pulse l x q) (i : I) (U V U' V') :=
  (deck h i).reach (h.stop i U V).chart (h.stop i U' V').chart

include hp

lemma box_hit {U V U' V' : Width Unit}
    (f : Arrow (U.sum V) (U'.sum V')) :
    ∀ᶠ i in l, (p i).eval f ∈ h.reaches i U V U' V' := by
  induction f using box_induction with
  | box a b =>
    filter_upwards [h.integral a,h.integral b] with i ha hb
    rw [hp i a b]
    exact (h.deck i).mul ((h.good i).reach_L (h.good i) ha V)
      ((h.good i).reach_R (h.good i) hb U')
  | add a b ia ib =>
    filter_upwards [ia,ib] with i ha hb
    rw [(p i).eval_add]
    exact add_mem ha hb

lemma path {U V U' V' : Width Unit}
    (u w : Two → GaussRat) (D : Width Two)
    (eu : U.sum V + twice u = D) (ew : D + twice w = U'.sum V') :
    ∀ᶠ i in l, ∀ j k, (p i).nib (U.sum V) u j * (p i).nib D w k ∈
      h.reaches i U V U' V' := by
  subst D
  refine eventually_all.mpr (fun j => eventually_all.mpr (fun k => ?_))
  let S := U.sum V
  let D := S + twice u
  let a := if j then sqT S u else sqS S u
  let b := if k then sqT D w else sqS D w
  have eq {W : Width Two} {f : Arrow S W} (i) {Z} (e : W = Z) :
      (p i).eval (castArrow rfl e f) = (p i).eval f := by subst Z; rfl
  filter_upwards [h.box_hit p hp (castArrow rfl ew (comp a b))] with i hi
  rw [eq, Framed.eval_comp] at hi
  cases j <;> cases k <;> exact hi

variable [Points.HeightAPI k]

abbrev price (i) (a b) :=
  2 * ((x i).duet (x i).toBrief).q ((p i).phi (row a b))

include h in
omit [Laws] in
lemma price_limit (a b : ℚ) :
    Tendsto (fun i => price p i a b) l (𝓝 (2*((a:ℝ)+b)^2*q)) := by
  have e (i) : price p i a b =
      2*((a:ℝ)^2 * (x i).cost + (b:ℝ)^2 * (x i).cost +
        2*(a:ℝ)*b * (x i).cross (x i).toBrief) := by
    rw [price,row,Brief.q_duet (h.good i).brief (h.good i).brief (hp i),
      map_smul,map_smul,RatPSD.smul,RatPSD.smul,Signal.cross,map_smul,map_smul,
      map_smul,LinearMap.smul_apply,map_smul,Rat.smul_def,Rat.smul_def]
    unfold Brief.cross Brief.cost Brief.pt Signal.cross
    ring
  simp_rw [e]
  rw [show 2*((a:ℝ)+b)^2*q =
    2*((a:ℝ)^2*q + (b:ℝ)^2*q + 2*(a:ℝ)*b*q) by ring]
  exact (((h.cost.const_mul _).add (h.cost.const_mul _)).add (h.self.const_mul _)).const_mul _

omit hp

abbrev prod (x : I → Glint s) (i U V) := ((x i).D U).tensor ((x i).D V)

section
omit [Laws] [Signal.Prices s] [Points.HeightAPI k]
include h

lemma prod_deg (U V) :
    Tendsto (fun i => (prod x i U V).deg) l (𝓝 ((V.unary:ℝ)*q + (U.unary:ℝ)*q)) := by
  simpa only [prod,Bundle.tens_deg,h.rank_D,one_mul,mul_one] using (h.deg V).add (h.deg U)

lemma prod_base [R.Compatible] [DeviationAPI] :
    Tendsto (fun i => (prod x i 0 0).dNeg 0) l (𝓝 0) := by
  have b := h.base.add h.base
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun i => Bundle.dNeg_nonneg _ _) (fun i => (Bundle.dNeg_le_dAbs _ _).trans ?_)
  simpa [h.rank_D] using DeviationAPI.dAbs_tensor_le ((x i).D 0) ((x i).D 0) 0 0

end

variable [RateLaw s] [R.Compatible] [DeviationAPI]

include h hp in
lemma bound (U : Width Unit) (a b : ℚ) (e : U.unary = 2*(a^2-b^2))
    (ε : ℝ) (he : 2*((a:ℝ)-b)^2*q < ε) :
    ∀ᶠ i in l, (prod x i U (-U)).dPlus 0 < ε := by
  let U' := diag (4*a^2)
  let V' := diag (4*b^2)
  let u := row b (-a)
  let v := row a (-b)
  let w := row a b
  let D := Mix.base + twice v
  have residue := h.prod_base.add ((h.prod_deg U' V').sub (h.price_limit p hp a b))
  have eq : 0 + ((V'.unary:ℝ)*q + (U'.unary:ℝ)*q - 2*((a:ℝ)+b)^2*q) =
      2*((a:ℝ)-b)^2*q := by simp [U',V',unary]; ring
  rw [eq] at residue
  filter_upwards [residue.eventually (gt_mem_nhds he),
    h.path p hp u w D (route₁ a b U e) (route₂ a b),
    h.path p hp v w D rfl (route₂ a b)] with i hi hu hv
  have hx := (h.good i).brief
  have rk : ((x i).duet (x i).toBrief).rank = 1 := by rw [Good.duet_rank,h.rank,one_mul]
  exact lt_of_le_of_lt (Signal.Station.focus (Brief.duet_good hx hx) rk
    (Brief.duet_wide hx hx) (h.stop i U (-U)) (h.stop i 0 0) (h.stop i U' V')
    ((p i).nib_coprime _ _) ((p i).nib_coprime _ _)
    ((hx.tensor hx).rate (p i) D w) hu hv) hi

omit [Division] [Laws] [DeviationAPI] in
private lemma tiny (r : ℚ) (q ε : ℝ) (he : 0 < ε) :
    ∃ a b : ℚ, r = 2*(a^2-b^2) ∧ 2*((a:ℝ)-b)^2*q < ε := by
  have t : Tendsto (fun d : ℚ => 2*(d:ℝ)^2*q) (𝓝[>] 0) (𝓝 0) := by
    have s : Continuous (fun d : ℚ => 2*(d:ℝ)^2*q) := by fun_prop
    simpa [ContinuousWithinAt] using s.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)
  obtain ⟨d,hd,k⟩ := ((t.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
  change 0 < d at k
  let b := r/(4*d)-d/2
  refine ⟨d+b,b,?_,by simpa using hd⟩
  unfold b
  field_simp
  ring

include h

lemma prod_abs [Framed.FlatProductLaw] (U : Width Unit) :
    Tendsto (fun i => (prod x i U (-U)).dAbs 0) l (𝓝 0) := by
  choose p hp using fun i => Brief.dance (h.good i).brief (h.good i).brief
  have t : Tendsto (fun i => (prod x i U (-U)).dPlus 0) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
      (fun _ => ha.trans_le (Bundle.dPlus_nonneg _ _)), fun a ha => ?_⟩
    obtain ⟨_,_,e,k⟩ := tiny U.unary q a ha
    exact h.bound p hp U _ _ e _ k
  simpa [Bundle.dAbs,Bundle.dNeg,show (-U).unary = -U.unary by rfl] using
    t.add (t.sub (h.prod_deg U (-U)))

public theorem focused [Framed.FlatProductLaw] : Focused l x q := by
  intro U
  let z := (U.unary:ℝ)*q
  have t : Tendsto (fun i => |z + ((x i).D (-U)).avg|) l (𝓝 0) := by
    simpa [z,Bundle.avg,h.rank_D,show (-U).unary = -U.unary by rfl] using
      ((tendsto_const_nhds (x := z)).add (h.deg (-U))).abs
  have b := (h.prod_abs U).add t
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun i => Bundle.dAbs_nonneg _ _) (fun i => ?_)
  have le := Bundle.dAbs_tensor_ge ((x i).D U) ((x i).D (-U)) z
  rw [h.rank_D, one_mul] at le
  refine le.trans (sub_le_iff_le_add'.mp ?_)
  have a := (prod x i U (-U)).dAbs_lipschitz (z+((x i).D (-U)).avg) 0
  rw [prod, Bundle.tens_rank,h.rank_D,h.rank_D,one_mul,mul_one,sub_zero] at a
  exact (abs_le.mp a).2
