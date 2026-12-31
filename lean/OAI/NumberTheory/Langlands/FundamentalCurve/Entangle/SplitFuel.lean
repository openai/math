module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Tangent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradePacket

/-!
# Rectangular inequality after splitting

Given scalar finiteness and the tangent inequality, we compute split
fuel and verify the inequality with arbitrary axial shifts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d f : L → ℝ} {n : ℕ} {G : FlagChain L n}

namespace Ledger

open Packet

def spread (G : FlagChain L n) (d : L → ℝ) (v : Fin n → ℝ) (x : ∀ i, G.Cell i) :=
  ∑ i, (part G d i (x i) + v i * rk (x i))

def expense (G : FlagChain L n) (d : L → ℝ) (v : Fin n → ℝ) :=
  ∑ i, (2*v i * (d (G.hi i)-d (G.lo i)) + (v i)^2 * G.mass i)

omit [CutOK L] in
lemma spread_linear (G : FlagChain L n) (d f : L → ℝ) (a b) (t : ℝ) :
    spread G d a + t • spread G f b = spread G (d+t • f) (a+t • b) := by
  funext x
  simp only [spread, part_add,part_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Usable.warm_spread (h : Usable G p d) (v) :
    Warm (GradeDomain G p) (spread G d v) :=
  Warm.pi (fun i => (h.cell i).shift (v i))

lemma Usable.real_spread (h : Usable G p d) (v) :
    (fuel (GradeDomain G p) (spread G d v)).toReal = total G p d + expense G d v := by
  refine (Warm.real_pi (fun i => (h.cell i).shift (v i))).trans ?_
  rw [h.total_sum, expense, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (h.cell i).real_shift (v i)

lemma Usable.spread_center (h : Usable G p d) :
    (fuel (GradeDomain G p) (spread G d (-avg G d))).toReal = rest G p d := by
  rw [h.real_spread,rest,sub_eq_add_neg]
  congr 1
  rw [expense,gram,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply,←mul_avg]
  ring

lemma Usable.rest_nonneg (h : Usable G p d) : 0 ≤ rest G p d := by
  rw [←h.spread_center]
  exact ENNReal.toReal_nonneg

end Ledger

open Ledger

namespace Packet

variable {α : Type*} [Fintype α]

omit [CutOK L] in section
variable (P : Packet L α) (G : FlagChain L n) (v : Fin n → Lor α)

lemma split_a : (P.split G v).a = spread G P.a (fun i => (v i).1) := by
  funext x; simp [split,a,spread,part,localM,Prod.fst_sum,mul_comm]

lemma split_b : (P.split G v).b = spread G P.b (fun i => (v i).2.1) := by
  funext x; simp [split,b,spread,part,localM,Prod.fst_sum,Prod.snd_sum,mul_comm]

lemma expense_split (hv : ∀ i, (v i).2.2 = 0) (t : ℝ) :
    expense G (P.a + t • P.b) ((fun i => (v i).1) + t • (fun i => (v i).2.1)) =
      expense G P.a (fun i => (v i).1) + 2*t*((P.split G v).e - P.e) +
        t^2 * expense G P.b (fun i => (v i).2.1) := by
  simp only [expense, split, add_sub_cancel_left,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cost,Lor.Q,Lor.pair,hv,a,b]
  ring

end

lemma Axial.split_rect {P : Packet L α} (hr : P.Axial p)
    (ha : Usable G p P.a) (hb : Usable G p P.b)
    {v : Fin n → Lor α} (hv : ∀ i, (v i).2.2 = 0) :
    (P.split G v).Rect (GradeDomain G p) := by
  let A := (P.split G v).a
  let B := (P.split G v).b
  let f := fun t : ℝ => (fuel (GradeDomain G p) (A + t • B)).toReal
  have h0 : f 0 = (fuel (GradeDomain G p) A).toReal := by simp [f]
  intro t ht
  change (fuel _ A).toReal + _ ≤ f t
  rw [←h0, mul_comm 2, mul_assoc]
  apply remove_slack _ _ (expense G P.b (fun i => (v i).2.1)) _ _ t ht
  · intro x hx
    rw [h0]
    dsimp only [A,B,f]
    rw [split_a,split_b,spread_linear,ha.real_spread,
      (ha.add (hb.smul hx.le)).real_spread, expense_split P G v hv]
    linear_combination hr.graded ha hb hx
  · intro x hx b hb'
    have hA : Warm (GradeDomain G p) A := by
      unfold A; rw [split_a]; exact ha.warm_spread _
    have hB : Warm (GradeDomain G p) B := by
      unfold B; rw [split_b]; exact hb.warm_spread _
    rw [h0]
    exact hA.seg hB hx.le hb'

end Packet

variable {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}

open Packet

namespace Chart

lemma grade_w (hg : c.IsGrade G) {X} (hx : X ∈ tests ι) :
    (c.grade G hg).w X = c.gW G X := by
  have he : (c.grade G hg).d X = fun u => ∑ i, (c.cell G hg i).d X (u i) := by
    funext u
    simp [grade,pi,d]
  rw [w,he]
  exact fuel_pi (fun i => (c.cell G hg i).raw hx)

lemma centerGrade_d (hg : c.IsGrade G) (X) :
    (c.centerGrade G hg).d X = spread G (c.d X) (-avg G (c.d X)) := by
  funext u
  rw [d,centerGrade_deg,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [mul_comm]; rfl

omit [CutOK L] in
lemma state_r (κ e) {X} (hx : X ∈ tests ι) :
    (c.state κ e G).r X = rest G c.reg (c.d X) := by
  rw [State.r,state_w c κ e G hx]
  rfl

lemma Good.centerGrade_w (hg : c.Good G) {X} (hx : X ∈ tests ι) :
    ((c.centerGrade G hg.reg).w X).toReal = rest G c.reg (c.d X) := by
  rw [w,centerGrade_d]
  exact (hg.usable hx).spread_center

lemma Good.state_r_eq (hg : c.Good G) (κ e) {X} (hx : X ∈ tests ι) :
    (c.state κ e G).r X = ((c.centerGrade G hg.reg).w X).toReal := by
  rw [state_r κ e hx, hg.centerGrade_w hx]

omit [CutOK L] in
lemma state_b (κ e) :
    (c.state κ e G).b = e - c.g G + cross κ (c.g G) := by
  change e + cross κ (c.g G) - c.g G = _
  abel

variable {I J : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}

lemma Rect.split (h : c.Rect κ e X Y) (hg : c.Good G)
    (v : Fin n → Lor (I×J)) (hv : ∀ i, X.Supported Y (v i).2.2)
    {R} (hr : ((c.packet κ e X Y).split G v).Reach
      (Allow (GradeDomain G c.reg) (X.Allowed Y)) R) :
    R.Rect (GradeDomain G c.reg) := by
  have hl := c.packet_lifting G κ e X Y hg.reg
  obtain ⟨Q,w,hQ,hw,rfl⟩ := hl.axial (hl.lift v hv hr)
  obtain ⟨ha,hb⟩ := hg.usable_reach hQ
  exact Axial.split_rect (h.axial hQ) ha hb hw

end Chart

open Chart

omit [CutOK L] in
lemma BaseAX.nonneg (h : BaseAX c κ e) (b) : 0 ≤ κ b := (h.coeff b).1.le

namespace AX

lemma grade (h : AX c κ e) (hg : c.Good G) :
    AX (c.grade G hg.reg) κ e where
  coeff := h.coeff
  sym := h.sym
  finite X hx := by rw [grade_w hg.reg hx]; exact hg.finite X hx
  rect X Y := by
    rw [rect_iff_reach,grade_packet]
    exact Rect.split (h.rect X Y) hg 0 (fun _ _ _ _ => rfl)

lemma centerGrade (h : AX c κ e) (hg : c.Good G) :
    AX (c.centerGrade G hg.reg) κ (e - c.g G + cross κ (c.g G)) where
  coeff := h.coeff
  sym X Y := by
    simp [h.sym,c.g_sees G hg.reg X Y,sees_cross κ (c.g G) X Y]
  finite X hx := by
    rw [w,centerGrade_d]
    exact ((hg.usable hx).warm_spread _).finite
  rect X Y := by
    rw [rect_iff_reach,centerGrade_packet c G κ e X Y hg.reg h.toBaseAX.nonneg]
    exact Rect.split (h.rect X Y) hg _ (c.supported_center G κ e X Y)

lemma legal (h : AX c κ e) (hg : c.Good G) :
    Legal (tests ι) (c.state κ e G) where
  off hx := by simp [state,State.mk,State.w,hx]
  g_pos X := c.g_nonneg G X
  h_pos hx hy := cross_nonneg h.toBaseAX.nonneg (c.g_nonneg G) hx hy
  w_smul hx ha := by
    rw [state_w _ _ _ _ ((tests_cone ι).smul ha hx),state_w _ _ _ _ hx,gW,d_smul]
    exact (hg.usable hx).total_smul ha
  r_pos hx := by rw [state_r _ _ hx]; exact (hg.usable hx).rest_nonneg
  convex hx hy ha hb he := by
    let C := tests_cone ι
    rw [hg.state_r_eq _ _ (C.add (C.smul ha hx) (C.smul hb hy)),
      hg.state_r_eq _ _ hx,hg.state_r_eq _ _ hy]
    exact (h.centerGrade hg).toBaseAX.convex.2 hx hy ha hb he
  euler hx hy := by
    rw [hg.state_r_eq _ _ hx,hg.state_r_eq _ _ ((tests_cone ι).add hx hy),state_b]
    exact (h.centerGrade hg).euler hx hy
