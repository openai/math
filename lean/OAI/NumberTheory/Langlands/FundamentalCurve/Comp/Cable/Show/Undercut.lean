module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Admission
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pocket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Survey
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Reverb

/-! Lower estimate by drops, and two-sided bounds on the active share. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith FundamentalCurve.Toric
open scoped Ac
variable {B : Base} [Venue B] {G : Type} [Finite G] {s : Spin}
  {L : ℝ} {t : Cable B L} {ι : Type} [Fintype ι] {k : Keys t ι}
  {P : Program s B G}
namespace Show
variable (r : Show P k) (v : Scene P)

open ArithmeticIntersections.Toric

def node (a : s.posn) : Fin s.d → Site := fun j => .ofDyad (a j).1

variable (K : Box L) (w : Loom (t.S K 0).gen (Fin s.d))

def Ahead (strong : Prop) (i j) :=
  r.desk.key i = r.desk.key j ∧ r.desk.base i < r.desk.base j ∧
  (strong → r.desk.base i + 4*r.gain v ≤ r.desk.base j)

/-- Upon dropping vertical depths with total tax ≥ h, we are spanned
by cells ahead; strongly ahead if total tax ≥ b. -/
def Angled (h b) :=
  ∀ i, ∃ y, k.cell K 0 i ≤ w.shape (node (r.desk.key i)) y ∧
    ∀ d ≤ y, h ≤ w.tax (y-d) →
    w.shape (node (r.desk.key i)) d ≤
      ⨆ j, ⨆ (_ : r.Ahead v (b ≤ w.tax (y-d)) i j), k.cell K 0 j

def shareAvg (β : ℝ → ℝ) (e h : ℝ) (n : ℕ) := averageStep n (β ∘ Survey.low e h)

structure Sweep (m : Motif P.U (Fin s.d)) (β : ℝ → ℝ) (e h b : ℝ) (n : ℕ) : Prop
    extends Survey w m e h n β where
  intro (i : ℕ) : i ≤ n → (r.trio v).Prelude K (w.base.age (i*h)) (t.mass K*i/n)
  angled : r.Angled v K w h b
  slack : n*h + 2*b < e
  thin : 2*h ≤ b
  thick a : r.paint a ≤ m.span (node a) b

def sheet (m : Motif P.U (Fin s.d)) (e) :=
  Pocket.tuck (t.S K 0) v.E P.U (m.cut w e)

variable {r v K w} {m : Motif P.U (Fin s.d)} {β e h b n}
  (g : r.Sweep v K w m β e h b n)

namespace Sweep

omit [Fintype ι] in
private lemma meet {z} (holds : (k.shade K 0).Holds z) (q : ι → Prop) :
    z ⊓ (⨆ j, ⨆ (_ : q j), k.cell K 0 j) ≤ ⨆ j, ⨆ (_ : q j), z ⊓ k.cell K 0 j := by
  rw [(k.shade K 0).through (fun _ => iSup_le fun _ => le_rfl) holds]
  refine iSup_mono fun j => ?_
  by_cases hj : q j
  · simp [hj]
  · simp [hj]

include g

lemma stroke {u} (z : 0 ≤ u) (holds : (k.shade K 0).Holds (w.base.age u))
    {i t' x a M} (l : h ≤ x) (bnd : u+t'+x < e)
    (sub : M ≤ m.span (node (r.desk.key i)) t')
    (cost : ∀ y ≥ x, ∀ j, r.Ahead v (b ≤ y) i j → (r.trio v).ahead i a j) :
    (r.trio v).Drops K (sheet v K w m e) (w.base.age u) i a M := by
  obtain ⟨y,cell,angle⟩ := g.angled i
  have beat : (r.trio v).beat K (w.base.age u) i ≤ w.foot u (node (r.desk.key i)) y :=
    le_inf (inf_le_right.trans cell) inf_le_left
  intro Y
  apply Pocket.drop
  refine (Sb.tensor_mono beat sub).trans
    (g.woven.lower le_sup_left (fun _ a => by cases a) z bnd fun d dy tax => ?_)
  refine le_trans (Sb.tensor_mono ?_ le_rfl) le_sup_right
  refine le_trans (le_inf inf_le_right (inf_le_left.trans (angle d dy (l.trans tax))))
    ((meet holds _).trans (iSup_mono fun j => iSup_le fun h =>
      le_iSup_of_le (cost _ tax j h) le_rfl))

lemma edge {i : ℕ} (l : i < n) : ((i+1 : ℕ) : ℝ)*h+b+b < e := by
  linarith [g.slack,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i+1 ≤ n from l)) g.pos.le]

lemma low {i : ℕ} (l : i < n) : b ≤ Survey.low e h i := by
  have q := g.edge l
  push_cast at q
  unfold Survey.low
  linarith [g.thin]

lemma done : (r.trio v).Done K (sheet v K w m e) (shareAvg β e h n) := by
  apply Trio.cycle _ g.steps (r.fitting v) _ (fun i => w.base.age (i*h)) g.toSurvey.zero
    g.toSurvey.full (fun _ _ => w.base.mono (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) g.pos.le)) g.intro
  intro i l
  have u := (g.intro _ l).holds
  have z := mul_nonneg (Nat.cast_nonneg (i+1)) g.pos.le
  refine ⟨fun j => m.span (node (r.desk.key j)) (Survey.low e h i), ?_, ?_, ?_, ?_⟩
  · exact fun j => g.share (fun a => (r.desk.key j a).1) _
  · exact fun j => (g.thick _).trans (m.mono_span _ (g.low l))
  · intro j
    refine g.stroke z u le_rfl ?_ le_rfl (fun _ _ _ a => r.ahead_pale v a.1 a.2.1)
    rw [Survey.low,Nat.cast_add,Nat.cast_one]
    linarith [g.pos]
  · exact fun _ => g.stroke z u (by linarith [g.pos,g.thin]) (g.edge l) (g.thick _)
      (fun _ f _ a => r.ahead_dark v a.1 (a.2.2 f))

lemma floor [Nonempty ι] : P.θ ≤ shareAvg β e h n := by
  refine (averageStep_const g.steps _).ge.trans (averageStep_le fun i l => ?_)
  apply le_of_mul_le_mul_right _ (r.trio v).live.pos
  let j : ι := Classical.ofNonempty
  have a := rk_mono ((g.thick (r.desk.key j)).trans (m.mono_span _ (g.low l)))
  exact Eq.trans_le ((r.fitting v).portion j).symm (a.trans
    (g.share (fun x => (r.desk.key j x).1) _).le)

lemma price [Nonempty ι] {W μ budget x η κ err}
    (small : ∀ y ≤ e, β y ≤ P.θ + κ)
    (pos : 0 < x) (wide : ∀ i, 1 + m.width i/w.base.freq.lo < x)
    (ηz : 0 ≤ η) (thin : x^s.d ≤ 1+η)
    (ez : 0 ≤ err)
    (fee : Trio.error t K W μ r.desk.d ≤ err)
    (total : K.band.lower * (r.C v*s.u^4 + κ*(4*r.gain v) + W*(η+4/n)) + err ≤ budget) :
    (r.trio v).Strong K (sheet v K w m e) W μ r.desk.d budget := by
  refine ⟨_, η+4/n, err, g.done,g.floor,?_,ez,fee,?_⟩

  · rw [sheet,Pocket.size]
    refine (mul_le_mul_of_nonneg_right (g.toSurvey.excess pos wide ηz thin) v.e.pos.le).trans ?_
    change _ ≤ t.mass K * (t.c*(v.E.tensor P.U).rank) * _
    rw [ext_rank,t.law.rank K le_rfl,ext_rank v.E P.U,shareAvg]
    exact le_of_eq (by ring)
  · apply le_trans _ total
    have u : shareAvg β e h n ≤ P.θ+κ := by
      rw [← averageStep_const g.steps (P.θ+κ)]
      exact averageStep_le fun i _ => small _ (sub_le_self _ (mul_nonneg (by positivity) g.pos.le))
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by change _ - P.θ ≤ _; linarith) (mul_nonneg (by norm_num) (r.gain_pos v).le)))
      le_rfl) K.band.lower_pos.le) le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Sweep
