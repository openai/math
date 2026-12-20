module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Sector
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Score
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

namespace OAI.NumberTheory.BSD.RADCOM.C10.Arena.Valid
open Gallery Sheet OAI.NumberTheory.HeckeWeil.AR C11 Variation
variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
  {g : Gallery Φ}
variable {J Λ : Type} [Fintype J] [Nonempty J] [Fintype Λ]
variable [s.Law] [G.Complete] [G.PureRects]

section Valuation

variable {R : Type} [Fintype R] [Nonempty R] {A : Arena Φ J R Λ}
local notation "C" => J × Bool
local notation "D" => R × Bool
local notation "S" => g.score A.axis A.y
local notation "m" => g.d.P.mean A.laneMatch

private noncomputable def payoff (g : Gallery Φ) (A : Arena Φ J R Λ) (U : G.Cut) : ℝ :=
  g.score A.axis A.y (A.s.pull U) - g.score A.axis A.y A.s.lo

variable (h : A.Valid g.backdrop)
include h

private theorem tr_mean : (m).tr = g.center (D) := by
  classical
  have diag : (g.d.P.diag R).tr = g.center (D) := by
    rw [center, Fintype.card_prod, PairData.diag, HMat.tr_fintype, HMat.tr_fintype,
      Fintype.sum_prod_type]
    simp [HMat.diagonal]
    ring
  have tr (i) : (g.d.P.slope A.laneMatch i).tr = g.center (D) :=
    (HMat.tr_pull_eq _ (QMat.select_mul_adj (Equiv.injective _))).trans diag
  rw [PairData.mean, finsum_eq_sum_of_fintype, HMat.tr_sum]
  simp only [HMat.tr_smul, tr]
  rw [← Finset.sum_mul, h.frame.sum, one_mul]

private theorem pays :
    A.Payoff g.backdrop (Real.sqrt (2 * g.d.budget)) (payoff g A) where
  bot := sub_self _
  top := by
    rw [payoff, ← h.obj, h.slice.pull_full, h.frame.paint.score_same, sub_self]
  valuation u v := by
    unfold payoff
    rw [h.slice.pull_inf, h.slice.pull_sup, sub_add_sub_comm,
      g.score_val A.axis A.y (g.shows_local u.2) (g.shows_local v.2), ← sub_add_sub_comm]
  sub i u _ := by
    obtain ⟨e,p,hp,hl⟩ := h.sub_paint i u
    have hz := g.score_val A.axis A.y h.frame.paint.shows_lo p.shows_hi
    rw [hl, p.score_same] at hz
    rw [payoff, hp]
    linarith
  bound := by
    intro U V u v uv
    have hb := h.frame.paint.score_gap_bound (g.shows_local u.2) (g.shows_local v.2)
      (A.s.lo_le_pull _) (A.s.pull_le_hi _) (A.s.pull_mono uv)
    rw [h.slice.len_pull (by rw [h.obj]; exact v.1),
      h.slice.len_pull (by rw [h.obj]; exact u.1), add_sub_add_right_eq_sub,
      h.frame.paint.mass, h.frame.sum, mul_one, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat] at hb
    have hd := g.laws.budget_pos
    rw [payoff, payoff, sub_sub_sub_cancel_right, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hb.trans_eq (by ring))

variable [s.FirstVar] [s.EndpointLaw] [DecidableEq R] [G.Linear KB]

private theorem payoff_le {gd : Guard G} {w : Quat A.lane.total (R × Bool)} {d : w.Display}
    (pass : g.S.Pass s.beta gd A.axis A.y A.s m d)
    {U} (hu : A.Local g.backdrop U) (hr : w.letter.row.Reg U) :
    payoff g A U ≤ (w.letter.row.deg U).tr := by
  have hlen : len A.s.hi = 1 + len A.s.lo := by
    rw [← h.rk, ← h.obj, h.slice.rk_obj, sub_add_cancel]
  have bound := g.score_le A.axis A.y (g.shows_local hu.2)
  rw [h.slice.len_pull (by rw [h.obj]; exact hu.1)] at bound
  rw [payoff, pass.degree hr, h.frame.paint.q_lo, mac_eq_mean, HMat.tr_sub, HMat.tr_sub,
    HMat.tr_neg, HMat.tr_smul, h.tr_mean, h.frame.paint.score_same,
    h.frame.paint.score_hi, hlen]
  linarith

end Valuation

variable [s.FirstVar] [s.EndpointLaw] [s.Var] [s.N.FullScale]
  [G.Ab] [G.ProductLength] [G.Linear KB]
  [Φ.Total] [Φ.Rect] [Φ.LengthPreserving]

public theorem response {gd : Guard G} {r : ℕ} [Nonempty (Fin r)] {A : Arena Φ J (Fin r) Λ}
    (h : A.Valid g.backdrop) (gate : g.S.Gateway s.beta gd) (matcher : Matcher)
    (hoff : 0 < g.d.P.off) :
    ∃ w, StageA.Response (β := s.beta) g.d.P (Real.sqrt (2 * g.d.budget)) g.d.P.err
      g.backdrop A w ∧ gd.Holds w := by
  obtain ⟨w,d,pass,good⟩ := h.frame.display gate
  obtain ⟨e,T,cert⟩ := matcher (β := s.beta) g.laws.laws (g.audit gate) hoff h.frame.valid good
  obtain ⟨valid,guard⟩ := pass.finish e cert.success
  have reg {U} (hu : A.Local g.backdrop U) : w.letter.row.Reg U :=
    (pass.reg _).mpr ⟨hu.1,(g.shows_local hu.2).ok _⟩
  refine ⟨⟨w,e⟩, ?_, guard⟩
  refine {
    valid := valid
    lane_degree := h.lane_degree pass
    local_reg := reg
    lower := ⟨_, h.pays, fun _ hu => h.payoff_le pass hu (reg hu)⟩
    display := ⟨d,T,good,cert,?_⟩
    integral := ?_
    spectator := ?_ }
  · intro x b hx hz
    simpa only [Fintype.card_fin] using! h.frame.oneSide pass x b hx hz
  · intro x i
    refine pass.integral (f := A.E.inc i ⊚ A.E.pr i) ?_ ?_ x
    · rw [h.src]
      exact (A.E.inc_on i).comp (A.E.pr_on i)
    · exact h.lane i
  · intro y z t eq ht u
    exact pass.spectates eq ht u rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Arena.Valid
