module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Anchor
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead

/-! # Anchoring from a marker containment -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open ArithmeticIntersections FundamentalCurve

theorem linger {C : Ac.{0}} [Tensor C] {S : WireSys C} {P : ℝ → WinRead S}
    (h : WinRead.Lines P) {d c} (pd : 0 < d) (pc : 0 ≤ c)
    {X} {x y : S.pred X}
    (hit : (P d).mark c X ≤ (P d).sp x ⊔ (P d).sp y) :
    rk (⊤ : (P d).pred X) - rk ((P d).sp x ⊔ (P d).sp y) ≤ c * (S.mass X - rk x) := by
  rw [← (h.good d).sp_top, (h.good d).rk_sp, max_eq_left pd.le, S.rk_top]
  rcases le_total c d with hcd|hdc
  · have l := rk_mono (sup_le (le_sup_left (a := (P d).sp x)) hit)
    rw [h.layered d c pc hcd] at l
    linarith only [l]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hdc (sub_nonneg.mpr (rk_mono le_top)))
    rw [mul_sub]
    have l := rk_mono (le_sup_left (a := (P d).sp x) (b := (P d).sp y))
    rw [(h.good d).rk_sp, max_eq_left pd.le] at l
    exact sub_le_sub_left l _

variable [GenericKit.{0}] [RankQuotients.{0}]
variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
    [Evaluators T.K]
    {L : T.Lock} {s : Audio L} {A : T.Atlas}

abbrev meter (T : Tower B) {p} (e : (B.prime p).Eval) : ℝ → WinRead T.unary :=
  (Tower.Level.full : T.Level).evalRead (some p) e

variable {e f} (h : s.Played A e f)
include h

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] in
private theorem lint_eq (d : ℝ) {X} (x y : L.unary.pred X) :
    lint d (s.r.still x) (s.r.still y) =
      rk (⊤ : (meter T e d).pred X) -
        rk ((meter T e d).sp (L.unarySub.incl x) ⊔ (meter T e d).sp (L.unarySub.incl y)) := by
  let P := (s.V.toAF.seq (win d)).rankPP.toRawPP
  have eq (t : PPTrial L.unary.pred Empty X) :
      rk (t.read (S := P) (fun i => Still.cut s.r.still d i)
          (fun _ => (Tau.tau 0 _).range)) =
        (meter T e d).val t (fun i => L.unarySub.incl i) (fun _ => 0) := by
    refine (h.printed d t (fun i => i) (fun _ => 0)).trans ?_
    exact (WinRead.chamber_val _ _ _ _ _ _ _).symm
  unfold lint
  rw [← Sb.rk_top]
  exact congrArg₂ (· - ·) (eq .top) (eq (.sup (.var (.inl x)) (.var (.inl y))))

variable [A.Valid] [A.Unit]

omit h in
def Hit (A : T.Atlas) [A.Valid] {p : Nat.Primes} (e : (B.prime p).Eval) :=
  ∀ {w} (hw : 0 ≤ w) {i j : Box (1/50)} {r d},
    0 ≤ r → i.mass+r ≤ w → j.mass ≤ w →
    0 < d → d ≤ j.lowerDepth p r →
    (meter T e d).mark (i.upperDepth p r) _ ≤
      (meter T e d).sp (A.unaryKernel hw i.profile) ⊔
      (meter T e d).sp (A.unaryKernel hw j.profile)

theorem anchored (lines : WinRead.Lines (meter T e)) (hit : Hit A e) :
    Anchored A s := by
  intro w hw i j r d nr hw' hj pd hd
  rw [lint_eq h]
  have pc : 0 ≤ i.upperDepth s.d.p r :=
    mul_nonneg (add_nonneg nr (mul_nonneg i.pos.le s.d.P_pos.le)) i.band.upper_pos.le
  apply le_trans (linger lines pd pc (hit (i := i) (j := j) hw nr hw' hj pd hd))
  apply le_of_eq
  congr 1
  have m := size L A hw false i (by linarith)
  rw [← (L.axis false).mass_eq, (L.axis false).rk_app] at m
  rw [← L.unarySub.incl.mass_eq]
  exact m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
