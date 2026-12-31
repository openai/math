module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switch.SwitchLaw

import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-! Intersecting graphs widened in each factor. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
namespace Slot

open scoped Ac

variable {C : Ac} {X Y Z : C}

lemma ker_le {S : PP C} {R : S.pred (bip X Y)}
    {a : Mor X Z} {b : Mor Y Z} {K : S.pred Z} {d : S.pred Y}
    (h : R ≤ link S.toRawPP a b K ⊔ S.map bip.inr d) :
    S.ker R ≤ S.pre a (K ⊔ S.map b d) := by
  rw [← ker_link S a b]
  apply S.pre_mono
  apply h.trans
  refine sup_le (S.pre_mono _ le_sup_left) ?_
  rw [link, ← S.map_le_iff, ← S.map_seq, bip.inr_desc, S.map_neg]
  exact le_sup_right

lemma image_le {S : PP C} {R G : S.pred (bip X Y)} {d : S.pred Y}
    (h : R ≤ G ⊔ S.map bip.inr d) (x) :
    S.image R x ≤ S.image G x ⊔ d := by
  have l : S.map bip.inr d ≤ S.pre (bip.fst : Mor (bip X Y) X) x := by
    rw [← S.map_le_iff, ← S.map_seq, bip.inr_fst, S.map_zero]; exact bot_le
  rw [RawPP.image, RawPP.image]
  refine (S.map_mono _ (inf_le_inf h le_rfl)).trans ?_
  rw [sup_comm G, sup_inf_assoc_of_le _ l, S.map_sup, ← S.map_seq,
    bip.inr_snd, S.map_aid, sup_comm]

lemma mulVal_le {S : PP C} {R G : S.pred (bip X Y)} {d : S.pred Y}
    (h : IsArrow S.toRawPP G) (l : R ≤ G ⊔ S.map bip.inr d) :
    S.mulVal R ≤ d := by
  refine (S.pre_mono _ l).trans ?_
  have e : S.pre bip.inr G = ⊥ := h.2
  rw [S.pre_sup_map,e,bot_sup_eq]

variable {S : RankPP C} {G : S.pred (bip X Y)}

lemma rk_wide (h : IsArrow S.toRawPP G) (d) :
    rk (G ⊔ S.map bip.inr d) = rk d + rk (⊤ : S.pred X) := by
  have e : S.pre bip.inr G = ⊥ := h.2
  have e' : S.map bip.fst G = ⊤ := h.1
  simp only [RankPP.rk_eq]
  rw [← S.len.mulVal_add_dom, RawPP.mulVal, RawPP.dom, S.pre_sup_map,
    e, bot_sup_eq, S.map_sup, e', top_sup_eq]

lemma wide_sp {P : RankPP C} (σ : Obs S P)
    (h : IsArrow S.toRawPP G) (h' : IsArrow P.toRawPP (σ.sp G)) (d) :
    σ.sp (G ⊔ S.map bip.inr d) = σ.sp G ⊔ P.map bip.inr (σ.sp d) := by
  symm
  apply eq_of_le_of_rk_ge
  · exact (sup_le_sup_left (σ.le_sp_map ..) _).trans (σ.le_sp_sup ..)
  · rw [rk_wide h', ← σ.sp_top]
    simp only [RankPP.rk_eq,σ.len]
    rw [← mul_add]
    exact (congrArg _ (rk_wide h d)).le

lemma arrow_of_large (h : rk (⊤ : S.pred X) ≤ rk G) (e : S.mulVal G = ⊥) :
    IsArrow S.toRawPP G := by
  refine ⟨eq_of_le_of_rk_ge le_top ?_,e⟩
  simp only [RankPP.rk_eq] at *
  rwa [← S.len.mulVal_add_dom, e, S.len.bot, zero_add] at h

lemma co_meet {ι : Type} (f : ι → S.pred X) (s : Finset ι) :
    rk (⊤ : S.pred X) - rk (s.inf f) ≤ ∑ i ∈ s, (rk (⊤ : S.pred X) - rk (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.inf_insert, Finset.sum_insert h]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have l := rk_mono (le_top (a := f i ⊔ s.inf f))
    simp only [RankPP.rk_eq] at *
    linarith only [l,S.len.sup_add_inf (f i) (s.inf f)]

lemma rk_top_bip (S : RankPP C) (X Y : C) :
    rk (⊤ : S.pred (bip X Y)) = rk (⊤ : S.pred X) + rk (⊤ : S.pred Y) := by
  simp only [RankPP.rk_eq, ← S.len.prod]
  simp [RawPP.prod]

end Slot

namespace Tower.Level.IsTape.Switchboard

open ArithmeticIntersections Arith Filter _root_.MeasureTheory Slot
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l}
    {E X Y : B.R.N} {w u : NNReal}
    {q p : Nat.Primes} {χ : L.CompactPt} {δ : ℝ}
    {f g H : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactArc]

variable (b : Switchboard hl χ H δ) (g : Profile L.K)

omit [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
lemma op_le (i : Fin b.n) :
    b.op g ≤ (b.sw i).op g ⊔ L.unary.map bip.inr (b.den g i) :=
  Finset.inf_le (f := b.factor g) (Finset.mem_univ i)

lemma large : L.unary.mass (hl.tight g ⊗ₒ b.E) ≤ rk (b.op g) := by
  let M := hl.tight g ⊗ₒ b.E
  have m : L.unary.mass M = g.mass * (t.mult * L.unary.mass b.E) := by
    have a : L.unary.mass (hl.tight g) = t.mult * g.mass := hl.ledgerOK.mass _
    rw [L.unary.mass_tensor,a]; ring
  have e (i) : rk (⊤ : L.unary.pred (bip M M)) - rk (b.factor g i) =
      (b.part i g).mass * (t.mult * L.unary.mass b.E) := by
    have k : rk (hl.kernel g.tightWidth (b.part i g)) =
        t.mult * (g.mass - (b.part i g).mass) :=
      (hl.holds_page _).rk_K (Profile.mass_le_mass (b.toFan.le i g))
    rw [rk_top_bip, factor, rk_wide ((b.sw i).arrow g), den, L.unary.rk_cyl, k]
    have m' : rk (⊤ : L.unary.pred M) = _ := m
    rw [m']
    ring
  have h := co_meet (b.factor g) Finset.univ
  simp_rw [e] at h
  rw [← Finset.sum_mul, b.sum_mass, ← m, rk_top_bip] at h
  change L.unary.mass M + L.unary.mass M - rk (b.op g) ≤ L.unary.mass M at h
  linarith only [h]

lemma res_le (i : Fin b.n) :
    χ.residue (b.op g) ≤ χ.residue ((b.sw i).op g) ⊔
      L.unary.map bip.inr (χ.residue (b.den g i)) := by
  let o := (L.compactCalendar.tangent χ).obs
  exact (o.mono (b.op_le g i)).trans
    (wide_sp o ((b.sw i).arrow g) ((b.sw i).arrow' g) _).le

lemma mul_le (i : Fin b.n) :
    L.unary.mulVal (χ.residue (b.op g)) ≤ χ.residue (b.den g i) :=
  mulVal_le ((b.sw i).arrow' g) (b.res_le g i)

lemma ker_le (i : Fin b.n) :
    L.unary.ker (χ.residue (b.op g)) ≤ L.unary.pre (hl.tight g ◁ₐ (b.sw i).α)
      (χ.residue (hl.backside g.tightWidth g (b.sw i).K) ⊔
        L.unary.map (hl.tight g ◁ₐ (b.sw i).β) (χ.residue (b.den g i))) :=
  Slot.ker_le (by rw [← (b.sw i).residue]; exact b.res_le g i)

end Tower.Level.IsTape.Switchboard
end OAI.NumberTheory.Langlands.FundamentalCurve
