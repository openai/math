module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Carousel
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric

/-!
# Crossing of plates — lifting generated slots across specialization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter


section
variable {K : Ac.{0}} [Tensor K] {P Q W : WireSys K}

/-- Active formulation. -/
structure Flare (r : P.Spec Q) (i : Q.Emb P) (W : WireSys K) where
  shade : P.Spec W
  lit : Q.Emb W
  inc {X} (p : Q.pred X) : shade.sp (i p) = lit p
  dom {X} (p q : P.pred X) : rk (r.sp p ⊔ r.sp q) ≤ rk (shade.sp p ⊔ shade.sp q)

namespace Flare

theorem lifted {r : P.Spec Q} {i : Q.Emb P} (F : Flare r i W)
    {X} {p q a : P.pred X} (hp : p ≤ a) (hq : q ≤ a) (h : r.sp a = r.sp p ⊔ r.sp q) :
    F.shade.sp a = F.shade.sp p ⊔ F.shade.sp q := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (F.shade.mono hp) (F.shade.mono hq)) ?_
  rw [F.shade.rk_sp, ← r.rk_sp,h]
  exact F.dom p q

variable {r : P.Spec Q} {i : Q.Emb P} {V : WireSys K.op}
    (s : P.op.Spec V) (l : Q.op.Emb V)

set_option backward.isDefEq.respectTransparency.types false in
def fromOp
    (inc' : ∀ {X} (p : Q.op.pred X), s.sp (i.op p) = l p)
    (dom' : ∀ {X} (p q : P.op.pred X),
      rk (r.op.sp p ⊔ r.op.sp q) ≤ rk (s.sp p ⊔ s.sp q)) : Flare r i V.op where
  shade := s.op.comp P.opOp.spec
  lit := l.op.comp Q.opOp
  inc p := inc' p
  dom {X} p q := by
    let sh := s.op.comp P.opOp.spec
    have m : V.mass X.op = Q.mass X := by
      have h := l.rk_app (⊤ : Q.op.pred X.op)
      rwa [l.app_top,V.rk_top,Q.op.rk_top,Q.mass_op] at h
    have h : rk (sh.sp p ⊓ sh.sp q) ≤ rk (r.sp p ⊓ r.sp q) := by
      change V.mass X.op - rk (s.sp (P.toOp _ p) ⊔ s.sp (P.toOp _ q)) ≤ _
      rw [m,sub_le_comm]
      exact dom' (P.toOp _ p) (P.toOp _ q)
    change _ ≤ rk (sh.sp p ⊔ sh.sp q)
    rw [eq_sub_of_add_eq (rk_sup_add_rk_inf ..),
      eq_sub_of_add_eq (rk_sup_add_rk_inf (sh.sp p) _),r.rk_sp,r.rk_sp,sh.rk_sp,sh.rk_sp]
    exact sub_le_sub_left h _

end Flare
end

open FundamentalCurve Border TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J'] {X : B.R.N}
local notation "P" => L.prod J
local notation "Q" => L.prod J'
local notation "R" => T.prod J
local notation "ιₚ" => WireSys.Sub.incl (L.prodSub J)

namespace Carousel

variable {A : T.Atlas} (c : Carousel A L J J')
    {a b d t : ℝ} {u w : NNReal}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [LevelSourceAPI] [HaveDiagLength]

variable {s : Bite T.K} (hs : s.Stable L.H)

omit [LevelSourceAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagLength] in
theorem res_span (w) (p : (P).pred X) :
    c.wide (c.res.sp (c.span w p)) = ιₚ (c.span w p) := by
  let a := c.span w p
  have hz : (T.const c.y).mem (ιₚ a) := by
    rw [c.incl_span]; exact A.sections_const _ _ _
  obtain ⟨q,e⟩ := (Tower.ProductLaws.reindex_iff c.i (ιₚ a)).mpr (by
    intro y hy
    rw [c.hinge.range,not_not] at hy
    exact hy.symm ▸ hz)
  have hm : (L.prodSub J').mem q := by
    rw [← L.reindex_mem c.i,e]
    exact a.property
  have e' : c.inc ⟨q,hm⟩ = a := (ιₚ).injective e
  change c.wide (c.res.sp a) = ιₚ a
  erw [← e',inc,c.hinge.back]
  rfl

include hs
omit [LevelSourceAPI] in
theorem section_le (hw : s.width b ≤ w) (p : (P).pred X) :
    c.span w p ≤ c.slot s w b p := by
  apply (ιₚ).app_le_app.mp
  rw [c.incl_span,c.incl_slot hs hw]
  exact c.vertical.sections_le hw _

variable {W : WireSys B.R.N} (F : Flare c.res c.inc W)

omit [LevelSourceAPI] in
theorem generated (hw : s.width b ≤ w) (p : (P).pred X)
    {k} (hp : T.SlopeLower c.y (ιₚ p) k) (hk : (s.width b : ℝ) ≤ w + k) :
    F.shade.sp (c.slot s w b p) =
      F.shade.sp (c.span w p) ⊔ F.shade.sp (c.slot s w b ⊥) := by
  apply F.lifted (c.section_le hs hw p) (c.within hs hw p)
  apply c.wide.injective
  rw [c.wide.app_sup,c.res_slot hs hw,c.res_slot hs hw,c.res_span,c.incl_span,(ιₚ).app_bot,
    (c.dReady hw).wCut_bot]
  exact c.diag.generated hw hp hk

theorem cross_broad (hw : s.width b ≤ w) (p : (P).pred X)
    {k} (hp : T.SlopeLower c.y (ιₚ p) k) (hk : (s.width b : ℝ) ≤ w + k)
    (ha : s.width a ≤ w)
    (mask : F.shade.sp (c.kernel s w b) ≤ F.lit (c.res.sp (c.kernel s w a))) :
    F.shade.sp (c.slot s w b p) ≤ F.lit (c.res.sp (c.slot s w a p)) := by
  rw [c.generated hs F hw p hp hk]
  apply sup_le
  · have e : c.inc (c.res.sp (c.span w p)) = c.span w p :=
      (ιₚ).injective (c.res_span w p)
    rw [← e,F.inc]
    exact F.lit.app_le_app.mpr (c.res.mono (c.section_le hs ha p))
  · refine le_trans ?_ (F.lit.app_le_app.mpr (c.res.mono (c.within hs ha p)))
    rw [c.bot hs hw,c.bot hs ha,F.shade.sp_lcyl,c.res.sp_lcyl,F.lit.app_lcyl]
    exact W.ten.lcyl_mono X mask

omit [LevelSourceAPI] in
theorem cross_descend (hu : s.width b ≤ u) (hw : u ≤ w) (p : (P).pred X)
    (ha : s.width a ≤ u)
    (h : F.shade.sp (c.slot s w b p) ≤ F.lit (c.res.sp (c.slot s w a p))) :
    F.shade.sp (c.slot s u b p) ≤ F.lit (c.res.sp (c.slot s u a p)) := by
  rw [← c.probeX hs ha hw,F.lit.app_pre,← W.map_le_iff]
  exact le_trans (F.shade.inc _ ((P).map_le_iff.mpr (c.probeY hs hu hw p).ge)) h

omit [LevelSourceAPI] in
theorem continuous (hu : s.width b ≤ u) : Continuous (c.slot s u b (X := X)) := by
  let K : NNReal := ⟨(A.vertical c.y).mult * s.width b,
    mul_nonneg (c.vReady hu).mult_pos.le (s.width b).property⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun p q => ?_).continuous
  rw [← (ιₚ).dist_app p q, ← (ιₚ).dist_app,c.incl_slot hs hu,c.incl_slot hs hu]
  exact (c.vReady hu).dist_wCut_le _ _

theorem cross (hu : s.width b ≤ u) (ha : s.width a ≤ u)
    (mask : ∀ l : ℝ, ∃ w : NNReal, l ≤ w ∧
      F.shade.sp (c.kernel s w b) ≤ F.lit (c.res.sp (c.kernel s w a)))
    (p : (P).pred X) :
    F.shade.sp (c.slot s u b p) ≤ F.lit (c.res.sp (c.slot s u a p)) := by
  obtain ⟨g,tg,_,low,act⟩ := T.canSmooth c.y X
  let q (n : ℕ) : (P).pred X := ⟨g n (ιₚ p),by
    refine L.mem_prodSub.mpr fun k hk => ?_
    erw [← act,L.mem_prodSub.mp p.property k hk]
    · rfl
    · exact Real.exp_zero⟩
  have tq : Tendsto q atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (Metric.tendsto_nhds.mp (tg _) ε hε).mono fun n hn => by
      rw [← (ιₚ).dist_app (q n) p]
      exact hn
  let := RankMetric.orderClosedTopology (W.pred (X ⊗ₒ A.tapeWire u))
  refine le_of_tendsto_of_tendsto'
    (F.shade.obs.continuous.continuousAt.tendsto.comp
      (((c.continuous hs hu).tendsto p).comp tq))
    ((F.lit.spec.comp c.res).obs.continuous.continuousAt.tendsto.comp
      (((c.continuous hs ha).tendsto p).comp tq)) fun n => ?_
  obtain ⟨w,h,m⟩ := mask ((u : ℝ)+n)
  have hw : u ≤ w := NNReal.coe_le_coe.mp
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) h)
  exact c.cross_descend hs F hu hw (q n) ha
    (c.cross_broad hs F (hu.trans hw) _ (low n (ιₚ p))
      ((NNReal.coe_le_coe.mpr hu).trans (le_sub_iff_add_le.mpr h)) (ha.trans hw) m)

end Carousel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
