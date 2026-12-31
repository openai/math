module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Cheap
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.TimeGroup.Back
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# Existence and completeness of the low system
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open Filter ArithmeticIntersections
open scoped Topology

variable (B : Base) [B.R.NeutralTensor] (U : UFrame ℕ)

namespace Negative

theorem inhabited [RankQuotients.{0}] : Nonempty (Negative B U) := by
  obtain ⟨big, ⟨Q⟩⟩ := (WireSys.bdd_const U B.R.wires).exists_ul
  let low : big.Sub :=
    { mem := fun t => ∃ x, Cheap U x ∧ Q.cls x = t
      top := ⟨_, Cheap.top, Q.cls_top⟩
      bot := ⟨_, Cheap.bot, Q.cls_bot⟩
      sup := by
        rintro X _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨_, hx.sup hy, Q.cls_sup x y⟩
      inf := by
        rintro X _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨_, hx.inf hy, Q.cls_inf x y⟩
      map := by
        rintro X Y f _ ⟨x, hx, rfl⟩
        exact ⟨_, hx.map f, Q.cls_map f x⟩
      pre := by
        rintro X Y f _ ⟨y, hy, rfl⟩
        exact ⟨_, hy.pre f, Q.cls_pre f y⟩
      cyl := by
        rintro Y X _ ⟨x, hx, rfl⟩
        exact ⟨_, hx.cyl Y, Q.cls_cyl Y x⟩ }
  exact ⟨⟨big, Q, low, fun _ => Iff.rfl⟩⟩

variable {B U} (N : Negative B U)

theorem metricClosed [U.CI] : N.low.MetricClosed := by
  intro X
  refine isClosed_of_closure_subset fun t ht => ?_
  obtain ⟨x, rfl⟩ := N.Q.surj t
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have approx (k) : ∃ y : ℕ → B.R.wires.pred X,
      Cheap U y ∧ dist (N.Q.cls x) (N.Q.cls y) < ε k := by
    obtain ⟨t, ht, h⟩ := Metric.mem_closure_iff.mp ht (ε k) (hε k)
    obtain ⟨y, hy, rfl⟩ := (N.mem t).mp ht
    exact ⟨y, hy, h⟩
  choose y hy hd using approx
  have approx' (k) : ∀ᶠ n in U.f,
      dist (x n) (y k n) < ε k ∧ dist ((B.R.ofN X).d (y k n)).toReal 0 < ε k :=
    ((N.Q.tendsto_dist x _).eventually (gt_mem_nhds (hd k))).and
      (Metric.tendsto_nhds.mp (hy k).tendsto _ (hε k))
  obtain ⟨f, hf, h⟩ := U.diagonal approx'
  refine (N.mem _).mpr ⟨fun n => y (f n) n, ⟨fun n => (hy _).rat n, ?_⟩, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (h.mono fun n hn => (hn _ le_rfl).2.le) (hlim.comp hf)
  · exact (N.Q.eq_iff.mpr <| squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (h.mono fun n hn => (hn _ le_rfl).1.le) (hlim.comp hf)).symm

theorem complete [U.CI] : N.L.Complete :=
  have := N.Q.complete
  N.metricClosed.complete

theorem independent [B.R.wires.Independent] : N.L.Independent :=
  have := N.Q.independent
  inferInstance

end Negative

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## The second copy of a horizontal system via early translations
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Filter TimeGroup

namespace Camera

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G]
  (c : Camera) (a : B.R.wires.SubRightAct (TimeGroup G))

def early (n : ℕ) : a.sub.sys.Emb B.R.wires :=
  a.sub.incl.comp (a.action.act (tauBack (n + c.s)))

theorem cheap_early (hs : a.ScalesDegree) {X} (x : a.sub.sys.pred X)
    (hx : B.R.wireDeg (a.sub.incl x) ≠ ⊥) :
    Cheap c.U (fun n => c.early a n x) := by
  apply Cheap.of_lower (fun n => Real.exp (-(n + c.s)) * (B.R.wireDeg (a.sub.incl x)).toReal)
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) + c.s) c.U.f atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left c.center)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const
      (B.R.wireDeg (a.sub.incl x)).toReal
  · intro n
    rw [early, WireSys.Emb.comp_app, ← a.eval_incl, hs _ (a.sub.incl_mem x), scale_tauBack,
      EReal.coe_mul, EReal.coe_toReal _ hx]
    exact (B.R.ofN X).d_ne_top _

theorem ci : c.U.CI := ⟨id, tendsto_id.mono_right c.center⟩

/-- The literal translates are valid representatives (though perhaps not
cheap unless the cut is itself rational). -/
theorem exists_early (hs : a.ScalesDegree) (hd : a.sub.CodesDense) (N : Negative B c.U) :
    ∃ low : a.sub.sys.Emb N.L,
      ∀ {X} (x : a.sub.sys.pred X), N.Rep (low x) (fun n => c.early a n x) := by
  have := c.ci
  let e := N.Q.lift (c.early a)
  have h {X} (x : a.sub.sys.pred X) : N.low.mem (e x) := by
    have sub : {x : a.sub.sys.pred X | B.R.wireDeg (a.sub.incl x) ≠ ⊥} ⊆
        (e.app ⁻¹' (N.low.cuts X)) :=
      fun x hx => (N.mem _).mpr ⟨_, c.cheap_early a hs x hx, rfl⟩
    exact closure_minimal sub ((N.metricClosed X).preimage e.continuous) (hd X x)
  exact ⟨N.low.lift e h, fun _ => rfl⟩

end Camera

end OAI.ArithmeticGeometry.Langlands.Viaduct
