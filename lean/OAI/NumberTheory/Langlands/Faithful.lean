module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
import OAI.NumberTheory.Langlands.Meter.Read

/-!
# Faithfulness of level actions

The compact fiber acts faithfully on its system of cuts: for a cover this
follows from equivariance of cells of a regular label (on a nonzero interval
suffices), and for the completed tower from faithfulness on all Lie quotients.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Function

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
variable {G H : Type*} [Group G] [Group H] {a : S.SubRightAct G}

theorem action_act_eq_iff {g h : G} :
    a.action.act g = a.action.act h ↔
      ∀ ⦃X⦄ ⦃p : S.pred X⦄, a.sub.mem p → a.eval g p = a.eval h p := by
  constructor
  · intro e X p hp
    rw [eval_of_mem _ _ hp, eval_of_mem _ _ hp, e]
  · intro e
    refine Emb.ext fun p => a.sub.incl.injective ?_
    rw [← eval_incl, ← eval_incl]
    exact e (a.sub.incl_mem p)

theorem QuotientAction.act_eq {b : S.SubRightAct H} {f : G →* H} {g h : G}
    (hb : a.QuotientAction b f) (e : a.action.act g = a.action.act h) :
    b.action.act (f g) = b.action.act (f h) := by
  rw [action_act_eq_iff] at e ⊢
  intro X p hp
  rw [← hb.eval _ hp, ← hb.eval _ hp]
  exact e (hb.sub_le hp)

variable [MeasurableSpace G] [MeasurableEq G] [MeasurableMul G]

/-- Version applicable e.g. with `A` a scalar interval. -/
theorem faithful_of_meter {A : Type*} [Lattice A] [BoundedOrder A] [Ranked A] [Nontrivial A]
    (m : Meter A G) (j : A → S.pred X) (hi : Injective j)
    (hm : ∀ D, MeasurableSet D → a.sub.mem (j (m.cell D)))
    (he : ∀ g D, MeasurableSet D →
      a.eval g (j (m.cell D)) = j (m.cell ((· * g⁻¹) ⁻¹' D))) :
    Injective a.action.act := by
  intro g h e
  rw [action_act_eq_iff] at e
  have hmap (k : G) : Measurable fun x => x * k⁻¹ := measurable_id.mul_const _
  have hm' : m.map _ (hmap g) = m.map _ (hmap h) := by
    refine Meter.ext fun D hD => ?_
    rw [Meter.cell_map _ hD, Meter.cell_map _ hD]
    apply hi
    rw [← he _ _ hD, ← he _ _ hD]
    exact e (hm _ hD)
  obtain ⟨x, hx⟩ := (Meter.map_eq_iff.mp hm').exists
  exact inv_injective (mul_left_cancel hx)

theorem RegularLabel.faithful {m : S.Label X G} (hm : a.RegularLabel m) :
    Injective a.action.act := by
  have hmass := hm.pos
  rw [← S.rk_bot (X := X), mass] at hmass
  have : Nontrivial (S.pred X) := ⟨⊥, ⊤, ne_of_apply_ne rk hmass.ne⟩
  exact faithful_of_meter m id injective_id
    (fun D _ => hm.hasLabel D) (fun g D _ => hm.eval_cell g D)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Function

variable {B : Base} [B.R.NeutralTensor]

theorem IsCover.faithful {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableEq G] [MeasurableMul G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (hD : IsCover B D) :
    Injective D.fiber.action.act := by
  obtain ⟨_, _, _, hm⟩ := hD.regular
  exact hm.faithful

namespace Tower

variable [B.Valid] [LevelCoverAPI] [TowerCompletionAPI] [LieQuotientSeparationAPI]

theorem faithful (T : Tower B) [T.Valid] :
    Injective T.D.fiber.action.act := by
  intro g h e
  exact LieQuotientSeparationAPI.ext fun q => (Valid.level q).cover.faithful
    (((T.complete.quotient q).fiber (.map _)).act_eq e)

theorem Level.faithful {T : Tower B} [T.Valid] (L : T.Level) :
    Injective L.D.fiber.action.act := by
  cases L with
  | full => exact T.faithful
  | lie q => exact (Valid.level q).cover.faithful

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
