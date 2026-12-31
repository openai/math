module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Horizontal wire system from the core action

Build `s.D` and identify with `Core` and `act`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action

open WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] {s : Sample P G} (hs : s.Action)

private def sub : R.wires.Sub where
  mem {X} p := s.Core (R.ofN X) p
  top {X} := hs.core_top (R.neutral_ofN X)
  bot {X} := hs.core_bot (R.neutral_ofN X)
  sup := hs.core_sup
  inf := hs.core_inf
  map {X Y} f _ hp := hs.core_push hp (R.neutral_ofN Y) ⟨R.nObj.map f, rfl⟩
  pre {X Y} f _ hq := hs.core_pull hq (R.neutral_ofN X) ⟨R.nObj.map f, rfl⟩
  cyl Y X p hp := by
    rw [R.wires_cyl]
    exact hs.core_tRight hp (R.neutral_ofN Y)

variable [IsTopologicalGroup G]

private def emb (z : TimeGroup G) : hs.sub.sys.Emb hs.sub.sys where
  app {X} p := ⟨s.act (R.ofN X) z p.1, Core.act_core p.2 _⟩
  rk_app p := hs.rk_act p.2 z

  app_top {X} := hs.sub.incl.injective (hs.act_top (R.neutral_ofN X) z)
  app_bot {X} := hs.sub.incl.injective (hs.act_bot (R.neutral_ofN X) z)
  app_sup p q := hs.sub.incl.injective (hs.act_sup p.2 q.2 z)
  app_inf p q := hs.sub.incl.injective (hs.act_inf p.2 q.2 z)
  app_map {X Y} f p := hs.sub.incl.injective (hs.act_push p.2 (R.neutral_ofN Y)
    ⟨R.nObj.map f, rfl⟩ z)
  app_pre {X Y} f q := hs.sub.incl.injective (hs.act_pull q.2 (R.neutral_ofN X)
    ⟨R.nObj.map f, rfl⟩ z)
  app_cyl Y X p := by
    apply hs.sub.incl.injective
    change s.act (R.ofN (X ⊗ₒ Y)) z (R.wires.ten.cyl Y p.1) =
      R.wires.ten.cyl Y (X := X) (s.act (R.ofN X) z p.1)
    rw [R.wires_cyl, R.wires_cyl]
    exact hs.act_tRight p.2 (R.neutral_ofN Y) z

private def subact : R.wires.SubRightAct (TimeGroup G) where
  sub := hs.sub
  action := {
    act := hs.emb
    act_one := Emb.ext fun p => hs.sub.incl.injective (Core.act_one p.2)
    act_mul z w := Emb.ext fun p => hs.sub.incl.injective (hs.act_mul p.2 z w)
  }

include hs

private theorem spec : ∀ (X : R.N) (p : R.wires.pred X),
    (s.D.sub.mem p ↔ s.Core (R.ofN X) p) ∧
    (∀ z, s.D.eval z p = s.act (R.ofN X) z p) := by
  unfold D
  split
  · rename_i h; exact h.choose_spec
  · rename_i h
    refine (h ⟨hs.subact, fun X p => ⟨Iff.rfl, fun z => ?_⟩⟩).elim
    by_cases hp : s.Core (R.ofN X) p
    · exact hs.subact.eval_of_mem z hp
    · rw [hs.subact.eval_of_notMem z hp, act, dite_eq_right hp]

theorem D_mem {X : R.N} (p : R.wires.pred X) :
    s.D.sub.mem p ↔ s.Core (R.ofN X) p :=
  (hs.spec X p).1

theorem D_eval {X : R.N} (z : TimeGroup G) (p : R.wires.pred X) :
    s.D.eval z p = s.act (R.ofN X) z p :=
  (hs.spec X p).2 z

theorem D_continuous : s.D.IsContinuous := by
  rw [SubRightAct.isContinuous_iff]
  intro X p hp
  simp only [hs.D_eval]
  exact ((hs.D_mem p).mp hp).continuous

theorem D_closed : s.D.sub.MetricClosed := by
  intro X
  change IsClosed {p : R.wires.pred X | s.D.sub.mem p}
  simp only [hs.D_mem]
  exact hs.closed (R.ofN X)

theorem D_complete [R.Coherent] : s.D.sub.sys.Complete :=
  hs.D_closed.complete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action
