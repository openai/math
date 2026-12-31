module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Marquee
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Show
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Count
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.OnBridge

/-!
# Projection formula from the applause console

This gives the extra projection formula for the FIN globe's bridge,
alongside two of the properties used in `SplitReflection.result`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open FIN CMP Studio Local Tower
open scoped NNReal

private lemma eq_iff {R : Type} [Ring R] {J : Hilt R} (F : Bridge J) (r : F.Rules)
    (U : Submodule R F.P) (sub : F.read ≤ U) (ker : ∀ a, J.o a = 0 ↔ F.a a ∈ U) (e a) :
    F.a a - F.base e ∈ U ↔ J.o a = r.proj e := by
  change _ ↔ J.o a = J.o (r.rep e)
  rw [← sub_eq_zero, ← map_sub, ker, map_sub]
  have h := sub (r.rep_ok e)
  constructor
  · intro h'
    rw [← sub_sub_sub_cancel_right (F.a a) (F.a (r.rep e)) (F.base e)]
    exact U.sub_mem h' h
  · intro h'
    rw [← sub_add_sub_cancel (F.a a) (F.a (r.rep e)) (F.base e)]
    exact U.add_mem h' h

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
  {X : Ob A.E.R} (C : Bench.Console g X)
  {k : ℝ} {reflection : X → Prop} {strict : Prop}
  {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'}

private def stack : Submodule A.E.R C.P.VP where
  carrier := {x | C.Matte x}
  zero_mem' i := (C.P.cloth i).zero_mem
  add_mem' hx hy i := (C.P.cloth i).add_mem (hx i) (hy i)
  smul_mem' r _ hx i := (C.P.cloth i).smul_mem r (hx i)

local notation "M" => Q.mill w t t' le

open Bench in
private lemma shade_local (rd : (M).Ready p)
    (r : (C.marquee w t t' le).Rules)
    (d : Q.Dummy w) (tu : C.Tuned k reflection strict) :
    (shade (r.bridge rd) (r.settled rd)).Local where
  vertex := ⟨fun x => (pile (C.P.log C.info x)).comap
    ((C.P.vm x (Q.wide w t)).tag g.night),
    fun a => C.read (C.a w t (piL (M).A p a))⟩
  edge := ⟨fun e => (pile (C.P.logY C.info e)).comap
    ((C.P.y e (Q.wide w t')).tag g.night),
    fun b => C.obs (C.b w t' (piL (M).B p b))⟩
  split a ha := (C.read (C.a w t (piL (M).A p a))).mpr (fun x => tu.floor.vm_le tu.works x
    (((tu.floor.box (Site.vertex x) .a d t).splits _).mpr (ha x)))
  splits b hb e :=
    ((tu.floor.box (Site.long e) .b' d t').splits _).mp
      (pile_mono (C.P.logY_le C.info e) ((C.obs (C.b w t' (piL (M).B p b))).mp hb e))

theorem console (ready : (Q.mill w t t' le).Ready p)
    (tour : Q.Tour ok) (d : Q.Dummy w) (hne : w ≠ arch)
    (ht : Q.Hot w t) (m : LongTrip Q.toRoute ok w t t')
    (tuned : C.Tuned k reflection strict) :
    ∃ f : X →ₗ[A.E.R] ready.hilT.T,
      Counts ready f (fun e a => C.Frame e (C.a w t (piL (M).A p a))) ∧
      (∀ e, reflection e → Q.raze.L p (f e) = 0) ∧
      (∀ e, ∃ a, ready.hilT.o a = f e) ∧
      ∀ e a, C.Matte (C.a w t (piL (Q.mill w t t' le).A p a) - C.base e) ↔
        ready.hilT.o a = f e := by
  have s := tuned.split d ht m le
  have r := s.toRules.bridge ready
  refine ⟨r.proj, ?_, ?_, fun e => ⟨r.rep e,rfl⟩, ?_⟩
  · refine ⟨_, shade_local C ready s.toRules d tuned, OnBridge.presents r _ ?_ ?_⟩
    · intro e
      obtain ⟨a,h⟩ := tuned.frame d ht e
      obtain ⟨a,rfl⟩ := (piL (M).A p).surjective a
      exact ⟨_,h⟩
    · exact fun _ _ => tuned.framed_read
  · intro e h
    obtain ⟨a,h1,h2,-⟩ := s.beam e h
    obtain ⟨a,rfl⟩ := (piL _ p).surjective a
    rw [r.proj_eq (a := a) h1]
    exact Bench.raze_zero tour hne ht ready a h2
  · exact eq_iff _ r (stack C) (fun _ => C.matte _) (fun a =>
      (ready.kernel a).trans (tuned.splits d le _))

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
