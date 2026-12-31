module
import OAI.NumberTheory.Langlands.EquivBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat.FlatChart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Clip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RawForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EquivCriterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Equivalence for flattened limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T Tw : I → Arith} {S Sw S' Sw' : Arith}
  {t : ∀ i, Map (T i) (Tw i)} {s : Map S Sw} {s' : Map S' Sw'}
  (l : ∀ i, ALim (V i) (R i) (t i))
  (k : ALim U T s)
  (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) s')


variable {l k w} {m : Map S S'}
  (f : Flattening (fun i => (l i).pass) k.pass w.pass m)

include f

private theorem rat (C : S.Bundle) (p) (h : (m.bundle C).Rational p) :
    ∃ q, m.g.sub q = p := by
  obtain ⟨A,B,⟨b⟩,⟨c⟩⟩ := exists_pair l k C
  obtain ⟨_,e⟩ := (f.bridge b c).exists_Cut p
  obtain ⟨X,e,t⟩ := e.lower
  rw [h.d_eq] at t
  obtain ⟨r,hr⟩ := exists_lt (S'.deg ((m.bundle C).sat p).obj)
  let P i := ∀ᶠ j in (V i).f, r ≤ (A i j).d (X ⟨i,j⟩)
  have hp : ∀ᶠ i in U.f, P i := U.eventually_bind.mp
    (t.eventually (le_mem_nhds (EReal.coe_lt_coe_iff.mpr hr)))
  have aux (i) : ∃ Y Z, (b i).Cut Y Z ∧
      (P i → (∀ j, Y j = X ⟨i,j⟩) ∧ r ≤ (B i).d Z) := by
    by_cases a : P i
    · obtain ⟨Z,hz⟩ := (b i).exists_Cut_of_tight
        (tight_of_bdd (fun j => X ⟨i,j⟩) r a)
      exact ⟨_,_,hz,fun _ => ⟨fun _ => rfl,hz.le_d a⟩⟩
    · exact ⟨_,_,(b i).Cut_bot, fun v => (a v).elim⟩
  choose Y Z a d using aux
  obtain ⟨q,hq⟩ := c.exists_Cut_of_tight (tight_of_bdd Z r
    (hp.mono fun i hi => (d i hi).2))
  exact ⟨q,((f.cut b c a hq).congr (U.eventually_bind.mpr
    (hp.mono fun i hi => .of_forall (d i hi).1))).unique e⟩


open Filter

variable [U.CI]

omit f in
private theorem flat_rows (l : ∀ i, ALim (V i) (R i) (t i))
    (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) s') (C : S'.Bundle) :
    ∃ (A : ∀ i j, (R i j).Bundle),
      Nonempty (Bridge w.pass (fun ij => A ij.1 ij.2) C) ∧ ∀ i, UI (V i) (A i) := by
  classical
  obtain ⟨_,⟨c⟩⟩ := w.exists_bridge C
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  have ht : Tendsto (fun ij : Sigma J => (n ij.1 : ℝ)) (U.bind V).f atTop :=
    tendsto_natCast_atTop_atTop.comp (hn.comp (U.bindFst V).tendsto)
  obtain ⟨M,⟨a⟩,h⟩ := c.clip ht
  obtain ⟨r,hr⟩ := a.ui.rank
  let row i j := M ⟨i,j⟩
  have hrow : ∀ᶠ i in U.f, UI (V i) (row i) := by
    filter_upwards [U.eventually_bind.mp hr] with i hi

    have := (l i).pass.coherent_src
    refine UI.of_escape ⟨r,hi⟩ (fun ε hε => ⟨n i,.of_forall (fun j => ?_)⟩)
    unfold Bundle.escape
    erw [(h ⟨i,j⟩).2.1,(h ⟨i,j⟩).2.2,add_zero]; exact hε.le
  let A i := if UI (V i) (row i) then row i else fun j => (R i j).unit
  have hu (i) : UI (V i) (A i) := by
    dsimp only [A]
    split
    · assumption
    · exact (l i).pass.unit.ui
  have e : ∀ᶠ ij in (U.bind V).f, M ij = A ij.1 ij.2 :=
    U.eventually_bind.mpr (hrow.mono fun i hi => .of_forall fun j =>
      (congrFun (ite_eq_left hi : A i = row i) j).symm)

  let b := w.pass.bridge (a.ui.eventuallyEq e)
  have : ∀ᶠ ij in (U.bind V).f, ∃ g : Mor (A ij.1 ij.2).obj (M ij).obj, g.IsIso := by
    filter_upwards [e] with ij eq
    rw [eq]
    exact ⟨_,Mor.IsIso.aid _⟩
  obtain ⟨g,hg⟩ := (U.bind V).eventually_exists.mp this
  exact ⟨A,⟨b.via (b.mor_isIso a g hg).iso⟩,hu⟩

private theorem covers : m.CoversBundles := by
  intro C
  obtain ⟨A,⟨a⟩,h⟩ := flat_rows l w C
  let b i := (l i).pass.bridge (h i)
  let c := k.pass.bridge ((ui_iff b).mp a.ui)
  exact ⟨_,⟨(f.bridge b c).comp a⟩⟩

private theorem wide (h : m.g.IsEquiv) : m.IsEquiv := by
  have := k.coherent
  have := w.coherent
  exact (covers f).isEquiv f.strong.d h

private theorem trim [Trimmed S] [Trimmed S'] [IsDense S'] : m.IsEquiv := by
  have := k.coherent
  exact wide f ((covers f).generic_of_rat (rat f))

omit f in
theorem flattenAPI [Serre.Available.{0}] [LiftAPI] [TrimFactorAPI] : FlattenAPI where
  wide l k w := by
    obtain ⟨_,⟨f⟩,e⟩ := exists_flattening l k w (Routes.id _ _)
    exact ⟨_,wide f (e (fun _ => AF.IsEquiv.id _) (AF.IsEquiv.id _) (AF.IsEquiv.id _)),⟨f⟩⟩
  trim l k w := by
    obtain ⟨_,⟨f⟩,-⟩ := exists_flattening l k w (w.routes _)
    exact ⟨_,trim f,⟨f⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat
