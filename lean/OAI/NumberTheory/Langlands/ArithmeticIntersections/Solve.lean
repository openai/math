module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMoves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.RealizationGenerate
import OAI.NumberTheory.Langlands.VoyageKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QProblem.QSmall
import OAI.NumberTheory.Langlands.LabelInstances
import OAI.NumberTheory.Langlands.Dilational

/-!
# Assembly of Q:realize sufficiency
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

private def relation {C : Ac} [Tensor C] [Rows C] {X Y : LMS C} (e : X.Embedding Y) :
    X.Rel Y where
  has x y := e x = y
  zero := e.map_zero
  act := by rintro _ _ _ _ rfl; exact fun i => e.map_act i _
  shift := by rintro _ _ _ rfl; exact fun t => e.map_shift _ t
  sum := by rintro _ _ _ _ _ _ rfl rfl; exact fun h => e.map_sum h _ _
  mul := by rintro _ _ _ _ _ _ rfl rfl; exact e.map_mul _ _

private theorem solve [CompletionTheory.{0}] [HaveCanSpec] [VoyageOverAPI] [AssemblyAPI]
    {R : Arith} [Full R] [Trimmed R] [BsClosed R] {G : SG.{0,0}}
    {L : LabelCat R.Bs G} [L.Law] {I : Type} [Fintype I] [Nonempty I] {v : I → R.Place}
    (hr : R.Abounds) {P : QProblem L v} (hp : P.Good) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ ∃ m : Map R S, m.Strong ∧
    ∃ σ : P.Solution m, (∀ i A (x : P.T i A), σ.Covers i x) ∧
      ∀ s X c, P.q.cap s X c → σ.Realizes X c := by
  let := hp.cone
  obtain ⟨a⟩ := AssemblyAPI.exists_assembly
    (fun U _ {_} => R.bs_generic_forced U) R.hnSection_bounded hp.budget
  let o : Origin a.c R := {
    r := L.inclR
    v := v
    weight := hp.weight
    gen := a.old
    loc := P.old
    sun := by intros; rw [a.sun, a.old_comm, hp.agrees]
    k := a.k_old
  }
  let := Rows.Regular.mixable R.Bs
  obtain ⟨S, _, ht, m, hm, f, ⟨j⟩⟩ := VoyageOverAPI.over hr o
  let σ : P.Solution m := {
    F := f.F
    neutral s := f.neutral _ (a.k_sensor s)
    over := j
    loc i := relation (f.loc i)
    isometric := by
      rintro i _ x y _ _ rfl rfl
      exact ((f.loc i).dist_map x y).symm
    old i _ x := f.agrees_loc o m j i rfl x
  }
  refine ⟨S, inferInstance, ht, m, hm, σ, (fun i A x => ⟨_, rfl⟩), ?_⟩
  intro s X c h
  obtain ⟨x, hx, hx'⟩ := a.hit h
  refine ⟨f.gen x, f.cost (a.k_sensor s) hx, ?_⟩
  intro i t _
  change f.loc i (P.sun i (dilate t (X i))) = _
  let := a.c.cone
  rw [← hx', ← (a.j i).map_dilate, ← a.sun, f.sun, f.gen.map_dilate]

public theorem solution [StrongMoves] [VoyageOverAPI] [AssemblyAPI] [HullAPI] : QAPI where
  all := solve
  small := by
    intro _ _ R _ _ _ G L _ I _ _ v hr P hp κ hk hR hG sites req hs hq
    obtain ⟨S, _, _, m, hm, σ, hc, hr⟩ := solve hr hp
    exact QProblem.exists_small sites req hk hR hG hs hq hm σ hc hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections
