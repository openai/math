module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Mist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Current
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Issued
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Frost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-! Proof of ArcBoth, given APIs. -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac
open Arith Recovery

variable {A : Arith} {J : Ribbon A.B}

private theorem id_push : J.push (TFun.id _) = J := by
  cases J
  unfold Ribbon.push
  congr
  · funext x y
    exact IsoA.refl_trans _
  · exact IsoA.refl_trans _

private theorem current_push (v : Speed) : J.push (current A v) = pulled J v := by
  unfold Ribbon.push pulled
  congr
  · funext x y
    exact IsoA.refl_trans _
  · exact IsoA.refl_trans _

variable [KernelPlusAPI] [PairAPI.{0}] (duel : Junction.PlainTheorem)
  (sing : ∀ (S : Arith) [Full S], SingAPI S.G)

include duel sing

variable [Full A] {I : Type} {R : I → Arith} {G : ∀ i, TFun A.B (R i).B} {c : Clock I}

private theorem swim_arc (j : J.Valid) (g : ∀ i, Gentle (G i))
    {S : Arith} [Full S] {p : Passage c.U R S} {F : Frame c S.B}
    (s : Swim (fun i => J.push (G i)) p F) (h : F.generic.Valid) : Arc h := by
  obtain ⟨m, l, cr⟩ := mist j g s
  revert h
  rw [F.generic_eq_push]
  intro h
  have := sing S
  exact Cloud.arc _ (Snow.frost_valid h m l cr) (Snow.frost_duels h m duel)

private theorem arc_plan (j : J.Valid) (g : ∀ i, Gentle (G i)) :
    ArcPlan c (fun i => J.push (G i)) := by
  intro A _ p F z
  have s := Swim.standard z
  constructor
  · exact swim_arc duel sing j g s
  intro S _ m hm
  exact swim_arc duel sing j g (s.after m hm (reg_of_coherent S))

theorem arcBoth_of : ArcBoth := by
  intro D _ J j I c
  constructor
  · have g : Gentle (TFun.id D.B) := ⟨fun _ => rfl, fun _ => id⟩
    rw [← id_push (J := J)]
    intro _ _ _ _ z
    exact arc_plan (R := fun _ => D) (c := c) duel sing j (fun _ => g)
      z
  · intro v
    rw [← show (fun i => J.push (current D (v i))) = (fun i => pulled J (v i)) from
      funext (fun _ => current_push _)]
    exact arc_plan (c := c) duel sing j
      (fun i => gentle_current D (v i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
