module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BLine.HarmBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Unions

/-! # Jensen markings through transfer of sample points -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

open Geometry.Langlands
open Filter Arith Meters

variable {K : LabelKit} [HaveSun] {T : Script K}
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [Full B.R]
    {G : Regs K.groupoid B.R} {Q : Run B T G}
    {p : Nat.Primes} {E r k}

lemma rank_dab (hf : Q.Fired E r k) (hp : p ∈ E)
    (ω : (B.prime p).Eval) {L : Lab K} (x : T.samples.Draw p L) :
    rk (Q.dab ω x) = 0 := by
  have h := integral_displacement 0 (Q.dab ω x)
  rw [law_dab hf hp, ProbabilityTheory.integral_id_gaussianReal, LMS.rk_zero, sub_zero] at h
  exact h.symm

variable [∀ i, Full (A i).R]
    {F : ∀ i, Regs K.groupoid (A i).R}
    (R : Base.Relay U A B)
    (q : ∀ L, RowBridge R.p (fun i => (F i).row L) (G.row L))
    {d : Stencil T.samples}

lemma liftsOfPrints (P : ∀ i, Run (A i) T (F i))
    (hf : Q.Fired E r k) (hc : Q.Correct E r k) (hp : p ∈ E)
    (hx : ∀ j : T.samples.Name p,
      (R.prime p).Placed (q _)
        (fun i => (P i).sample j) (Q.sample j))
    (ho : ∀ᶠ i in U.f, ∀ (ω : ((A i).prime p).Eval)
      (L) (x : Tilt p (Cp p) → T.samples.Draw p L),
      Prints T x (fun z => (P i).dab ω (x z)) k)
    (hd : d.Valid T) :
    Marking.LiftsAt R (fun i => (P i).mark d) (Q.mark d) p := by
  rintro e s S V hV _ _ ⟨x,hs⟩
  rename_i L
  change s.flue.Lift V _ (fun z => Q.dab e (x z))
  refine ⟨tame_dab hf hc hp e hd hV hs, ?_, ?_⟩
  · simp only [rank_dab hf hp]
    exact BLine.harmOn_const _
  · refine ⟨_, q L, (fun j z => (P j.1).dab j.2 (x z)),
      Eventually.of_forall (fun _ => Stencil.Gen.mk x hs), ?_, ?_⟩
    · have h : ∀ {L} (a : T.samples.Draw p L),
          s.flue.Rel (q L) (fun j => (P j.1).dab j.2 a) (Q.dab e a) := by
        rintro _ ⟨i⟩
        exact (hx i).reaches s
      exact fun _ _ => h _
    · refine hd.stable_prints hV.isOpen hV.sub hs k ?_
      filter_upwards [s.proj.eventually ho] with j hj
      exact ⟨k, le_rfl, hj _ _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
open Filter Arith Meters
variable [HaveSun] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R]
    {K : LabelKit} {o : Loom K} {T : Script K}

theorem lifts (r : Base.Relay U A B) {D : I → Set Nat.Primes} {E : Set Nat.Primes}
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    {P : ∀ i, Swatch (A i) o T} {Q : Swatch B o T}
    (hp : ∀ i, (P i).Valid (D i))
    (hq : Q.Valid E)
    (q : ∀ t L, RowBridge r.p
      (fun i => ((P i).stage.regs t).row L) ((Q.stage.regs t).row L))
    (hs : ∀ p ∈ E, ∀ t (j : T.samples.Name p),
      (r.prime p).Placed (q t _) (fun i => (P i).tape.sample t j) (Q.tape.sample t j))
    (d : Stencil T.samples) (hd : d.Valid T) (p) (h : p ∈ E) :
    Marking.LiftsAt r (fun i => (P i).mark d) (Q.mark d) p := by
  apply Marking.liftsPlace_iSup
  intro t
  refine Run.liftsOfPrints r (q t) _ (hq.tape.toFired.run hq.stage t)
    (hq.tape.correct t) h (hs p h t) ?_ hd
  filter_upwards [he p h] with i hi
  exact fun _ _ _ => Run.prints ((hp i).tape.toFired.run (hp i).stage t)
    ((hp i).tape.correct t) hi _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
