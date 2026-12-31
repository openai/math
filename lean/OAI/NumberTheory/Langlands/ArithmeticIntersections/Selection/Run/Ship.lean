module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Lines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Parcel

/-! # Run transport over a relay -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
open Carry Arith Meters Filter ProbabilityTheory

variable [HaveSun] [Enamel]
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R]
    {r : Base.Relay U A B}
    {K : LabelKit} {T : Script K}
    {F : ∀ i, Regs K.groupoid (A i).R} {G : Regs K.groupoid B.R}
    {j : Junction r.p F G}
    {P : ∀ i, Run (A i) T (F i)} {Q : Run B T G}
    {D : I → Set Nat.Primes} {E : Set Nat.Primes}
    {rate : Lab K → ℝ} {k : PosReal}

structure Link (r : Base.Relay U A B) (j : Junction r.p F G)
    (P : ∀ i, Run (A i) T (F i)) (Q : Run B T G) (E : Set Nat.Primes) : Prop where
  line (L t) : (j.row L).Drawing (fun i => (P i).line L t) (Q.line L t)
  shot (a) : (j.row _).Drawing (fun i => (P i).shot a) (Q.shot a)
  sample {p} (hp : p ∈ E) (a : T.samples.Name p) :
    (r.prime p).Placed (j.row _) (fun i => (P i).sample a) (Q.sample a)

lemma Link.correct (l : Link r j P Q E) (h : Parcel r P D E rate k) :
    Q.Correct E rate k := by
  intro p hp e L c x y b hh hc
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
  have move {L} (z : T.T p L) : s.Reaches (j.row L)
      (fun i => ((P i.1).castEval i.2).eval z) ((Q.castEval e).eval z) := by
    induction z with
    | anchor L t => exact ((r.prime p).sun_drawing (l.line L t)).reaches s
    | sample a => exact (l.sample hp a).reaches s
    | shot a t =>
      exact ((r.prime p).sun_dilate (l.shot a) t.prop).reaches s
    | push g _ hz => exact hz.act (j.iso g)
    | tens _ _ hx hy => exact (hx.mul hy).act (j.mul _ _)
  exact tendsto_nhds_unique_of_eventuallyEq (((move x).tendsto_dist (move y)).pow 2)
    tendsto_const_nhds (h.tests hp s hh hc)

lemma Parcel.ship (j : Junction r.p F G) (h : Parcel r P D E rate k)
    {b : ∀ L, ℝ → B.R.generic (G.row L)}
    (hb : LineReq b (fun L => k.val * rate L))
    (hl : ∀ L t, (j.row L).Drawing (fun i => (P i).line L t) (b L t)) :
    ∃ Q : Run B T G, Q.line = b ∧ Link r j P Q E ∧
      Q.Fired E rate k ∧ Q.Correct E rate k ∧
      ((∀ i, (P i).Level k) → Q.Level k) := by
  have budget a n (hn : n ∈ T.shots.budget a) :
      (∀ i, LevelBudget ((P i).shot a) (k.val * n)) ∨ Subsingleton I :=
    h.level.imp_left fun hd i => hd i a n hn
  have shot a : ∃ z, (j.row _).Drawing (fun i => (P i).shot a) z := by
    obtain ⟨n,hn⟩ := T.shots.nonempty a
    apply (j.row _).draw (m := gaussianReal 0 (k.val * T.shots.mass a).toNNReal)
      (fun i => (F i).dim _) (G.dim _) _ (fun i => (h.ready i).shot_sq a)
      (budget a n hn)
    intro i
    rw [(h.ready i).shotGaussian,(h.ready i).shot_sq]
  have sample {p} (a : T.samples.Name p) :
      ∃ z, p ∈ E → (B.prime p).sections.Good z ∧
        (r.prime p).Placed (j.row _) (fun i => (P i).sample a) z := by
    by_cases hp : p ∈ E
    · have hx : Frost U (fun i => (P i).sample a) := by
        apply frost_of_gaussian (M := Real.sqrt (k.val * T.samples.sq a))
        filter_upwards [h.primes p hp] with i hi
        refine ⟨(h.ready i).smooth hi a,fun e => ⟨?_,(h.ready i).sampleGaussian hi e a⟩⟩
        exact Real.le_sqrt_of_sq_le ((h.ready i).sample_sq hi e a).le
      obtain ⟨z,hz⟩ := (r.prime p).place (j.row _) hx
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hf => (hp hf).elim⟩
  choose X hX using shot
  choose Y hY using @sample
  let Q : Run B T G := { line := b, shot := X, sample := Y }
  have l : Link r j P Q E := ⟨hl,hX,fun hp a => (hY a hp).2⟩
  refine ⟨Q,rfl,l,⟨hb,fun hp a => (hY a hp).1,?_,?_,?_⟩,l.correct h,?_⟩
  · intro p hp e a
    obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
    rw [dist_comm]
    apply (s.reaches_zero _).gaussian ((l.sample hp a).reaches s)
    filter_upwards [s.proj.eventually (h.primes p hp)] with i hi
    rw [dist_comm]
    exact (h.ready i.1).sampleGaussian hi i.2 a
  · intro a
    obtain ⟨i⟩ := NeBot.nonempty U.f
    rw [← (l.shot a).law i,(h.ready i).shotGaussian,(l.shot a).dist_sq i]
  · intro a n hn
    exact (l.shot a).cost (fun i => (F i).dim _) (G.dim _)
      (fun i => (F i).neutral _) (G.neutral _)
      (fun i => (h.ready i).height a n hn) (budget a n hn)
  · intro hd a n hn
    exact (l.shot a).budget (fun i => hd i a n hn)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
