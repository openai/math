module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Input to run transport, allowing sector tests whose source towers vary -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
open Arith Meters _root_.Filter

variable {K : LabelKit} {T : Script K} [HaveSun]
    {B : Base} [Full B.R] {rate : Lab K → ℝ} {k : PosReal}
    {E : Set Nat.Primes}

section
variable {G : Regs K.groupoid B.R}

structure Ready (Q : Run B T G) (E : Set Nat.Primes) (rate : Lab K → ℝ) (k : PosReal)
    : Prop extends Q.Fired E rate k where
  sample_sq {p} (hp : p ∈ E) (e : (B.prime p).Eval) (i : T.samples.Name p) :
    dist (Q.eval e i) 0 ^ 2 = k.val * T.samples.sq i
  shot_sq (i) : dist (Q.shot i) 0 ^ 2 = k.val * T.shots.mass i

lemma ready [EvalRank] {Q : Run B T G}
    (hf : Q.Fired E rate k) (hc : Q.Correct E rate k) (he : E.Nonempty) :
    Q.Ready E rate k := by
  have hz (p) (e : (B.prime p).Eval) (L) :
      (Q.castEval e).play.eval (.anchor L 0) = 0 := by
    change (B.prime p).sections.rep ((B.prime p).canSun (Q.line L 0)) e = 0
    rw [hf.lines.rail.zero,(B.prime p).rep_canSun]
    rw [← dist_eq_zero,e.canSun.dist_zero,dist_self]
  refine ⟨hf,?_,?_⟩
  · intro p hp e i
    have h := hc hp e (.sample i 0) trivial
    rw [hz] at h
    simp at h
    exact h
  · intro i
    obtain ⟨p,hp⟩ := he
    obtain ⟨e⟩ : Nonempty (B.prime p).Eval := inferInstance
    have h := hc hp e (.shot i 1 0) trivial
    rw [hz] at h
    change dist ((B.prime p).sections.rep ((B.prime p).canSun
      (dilate (((1 : NNReal) : ℝ)) (Q.shot i))) e) 0 ^ 2 = _ at h
    rw [(B.prime p).rep_canSun,e.canSun.dist_zero] at h
    simpa [one_dilate] using h

end

variable {I : Type} {U : UFrame I} {A : I → Base}
    [∀ i, Full (A i).R] {F : ∀ i, Regs K.groupoid (A i).R}

structure Parcel (r : Base.Relay U A B) (P : ∀ i, Run (A i) T (F i))
    (D : I → Set Nat.Primes) (E : Set Nat.Primes) (rate : Lab K → ℝ) (k : PosReal)
    : Prop where
  primes (p) (hp : p ∈ E) : ∀ᶠ i in U.f, p ∈ D i
  ready (i) : (P i).Ready (D i) rate k
  level : (∀ i, (P i).Level k) ∨ Subsingleton I
  tests {p} (hp : p ∈ E) {e : (B.prime p).Eval} (s : (r.prime p).Sample e)
    {L c} {x y : T.T p L} {b} (h : T.Request rate c x y b) (hc : c.holds (B.sectors e)) :
    ∀ᶠ j in s.V.f, dist (((P j.1).castEval j.2).eval x) (((P j.1).castEval j.2).eval y) ^ 2
      = k.val * b

omit [Full B.R] in
lemma parcel [EvalRank] {r : Base.Relay U A B} {P : ∀ i, Run (A i) T (F i)}
    (hs : ∀ {p} {e : (B.prime p).Eval} (s : (r.prime p).Sample e) L,
      ∀ᶠ j in s.V.f, (A j.1).sectors j.2 L = B.sectors e L)
    {D : I → Set Nat.Primes}
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i) (hne : ∀ i, (D i).Nonempty)
    (hf : ∀ i, (P i).Fired (D i) rate k) (hc : ∀ i, (P i).Correct (D i) rate k)
    (hl : (∀ i, (P i).Level k) ∨ Subsingleton I) :
    Parcel r P D E rate k := by
  refine ⟨he,fun i => ready (hf i) (hc i) (hne i),hl,?_⟩
  intro p hp e s L c x y b h hb
  have ha : ∀ᶠ j in s.V.f, c.holds ((A j.1).sectors j.2) := by
    cases c with
    | always => exact Eventually.of_forall fun _ => trivial
    | sector K v =>
      filter_upwards [hs s K] with j hj
      exact hj.trans hb
  filter_upwards [ha,s.proj.eventually (he p hp)] with j hj hj'
  exact hc j.1 hj' _ h hj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
