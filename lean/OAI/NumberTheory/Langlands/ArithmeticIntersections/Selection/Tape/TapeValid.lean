module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid

/-! # Agreement on a set of primes -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape
open Arith Meters

variable {B : Base} {K : LabelKit} {o : Loom K} {T : Script K} {E I : Set Nat.Primes}

section
variable [HaveSys] [LengthComplete B.R.G] {S : Stage B o} {P Q R : Tape S T}

theorem Agrees.refl : P.Agrees P E :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Agrees.symm (e : P.Agrees Q E) : Q.Agrees P E :=
  ⟨fun t _ hp i => (e.sample t hp i).symm, fun t i => (e.shot t i).symm⟩

theorem Agrees.trans (e : P.Agrees Q E) (f : Q.Agrees R E) : P.Agrees R E :=
  ⟨fun t _ hp i => (e.sample t hp i).trans (f.sample t hp i),
    fun t i => (e.shot t i).trans (f.shot t i)⟩

theorem Agrees.mono (e : P.Agrees Q E) (h : I ⊆ E) : P.Agrees Q I :=
  ⟨fun t _ hp => e.sample t (h hp), e.shot⟩

theorem Agrees.eval (e : P.Agrees Q E) (t) {p} (hp : p ∈ E) (ω) (i : T.samples.Name p) :
    P.eval t ω i = Q.eval t ω i := by
  unfold Tape.eval
  rw [e.sample t hp]

theorem Agrees.eq (e : P.Agrees Q Set.univ) : P = Q := by
  cases P; cases Q
  congr
  · funext t p i
    exact e.sample t (Set.mem_univ _) i
  · funext t i
    exact e.shot t i

theorem Tight.congr (w : P.Tight E) (e : P.Agrees Q E) : Q.Tight E where
  sample hp i d := by
    simp_rw [← e.sample _ hp]
    exact w.sample hp i d
  shot i d := by
    simp_rw [← e.shot]
    exact w.shot i d

theorem Tight.mono (w : P.Tight E) (h : I ⊆ E) : P.Tight I :=
  ⟨fun hp => w.sample (h hp), w.shot⟩

end

variable [HaveSun] [Full B.R] {S : Stage B o} {P Q : Tape S T}

theorem Level.congr (w : P.Level) (e : P.Agrees Q E) : Q.Level := by
  intro t i b hb
  change LevelBudget (Q.shot t i) _
  rw [← e.shot]
  exact w t i b hb

theorem Agrees.casting (e : P.Agrees Q E) (t) {p} (hp : p ∈ E) :
    (P.run t).casting p = (Q.run t).casting p := by
  refine Casting.ext _ _ (fun _ _ => rfl) (e.sample _ hp) ?_
  intro i r
  change (B.prime p).canSun (dilate _ (P.shot t i)) = _
  rw [e.shot]
  rfl

theorem Agrees.castEval (e : P.Agrees Q E) (t) {p} (hp : p ∈ E)
    (ω : (B.prime p).Eval) : (P.run t).castEval ω = (Q.run t).castEval ω := by
  unfold Run.castEval
  rw [e.casting t hp]

theorem Valid.congr (w : P.Valid E) (e : P.Agrees Q E) : Q.Valid E where
  smooth t _ hp i := by rw [← e.sample _ hp]; exact w.smooth t hp i
  sampleGaussian t _ hp ω i := by rw [← e.eval _ hp]; exact w.sampleGaussian t hp ω i
  sampleCoh hp i := by
    simp_rw [← e.sample _ hp]
    exact w.sampleCoh hp i
  shotGaussian t i := by rw [← e.shot]; exact w.shotGaussian t i
  shotCoh i := by
    simp_rw [← e.shot]
    exact w.shotCoh i
  height t i b hb := by rw [← e.shot]; exact w.height t i b hb
  correct t _ hp ω := by rw [← e.castEval _ hp]; exact w.correct t hp ω

theorem Valid.mono (w : P.Valid E) (h : I ⊆ E) : P.Valid I where
  smooth t _ hp := w.smooth t (h hp)
  sampleGaussian t _ hp := w.sampleGaussian t (h hp)
  sampleCoh hp := w.sampleCoh (h hp)
  shotGaussian := w.shotGaussian
  shotCoh := w.shotCoh
  height := w.height
  correct t _ hp := w.correct t (h hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape
