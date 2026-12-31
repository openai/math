module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Compact.CompactAnswer

/-!
# Solvability in a pool
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script ArithmeticGeometry.Langlands.Script

variable [Serre.Available.{0}] {A : Anch} (P : Pool A)
  {μ J : Type}

namespace Pool

/-- A family is solvable with slack q. -/
def Solved (a : J → Aim μ) (q : Base μ) : Prop :=
  ∃ (C : StageCat) (g : Grid C.cat (Context A μ)), P.ok C g ∧
    ∃ (F : Frame g 1) (w : J → Couple g), Answers F a q w

lemma Solved.reindex {P} {a : J → Aim μ} {q} (h : Solved (A := A) P a q)
    {I : Type} {b : I → Aim μ} (f : I → J) (hf : Function.Injective f)
    (e : ∀ i, b i = a (f i)) : Solved P b q :=
  let ⟨C, g, k, F, w, r⟩ := h
  ⟨C, g, k, F, w ∘ f, fun i => by rw [e]; exact r.1 _, fun _ _ n => r.2 _ _ (fun x => n (hf x))⟩

lemma vacuous [IsEmpty J] (h : P.Supply μ) (a : J → Aim μ) : Solved P a 0 :=
  let ⟨C, g, k, ⟨F⟩⟩ := h 0
  ⟨C, g, k, F, isEmptyElim, isEmptyElim, isEmptyElim⟩

lemma Supply.more {P} (h : Supply (A := A) P μ) : Supply P (Option μ) := by
  intro n
  have e : More (Option μ) n = More μ (n + 1) := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg Option ih
  let R ν := ∃ (C : StageCat) (g : Grid C.cat (Context A ν)), P.ok C g ∧ Nonempty (Frame g 1)
  change R (More (Option μ) n)
  rw [e]
  exact h _

open Filter

variable [Finite μ] (a : J → Aim μ)

lemma limit {q : ℕ → Base μ} (v : Vanishes atTop q)
    (h : ∀ n, P.Solved a (q n)) : P.Solved a 0 := by
  choose C g ok H using h
  choose F w hw using H
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  exact ⟨_, _, P.ul U C g ok _, Compact.frame U F,
    Compact.answers U F (v.mono (Ultrafilter.of_le _)) a w
      (fun j => .of_forall fun i => (hw i).1 j)
      (fun j k n b c => .of_forall fun i => (hw i).2 j k n b c)⟩

lemma compact (h : ∀ t : Finset J, P.Solved (fun j : t => a j) 0) : P.Solved a 0 := by
  classical
  choose C g ok H using h
  choose F w hw using H
  let v t (j : J) := if hj : j ∈ t then w t ⟨j, hj⟩ else 0
  let U : UFrame (Finset J) := ⟨Ultrafilter.of atTop⟩
  have mem (j : J) : ∀ᶠ t in U.f, j ∈ t := Ultrafilter.of_le _
    ((eventually_ge_atTop ({j} : Finset J)).mono fun _ e => e (Finset.mem_singleton_self j))
  refine ⟨_, _, P.ul U C g ok _, Compact.frame U F,
    Compact.answers U F (Vanishes.zero _) a v ?_ ?_⟩
  · intro j
    filter_upwards [mem j] with t hj
    simp only [v, dite_eq_left hj]
    exact (hw t).1 ⟨j, hj⟩
  · intro j k n b c
    filter_upwards [mem j, mem k] with t hj hk
    simp only [v, dite_eq_left hj, dite_eq_left hk]
    exact (hw t).2 _ _ (fun e => n (congrArg Subtype.val e)) b c

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
