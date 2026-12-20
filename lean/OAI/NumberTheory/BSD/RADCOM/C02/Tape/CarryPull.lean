module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Carry
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI

/-!
# Composition of pulls on tapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent AR Filter

variable {M : WeightPlan} [MapAPI]
variable {F : Type} [Field F] [NumberField F] {d : Dim M}
variable {K : Type} [Field K] [NumberField K] {e : Dim M}
variable {J : Type} [Field J] [NumberField J] {r : Dim M}
variable {G : Geo M.scale} [GroupLaw G] [EA G]

variable {A : Op F d K e} {a : ℝ} {N N' N'' : Modulus}

/-- Composition for literals. -/
lemma Op.Bound.pull_eval (h : A.Bound a) (hw : N.width + a ≤ N'.width)
    (B : Op K e J r) (b : ℝ) (y : Em G (label J r N'')) :
    pull b (A.eval N N') (pull b (B.eval N' N'') y) =
      pull b ((B.comp A).eval N N'') y := by
  rw [← Quasi.pull_comp (B.quasi _ _) (A.quasi ..)]
  exact ((B.quasi _ _).comp (A.quasi _ _)).pull_tiny (h.tiny_comp B hw _) _ _

/-- Reduction after literals, without width hypotheses. -/
lemma Op.pull_reduce (A : Op F d K e) (B : Op K e J r)
    (h : ∀ᶠ i in limFilter, N''.val i ∣ N'.val i)
    (N : Modulus) (b : ℝ) (y : Em G (label J r N'')) :
    pull b (A.eval N N') (pull b (RHom.val (B.reduce N' N'')) y) =
      pull b ((B.comp A).eval N N'') y := by
  rw [← Quasi.pull_comp (RHom.quasi _) (A.quasi ..)]
  exact ((RHom.quasi _).comp (A.quasi _ _)).pull_tiny (A.tiny_reduce_comp B h _) _ _

/-- Commuting across digits. -/
lemma Op.Bound.pull_digit (h : A.Bound a) (hw : N.width + a ≤ N'.width)
    (p : Nat.Primes) (w b : ℝ) (y : Em G (label K e (radix p w))) :
    pull b (A.eval N N') (pull b (digit K e N' p w) y) =
      pull b (digit F d N p w) (pull b (RHom.val (A.reduce _ _)) y) :=
  (h.pull_eval hw (Op.id K e) b y).trans
    ((Op.id F d).pull_reduce A (.of_forall fun _ => dvd_refl _) N b y).symm

end OAI.NumberTheory.BSD.RADCOM.Tape
