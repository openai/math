module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Pool.Solved
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.AddTask

/-!
# Installing a seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script ArithmeticGeometry.Langlands.Script

variable [Serre.Available.{0}] {A : Anch} (P : Pool A)
  {μ J : Type}

namespace Pool

def Seeded (a : J → Aim μ) (m : Mark μ) : Prop :=
  ∃ (C : StageCat) (g : Grid C.cat (Context A μ)), P.ok C g ∧
    ∃ F w Y, Answers (g := g) (mass := 1) F a 0 w ∧ Witness F m Y ∧
      ∀ j b, Commute Y (w j b)

variable {P} {a : J → Aim μ}

lemma Solved.empty_seed (h : P.Solved a 0) : P.Seeded a 0 :=
  let ⟨C, g, k, F, w, r⟩ := h
  ⟨C, g, k, F, w, 1, r, Witness.one F, fun _ _ => Commute.one_left _⟩

variable [Finite μ]

lemma Solved.seed (t : Task μ) (h : P.Solved (addOne a t.aim) 0) :
    P.Seeded a (mark t.aim.target) := by
  obtain ⟨C, g, k, F, w, r⟩ := h
  refine ⟨C, g, k, F, w ∘ some, w none false,
    ⟨fun j => r.1 (some j), fun j i n => r.2 _ _ (fun e => n (Option.some.inj e))⟩,
    (r.1 none).witness t.vol_target, fun _ => r.2 none _ (by simp) false⟩

lemma Seeded.approx {m} (h : P.Seeded a m) (z : Stamp μ) {q}
    (hq : 0 ≤ q) (le : m ≤ tag q + mark z) :
    P.Solved (addOne a (.single z)) q := by
  obtain ⟨C, g, k, F, w, Y, r, s, c⟩ := h
  have v : Answers F a q w := ⟨fun j => (r.1 j).mono zero_le_one hq, r.2⟩
  refine ⟨C, g, k, F, _, v.addOne (s.single z hq le) ?_⟩
  rintro j (_|_) b
  · exact c j b
  · exact Commute.zero_left _

lemma Seeded.exact_single (z : Stamp μ) (h : P.Seeded a (mark z)) :
    P.Solved (addOne a (.single z)) 0 :=
  h.approx z le_rfl (by rw [map_zero, zero_add])

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
