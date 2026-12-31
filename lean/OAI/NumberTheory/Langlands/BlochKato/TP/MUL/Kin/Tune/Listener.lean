module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Rounding

/-!
Additive signal criterion for Tune.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin.Tune

open Studio Pixel Filter Scale

variable {C : ℕ → Type} {I : ℕ → Type} {J L B : Type} [Ring B]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable (l : LieQuotient K) (q : RowSeq I Nat.Primes)
    (c : J → HT I) (α : L → TimeGroup K → ℝ)
variable {Λ : Type} [Ring Λ] {X : DC Λ}

/-- Additive span criterion: the vectors on which all equations hold. -/
def listeners (t : Tune I J L B) (ρ : B →+* DC.End X) : AddSubgroup X where
  carrier := {x | ∀ P Q, Identity l q c α P Q → (ρ (P t)).f x = (ρ (Q t)).f x}
  zero_mem' _ _ _ := by rw [map_zero, map_zero]
  add_mem' h k P Q e := by rw [map_add, map_add, h P Q e, k P Q e]
  neg_mem' h P Q e := by rw [map_neg, map_neg, h P Q e]

def here (n : ℕ) (i : C n) : Aqp C →+* ℝ where
  toFun a := a.1 n i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {l q c α}

lemma hear {t : Tune I J L B} {ρ : B →+* DC.End X}
    (idx : ∀ n, C n → I n)
    (wt : J → L → Aqp C)
    (samples : ∀ᶠ n in uf.f, ∀ i, ∃ z,
      Chimes l (q n (idx n i)) (fun j => reps (c j) n (idx n i)) z ∧
      ∀ j k, (wt j k).1 n i = cuffed (reps (c j) n (idx n i)) (α k) (z j))
    (σ : Aqp C →+ X)
    (sound : ∀ a b : Aqp C, (∀ᶠ n in uf.f, ∀ i, a.1 n i = b.1 n i) → σ a = σ b)
    (cash : ∀ a x, (ρ (t.cash a)).f (σ x) = σ (plug idx a * x))
    (key : ∀ j k x, (ρ (t.key j k)).f (σ x) = σ (wt j k * x))
    (x : Aqp C) : σ x ∈ listeners l q c α t ρ := by
  let u : Tune I J L (Aqp C) := ⟨plug idx, wt⟩
  have rel : Related (Bridge.sonar ρ σ) u t := ⟨cash,key⟩
  intro P Q e
  rw [e.left _ rel x, e.right _ rel x]
  apply sound
  filter_upwards [samples, e.holds] with n s h
  intro i
  obtain ⟨z,hz,w⟩ := s i
  have r : Related (Bridge.graph (here n i)) u (model c α n (idx n i) z) :=
    ⟨fun _ => rfl,w⟩
  exact congrArg (· * x.1 n i)
    (Eq.trans (e.left _ r) ((h _ _ hz).trans (e.right _ r).symm))

end Kin.Tune
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
