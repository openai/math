module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer

/-!
# Rowwise predicates on transferred batches
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

variable {E : Point} {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => E) κ)
variable {I X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]

/-- All rows satisfy A, jointly. -/
def Rows (A : ∀ n, Set (X n)) (x : T.Obj (fun n => I n → X n)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, T.rep x ω i ∈ A (T.idx ω)

/-- Active rows only. -/
def On (s : ∀ n, Finset (I n)) (A : ∀ n, Set (X n))
    (x : T.Obj (fun n => I n → X n)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i ∈ s (T.idx ω), T.rep x ω i ∈ A (T.idx ω)

/-- Zero off support. -/
def Silent [∀ n, Zero (X n)] (s : ∀ n, Finset (I n))
    (x : T.Obj (fun n => I n → X n)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i ∉ s (T.idx ω), T.rep x ω i = 0

variable {T} {x : T.Obj (fun n => I n → X n)} {A B : ∀ n, Set (X n)}
  {s : ∀ n, Finset (I n)}

lemma Rows.mono (a : Rows T A x) (h : ∀ᶠ n in uf.f, A n ⊆ B n) : Rows T B x := by
  filter_upwards [a, T.eventually h] with ω ha hb
  exact fun i => hb (ha i)

lemma Rows.inter (a : Rows T A x) (b : Rows T B x) : Rows T (fun n => A n ∩ B n) x := by
  filter_upwards [a, b] with ω ha hb i
  exact ⟨ha i, hb i⟩

lemma Rows.active (a : Rows T A x) : On T s A x := by
  filter_upwards [a] with ω ha i hi
  exact ha i

lemma active_univ [∀ n, Fintype (I n)] :
    On T (fun _ => Finset.univ) A x ↔ Rows T A x := by
  simp [On, Rows]

lemma On.mono (a : On T s A x) (h : ∀ᶠ n in uf.f, A n ⊆ B n) : On T s B x := by
  filter_upwards [a, T.eventually h] with ω ha hb
  exact fun i hi => hb (ha i hi)

lemma On.inter (a : On T s A x) (b : On T s B x) : On T s (fun n => A n ∩ B n) x := by
  filter_upwards [a, b] with ω ha hb i hi
  exact ⟨ha i hi, hb i hi⟩

lemma On.rows [∀ n, Zero (X n)]
    (a : On T s A x) (h : Silent T s x) (hz : ∀ᶠ n in uf.f, 0 ∈ A n) :
    Rows T A x := by
  filter_upwards [a, h, T.eventually hz] with ω ha hs hz i
  by_cases hi : i ∈ s (T.idx ω)
  · exact ha i hi
  · rw [hs i hi]
    exact hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
