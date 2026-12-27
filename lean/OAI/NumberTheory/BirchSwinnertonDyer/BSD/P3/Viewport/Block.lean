module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite

namespace BSD.P3.Viewport

open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}

open scoped ERankMetric ENNReal

/-- A tower together with operations for cutting subobjects into blocks.
Typical case: reductions modulo prime powers with short exact sequences
$X_i \to X_{i+j} \to X_j$. No coherence or exactness hypotheses here. -/
structure Screen (V : ℕ → C) where
  stitch (i j : ℕ) : V i ⟶ V (i+j)
  trim (i j : ℕ) : V (i+j) ⟶ V j
  vanish (i j : ℕ) : stitch i j ≫ trim i j = 0

variable {V : ℕ → C} (s : Screen V)

structure Stable (S : (n : ℕ) → Set (Subobject (V n))) : Prop where
  pull (i j) {a} : a ∈ S (i+j) → a.pull (s.stitch i j) ∈ S i
  push (i j) {a} : a ∈ S (i+j) → a.push (s.trim i j) ∈ S j

/-- Stable singletons, written directly as a family of subobjects. -/
abbrev PureBlocks (a : (n : ℕ) → Subobject (V n)) : Prop :=
  Stable s (fun n => {a n})

variable [LengthInf C]

lemma edist_blocks (a b : Subobject Y) (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    edist (a.push g) (b.push g) + edist (a.pull f) (b.pull f) ≤ edist a b := by
  simp only [edist_eq_edefect_add]
  rw [add_add_add_comm]
  suffices ∀ x y : Subobject Y, edefect (x.push g) (y.push g) +
    edefect (x.pull f) (y.pull f) ≤ edefect x y from add_le_add (this a b) (this b a)
  intro x y
  let c := (y.push g).pull g
  have hcy : c ⊓ y = y := inf_eq_right.mpr (Subobject.push_le_iff_le_pull.mp le_rfl)
  rw [← show edefect x (c ⊓ y) = _ from congrArg (edefect x) hcy,
    edefect_inf, edefect_push, ← edefect_push f]
  refine add_le_add le_rfl (edefect_mono_left (le_inf ?_ ?_) y)
  · exact Subobject.push_le_iff_le_pull.mpr le_rfl
  · apply Subobject.push_le_iff_le_pull.mpr
    simp [c, ← Subobject.pull_comp, h]

variable {s}
variable {a : (n : ℕ) → Subobject (V n)} {S : (n : ℕ) → Set (Subobject (V n))}

lemma stack_blocks (ha : PureBlocks s a) (hS : Stable s S)
    (k : ℕ) (ε : ℝ≥0∞) (h : ∀ b ∈ S k, ε ≤ edist (a k) b)
    (m : ℕ) {n : ℕ} (hk : m * k ≤ n) :
    ∀ b ∈ S n, m * ε ≤ edist (a n) b := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : k ≤ n)
    intro b hb
    have ht : (a (i+k)).push (s.trim i k) = _ := ha.push i k rfl
    have hf : (a (i+k)).pull (s.stitch i k) = _ := ha.pull i k rfl
    refine le_trans ?_ (edist_blocks _ _ _ _ (s.vanish i k))
    rw [ht, hf, Nat.cast_succ, add_comm (_ : ℝ≥0∞) 1, add_mul, one_mul]
    exact add_le_add (h _ (hS.push i k hb)) (ih (by omega) _ (hS.pull i k hb))

theorem closure_blocks (ha : PureBlocks s a) (hS : Stable s S)
    (h : ∀ (δ : ℝ≥0∞), 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ b ∈ S n, edist (a n) b < δ * n)
    (k : ℕ) :
    a k ∈ closure (S k) := by
  rw [EMetric.mem_closure_iff]
  intro ε hε
  by_contra! hbad

  let K := (k+1)*2
  have hK : (K : ℝ≥0∞) ≠ 0 := by unfold K; positivity
  have hK' : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  obtain ⟨n, hn, b, hb, herr⟩ := h (ε/K) (ENNReal.div_pos hε.ne' hK') (k+1)
  let m := n / (k+1)
  have hm : 1 ≤ m := Nat.div_pos hn (by omega)
  have hk : m * k ≤ n :=
    le_trans (Nat.mul_le_mul_left m k.le_succ) (Nat.div_mul_le_self _ _)
  have hh : n ≤ K * m := calc
    _ ≤ (m + 1) * (k+1) := ((Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)).le
    _ ≤ (m + m) * (k+1) := by gcongr
    _ = _ := by unfold K; ring
  refine herr.not_ge ?_
  calc
    _ ≤ ε / K * ((K : ℝ≥0∞)*m) := by gcongr; exact_mod_cast hh
    _ = m * ε := by rw [← mul_assoc, ENNReal.div_mul_cancel hK hK', mul_comm]
    _ ≤ _ := stack_blocks ha hS k ε hbad m hk b hb

end BSD.P3.Viewport

end OAI.NumberTheory.BirchSwinnertonDyer
