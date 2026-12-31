module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Gap

/-!
# The finite trial

Intermediate goal in the construction of spectral tests. All vanishing and confinement
requirements here are quantitative. This allows all geometry after passage to a quotient
to be formal, without any additional cost calculations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι T σ : Type}

/-- Shifted faces of a positive rectangle, for a numerator of weight n. -/
def shifted (K : ℝ) (q : Rect ι) (n : ℕ) : Face ι → ℝ :=
  edges q.lo q.hi (q.box + n • offset K)

/-- Box screen, padded by a common amount. -/
abbrev Sky.project [Fintype ι] (X : Sky ι) (e : Aspect) (b : Face ι → ℝ) (pad : ℝ) :=
  X.select home (normal e) (fun j => b j + pad)

def Sky.numer (X : Sky ι) (d : X.R) (letter : T → X.R) (input : σ → X.R) :
    Term T σ → X.R :=
  Term.numer d (fun b => X.slice home radial b) letter input

structure Trial (ι T σ : Type) where
  X : Sky ι
  e : Aspect
  c : ℝ≥0
  η : ℝ
  M : ℝ
  β : ℝ
  d : X.R
  letter : T → X.R
  input : σ → X.R

namespace Trial

variable (s : Trial ι T σ)

def numer : Term T σ → s.X.R := s.X.numer s.d s.letter s.input

/-- Trial requirements. -/
structure Fits (K : ℝ) (B : T → Band ι) (E : Set (Word T))
    (P : σ → Rect ι) : Prop where
  η_pos : 0 < s.η
  tight : s.M * s.η ≤ 1
  β_pos : 0 < s.β
  d_tick : s.X.Tick s.c 0 s.d
  letter_tick (t) : s.X.Tick s.c s.β (s.letter t)
  input_tick (i) : s.X.Tick s.c 0 (s.input i)
  d_box (j) : s.X.Bound home (normal s.e j) (edges 0 0 (offset K) j + s.η) s.d
  letter_box (t j) :
    s.X.Bound home (normal s.e j) (edges 0 0 (B t + offset K) j + s.η) (s.letter t)
  input_box (i j) :
    s.X.Bound home (normal s.e j) (shifted K (P i) 1 j + s.η) (s.input i)
  equation : ∀ q ∈ E,
    s.X.Tick s.c ((q.weight - s.M) * s.β) (Word.numer s.d s.letter q)
  survives : ∃ i, ¬s.X.better s.c 0 (s.d * s.input i)

/-- Additional requirement: projected output negligible. -/
def Hits [Fintype ι] (K : ℝ) (q : Rect ι) (p : Term T σ) : Prop :=
  s.X.Tick s.c ((-s.M) * s.β)
    (s.X.project s.e (shifted K q p.weight) (s.M*s.η) (s.numer p))

end Trial

def HasTrials [Fintype ι] (K : ℝ) (B : T → Band ι) (E : Set (Word T)) : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (P : σ → Rect ι)
    (Q : τ → Rect ι) (terms : τ → Term T σ),
    (∑ j, (Q j).mass) < ∑ i, (P i).mass →
    ∀ M > 0, ∃ s : Trial ι T σ, s.M = M ∧ s.Fits K B E P ∧
      ∀ j, s.Hits K (Q j) (terms j)

section Naturality

variable {R S : Type*} [Ring R] [Ring S]
    {d : R} {l : T → R} {e : S} {m : T → S}
    (f : R →+* S)

theorem map_word (hd : f d = e) (hl : ∀ t, f (l t) = m t) (q : Word T) :
    f (Word.numer d l q) = Word.numer e m q := by
  induction q with
  | atom t => exact hl t
  | int n => simp only [Word.numer, map_mul, hd, map_intCast]
  | add _ _ ih₁ ih₂ =>
    simp only [Word.numer, map_add, map_mul, map_pow, hd, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [Word.numer, map_mul, ih₁, ih₂]

theorem map_term {u : σ → R} {v : σ → S}
    {c : ℝ → R → R} {c' : ℝ → S → S}
    (hc : ∀ b x, f (c b x) = c' b (f x))
    (hd : f d = e) (hl : ∀ t, f (l t) = m t)
    (hu : ∀ i, f (u i) = v i) (p : Term T σ) :
    f (Term.numer d c l u p) = Term.numer e c' m v p := by
  induction p with
  | atom t => exact hl t
  | var i => exact hu i
  | int n => simp only [Term.numer, map_mul, hd, map_intCast]
  | add _ _ ih₁ ih₂ =>
    simp only [Term.numer, map_add, map_mul, map_pow, hd, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [Term.numer, map_mul, ih₁, ih₂]
  | cut _ _ ih => simp only [Term.numer, hc, ih]

end Naturality

section Cost

variable {R : Type*} [Ring R] (g : Gauge R ℝ)
    {d : R} {l : T → R} {a : ℝ}

theorem Gauge.word (hd : g.Cap a d) (q : Word T)
    (hl : ∀ t ∈ q.vars, g.Cap a (l t)) :
    g.Cap (q.weight * a) (Word.numer d l q) := by
  induction q with
  | atom t => simpa using hl t (by simp)
  | int n => simpa using hd.mul (.int n)
  | add p q ih₁ ih₂ =>
    rw [Word.weight, Nat.cast_add, add_mul, Word.numer]
    apply Gauge.Cap.add
    · rw [add_comm]
      exact (hd.pow' _).mul (ih₁ fun t ht => hl t (by simp [ht]))
    · exact (hd.pow' _).mul (ih₂ fun t ht => hl t (by simp [ht]))
  | mul p q ih₁ ih₂ =>
    rw [Word.weight, Nat.cast_add, add_mul, Word.numer]
    exact (ih₁ fun t ht => hl t (by simp [ht])).mul
      (ih₂ fun t ht => hl t (by simp [ht]))

theorem Gauge.term {c : ℝ → R → R} {u : σ → R}
    (hc : ∀ b {x h}, g.Cap h x → g.Cap h (c b x))
    (hd : g.Cap a d) (hl : ∀ t, g.Cap a (l t))
    (hu : ∀ i, g.Cap a (u i)) (p : Term T σ) :
    g.Cap (p.weight * a) (Term.numer d c l u p) := by
  induction p with
  | atom t => simpa using hl t
  | var i => simpa using hu i
  | int n => simpa using hd.mul (.int n)
  | add _ _ ih₁ ih₂ =>
    rw [Term.weight, Nat.cast_add, add_mul, Term.numer]
    apply Gauge.Cap.add
    · rw [add_comm]
      exact (hd.pow' _).mul ih₁
    · exact (hd.pow' _).mul ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [Term.weight, Nat.cast_add, add_mul, Term.numer]
    exact ih₁.mul ih₂
  | cut _ _ ih => exact hc _ ih

end Cost

theorem shifted_add_left (K : ℝ) (q : Rect ι) (k n : ℕ) (j : Face ι) :
    shifted K q (k+n) j = shifted K q n j + k * edges 0 0 (offset K) j := by
  simp only [shifted]
  rw [add_comm k, add_smul, ← add_assoc, edges_shift]
  have h := edges_scale (ι := ι) k 0 0 (offset K)
  rw [mul_zero] at h
  rw [h, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]

namespace Trial

/-- A paid projection still vanishes (with smaller padding) after further clearing. -/
theorem clears {K : ℝ} {B : T → Band ι} {E : Set (Word T)} {P : σ → Rect ι}
    {s : Trial ι T σ} [Fintype ι] (h : s.Fits K B E P)
    {q : Rect ι} {p : Term T σ} (hit : s.Hits K q p)
    (k : ℕ) (hk : 2*(k:ℝ) < s.M) :
    s.X.Tick s.c ((-s.M)*s.β)
      (s.X.project s.e (shifted K q (k+p.weight)) (s.M/2*s.η) (s.d^k * s.numer p)) := by
  let b := fun j => shifted K q p.weight j + s.M*s.η
  let b' := fun j => shifted K q (k+p.weight) j + s.M/2*s.η
  have he : ∀ j, s.X.Edge home (-(normal s.e j)) (b j - b' j) (s.d^k) := by
    intro j
    rw [← normal_flip]
    refine ((h.d_box _).pow' k).edge ?_
    simp only [b, b', shifted_add_left, edges_offset_flip]
    linarith only [mul_lt_mul_of_pos_right hk h.η_pos]
  change s.X.Tick s.c _ (s.X.select home _ b' _)
  rw [Sky.select_mul he]
  apply Gauge.Cap.screen
  exact ((h.d_tick.pow' k).mul hit).mono (by simp)

end Trial
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
