module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Scalar

/-!
# Thermal theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open H2 P2 P2.Gauss

variable {d : Type}

/-- Data for a single thermal inequality.
The spectator tuples are numbered by `Fin m`.
Endpoint matrices: `W` and the differences `D_i`, all integral.
One distinguished pencil `t`, also integral.
`s_i = D_i + t_i W`.
For the ordinary rational test with `s` and `t` given,
we can scale `s`, `t` separately to achieve this form,
with `W` some nonzero multiple of the target coefficient matrix. -/
structure Experiment (d : Type) where
  a : ℕ
  b : ℕ
  m : ℕ
  F : Gauss.Format (Gauss.Point d) (Fin m)
  D : Fin m → Matrix (Fin b) (Fin a) ℤ
  W : Matrix (Fin b) (Fin a) ℤ
  t : Fin m → ℤ

namespace Experiment

variable (E : Experiment d)

def s (x : Fin E.m × Fin E.a × Fin E.b) : ℤ :=
  E.D x.1 x.2.2 x.2.1 + E.t x.1 * E.W x.2.2 x.2.1

def price (p : SVal d) : ℝ := p E.F (fun i => ↑(E.t i))

def budget (p : SVal d) : ℝ :=
  p (E.F.prod (ends (Fin E.a) (Fin E.b))) (fun x => ↑(E.s x))

/-- RHS of the MS window bound, multiplicative units. -/
def rate (p : SVal d) (w M : ℝ) :=
  (E.budget p ^ w⁻¹ + E.m * (Real.exp (-M) * E.b)^w⁻¹)^w / E.price p + Real.exp (-M) * E.b

/-- The endpoints of an indicator window are normalized at 0 and
1; count displacement above `k`, divided by `1-k`. -/
def law (k r : ℝ) : Law where
  a := E.a
  b := E.b
  m := E.m
  M := E.D
  W := E.W
  k := k
  c := r * (1-k)

end Experiment

def divisionLaw (n : ℕ) : Law where
  a := 1
  b := 1
  m := 1
  M _ := Matrix.of (fun _ _ => ↑n)
  W := Matrix.of (fun _ _ => 1)
  k := 0
  c := 0

open scoped Classical in
def tagWidth (p : SVal d) (T : Finset (Gauss.Point d)) :=
  Real.log (p (Gauss.Format.pi (fun x : T => (x : Gauss.Point d)))
    (fun a : T → Bool => if ∃ i, a = fun _ => i then 1 else 0)) / Real.log 2

def Heats (p : SVal d) (l : Set Law) : Prop :=
  ∀ T : Finset (Gauss.Point d), 0 ∈ T → e ∈ T → 1 ≤ tagWidth p T ∧
    ∀ E : Experiment d, E.s ≠ 0 → E.t ≠ 0 → E.F.On T →
      ∀ M ≥ (1:ℝ), E.law (1-M⁻¹) (E.rate p (tagWidth p T) M) ∈ l

/-- A theory sufficient for Gaussianization of
the generic indicator category. -/
structure Warm (l : Set Law) : Prop where
  division (n : ℕ) : 0 < n → divisionLaw n ∈ l
  choice (d : Type) [Fintype d] [Nonempty d] :
    ∃ p : SVal d, Geometric p ∧ Geometric (reversed p) ∧ Heats p l

theorem Warm.mono {l l' : Set Law} (h : Warm l) (s : l ⊆ l') : Warm l' where
  division n hn := s (h.division n hn)
  choice d _ _ := by
    obtain ⟨p,f,g,t⟩ := h.choice d
    exact ⟨p,f,g,fun T h0 h1 =>
      ⟨(t T h0 h1).1, fun E hs ht hf M hm => s ((t T h0 h1).2 E hs ht hf M hm)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
