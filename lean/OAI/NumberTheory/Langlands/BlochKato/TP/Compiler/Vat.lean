module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Reactor

/-!
# Marker actors as compiler input

One copy. Here we regard the system as having all markers even at a
finite stage: set extra marker variables to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

open MPoly Binomial MvPolynomial

abbrev Label := ℝ × (ℕ → ℝ)

def rawCost (f : Film) : Label := (h f, width f)
def cost (f : Film) : Label := (rate f, width f)

variable {ι R : Type} [CommRing R] {N : ℕ}

/-- Marker envelope. -/
def env (read : ι → Axis ℕ) : Label →ₗ[ℝ] Box ι where
  toFun b := envelope read b.1 b.2
  map_add' b c := by
    funext i
    simp only [envelope, Pi.add_apply]
    cases read i <;> ext <;> simp
  map_smul' a b := by
    funext i
    simp only [envelope, Pi.smul_apply]
    cases read i <;> ext <;> simp

lemma envelope_mono {μ : Type} {h h' : ℝ} {w w' : μ → ℝ}
    (read : ι → Axis μ) (hh : h ≤ h') (hw : w ≤ w') :
    envelope read h w ≤ envelope read h' w' := by
  intro i
  simp only [envelope]
  cases read i with
  | main => exact ⟨hh,le_rfl⟩
  | marker j => exact ⟨hw j,le_rfl⟩
  | silent => exact le_rfl

lemma env_mono (read : ι → Axis ℕ) : Monotone (env read) :=
  fun _ _ h => envelope_mono read h.1 h.2

structure Vat (r : Reactor ι R N) (D : ℝ) (read : ι → Axis ℕ) where
  write : Film → ℚ → R
  at_zero : ∀ f, Integral f → write f 0 = 1
  zero : ∀ a, 0 < a → write 0 a = 0
  one : ∀ a, 0 ≤ a → r.Twin (write 1 a) 1
  product : ∀ f g, Integral f → Integral g → ∀ a, 0 ≤ a →
    r.Twin (write (f*g) a) (write f a * write g a)
  both : ∀ f, Integral f → ∀ a b, 0 ≤ a → 0 ≤ b →
    r.Twin (write f (a+b)) (write f a * write f b)
  shifts : ∀ f, Integral f → ∀ a : ℚ, 0 ≤ a →
    r.shift (write f a) (env read ((a:ℝ) • rawCost f))
  scalar : ∀ c : K, IsIntegral ℤ c → ∀ a : ℚ, 0 < a →
    r.Particle D (write (C c) a) (env read ((a:ℝ) • rawCost (C c)))
  marker : ∀ j, ∀ a : ℚ, 0 < a →
    r.Particle D (write (X j) a) (env read ((a:ℝ) • rawCost (X j)))
  split : ∀ f g, Integral f → Integral g → ∀ a : ℚ, 0 < a →
    ∀ d : ℕ, 1 ≤ d →
    ∃ t : Fin (d+1) → R,
      (∀ i, r.shift (t i) (env read (tailFee f g a d, tailWidth f g a d))) ∧
      write (f+g) a =
        ∑ i, write f (a * front i) * write g (a * back i) * t i

namespace Layout

variable {n : ℕ}

def wide (read : ι → Axis (Fin n)) (i : ι) : Axis ℕ :=
  match read i with
  | .main => .main
  | .marker j => .marker j
  | .silent => .silent

lemma env_wide (read : ι → Axis (Fin n)) (b : Label) :
    env (wide read) b = envelope read b.1 (fun j => b.2 j) := by
  funext i
  change envelope _ _ _ _ = _
  simp only [envelope, wide]
  cases read i <;> rfl

end Layout
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
