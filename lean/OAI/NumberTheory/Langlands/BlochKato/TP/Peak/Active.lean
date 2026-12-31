module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import OAI.NumberTheory.Langlands.Tensor.Price

/-!
# Scalar price activation

Left and right operator multiplications do not increase scalar prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor

/-- Some collection of rational algebras. -/
structure Club where
  ok (A : Type) [Ring A] [Algebra ℚ A] : Prop

/-- Taking a tensor power by a multiplicative multilinear map into
an allowed algebra. -/
structure Amplifier (D : Club) (A : Type) [Ring A] [Algebra ℚ A] (ι : Type) where
  dst : Type
  [ring : Ring dst]
  [alg : Algebra ℚ dst]
  ok : D.ok dst
  run : MultilinearMap ℚ (fun _ : ι => A) dst
  one : run (fun _ => 1) = 1
  mul (u v : ι → A) : run (fun i => u i * v i) = run u * run v

attribute [instance] Amplifier.ring Amplifier.alg

/-- The collection affords amplification into itself. -/
def Club.Stable (D : Club) : Prop :=
  ∀ ⦃A : Type⦄ [Ring A] [Algebra ℚ A], D.ok A →
    ∀ (ι : Type) [Finite ι], Nonempty (Amplifier D A ι)

variable {X I U V A ι : Type}

abbrev slot (x y : X) (F : Format X I) : Format X (I × U × V) :=
  F.prod ((Format.single x).prod (.single y))

def Plays [Ring A] [Algebra ℚ A] [Fintype U] [Fintype V]
    (b : U → A) (a : V → A) (r : I × U × V → ℚ) (f : I → A) : Prop :=
  ∀ i, f i = ∑ u, ∑ v, r (i,u,v) • (b u * a v)

/-- Scalar prices support operator activations from y to x. -/
def Activates (D : Club) (p : Price X ℚ) (x y : X) : Prop :=
  ∀ ⦃A : Type⦄ [Ring A] [Algebra ℚ A], D.ok A →
    ∀ ⦃I U V : Type⦄ [Finite I] [Fintype U] [Fintype V]
      (F : Format X I) (b : U → A) (a : V → A) ⦃r : I × U × V → ℚ⦄ ⦃f : I → ℚ⦄,
      Plays b a r (fun i => f i • 1) →
      p.eval F f ≤ p.eval (slot x y F) r

variable {D : Club} [Ring A] [Algebra ℚ A]

theorem Amplifier.scalar [Fintype ι] (amp : Amplifier D A ι) (f : ι → ℚ) :
    amp.run (fun i => f i • 1) = (∏ i, f i) • 1 := by
  rw [amp.run.map_smul_univ, amp.one]

namespace Plays

variable [Fintype U] [Fintype V] {b : U → A} {a : V → A} {r : I × U × V → ℚ} {f : I → A}

theorem mul_scalar (h : Plays b a r f) {J : Type} (g : J → I) (q : J → ℚ) :
    Plays b a (fun z => q z.1 * r (g z.1,z.2)) (fun j => q j • f (g j)) := by
  intro j
  simp only [h _, Finset.smul_sum, mul_smul]

theorem mask (h : Plays b a r f) (P : I → Prop) [DecidablePred P] :
    Plays b a (fun z => if P z.1 then r z else 0) (fun i => if P i then f i else 0) := by
  intro i
  by_cases hi : P i <;> simp [hi, h i]

theorem amp [Fintype ι] [DecidableEq ι] (h : Plays b a r f) (d : Amplifier D A ι) :
    Plays (I := ι → I) (fun u : ι → U => d.run (b ∘ u)) (fun v : ι → V => d.run (a ∘ v))
      (fun z => ∏ j, r (z.1 j,z.2.1 j,z.2.2 j)) (fun i : ι → I => d.run (f ∘ i)) := by
  intro i
  simp only [Function.comp_def, h _, d.run.map_sum, d.run.map_smul_univ, d.mul]

theorem amp_rat [Fintype ι] [DecidableEq ι] {q : I → ℚ}
    (h : Plays b a r (fun i => q i • 1)) (d : Amplifier D A ι) :
    Plays (I := ι → I) (fun u : ι → U => d.run (b ∘ u)) (fun v : ι → V => d.run (a ∘ v))
      (fun z => ∏ j, r (z.1 j,z.2.1 j,z.2.2 j)) (fun i : ι → I => (∏ j, q (i j)) • 1) := by
  simpa only [Function.comp_def, d.scalar] using h.amp d

end Plays

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
