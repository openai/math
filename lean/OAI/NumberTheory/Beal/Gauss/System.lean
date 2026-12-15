module

public import OAI.NumberTheory.Beal.Gauss.PriceAt
public import OAI.NumberTheory.Beal.Mean.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

/-- Ambient field with many generic variables indexed by value and label. -/
structure Arena (A B : Type) [Field A] [Field B] where
  emb : A →+* B
  var : ℝ → ℕ → B

namespace Arena
variable (a : Arena A B)

def scale (g : ℝ) : Arena A B := ⟨a.emb, fun r => a.var (g*r)⟩

@[simp] theorem scale_emb (g : ℝ) : (a.scale g).emb = a.emb := rfl
theorem scale_var (g r : ℝ) (n : ℕ) : (a.scale g).var r n = a.var (g*r) n := rfl

/-- Choose distinct labels for a variable type. -/
def num (ν : Type) [Finite ν] : ν ↪ ℕ := ⟨_, (Countable.exists_injective_nat ν).choose_spec⟩

variable {ν : Type} [Finite ν]

def x (w : ν → ℝ) (j : ν) := a.var (w j) (num ν j)

def eval (w : ν → ℝ) : MvPolynomial ν A →+* B := MvPolynomial.eval₂Hom a.emb (a.x w)

theorem scale_x (g : ℝ) (w : ν → ℝ) : (a.scale g).x w = a.x (g • w) := rfl
theorem scale_eval (g : ℝ) (w : ν → ℝ) : (a.scale g).eval w = a.eval (g • w) := rfl

@[simp] theorem eval_C (w : ν → ℝ) (c : A) : a.eval w (MvPolynomial.C c) = a.emb c := by
  simp [eval]
@[simp] theorem eval_X (w : ν → ℝ) (j : ν) : a.eval w (MvPolynomial.X j) = a.x w j := by
  simp [eval]

def Generic (p : PriceAt B) := ∀ r n, p.av (a.var r n) = Real.exp (-r)

theorem Generic.av_x {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    (w : ν → ℝ) (j : ν) : p.av (a.x w j) = Real.exp (-w j) := h _ _

theorem Generic.scale {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    {g : ℝ} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  congr 1
  field_simp

end Arena

/-- A common Gauss arena, one cold price, and a thermal law over every finite place
and temperature. Only positive temperatures are used. -/
structure System (i : K →+* A) where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  arena : Arena A B
  cold : PriceAt B
  Ω : FinPlace K → ℝ → Type
  lab : ∀ {v t}, Ω v t → PriceAt B
  mean : ∀ v t, Mean (Ω v t)
  cold_emb (x : A) : cold.av (arena.emb x) = OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV A x
  av_base {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : Ω v t) (x : K) :
    (lab s).av (arena.emb (i x)) = v.abv x ^ t
  generic_cold : arena.Generic cold
  generic_lab {v t} (s : Ω v t) : arena.Generic (lab s)

attribute [instance] System.field System.charZero

variable {i : K →+* A}

/-- A simultaneous zoom: outer ultrafilter, chosen vanishing-temperature samples,
and mean spaces of thermal sample sequences. -/
structure Zoom (S : System i) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos (j) : 0 < b j
  tendsto_b : Tendsto b U atTop
  /-- Simulating cold by vanishing temperatures. -/
  t : I → ℝ
  t_pos (j) : 0 < t j
  tendsto_t : Tendsto (fun j => b j * t j) U (𝓝 0)
  cold : ∀ v j, S.Ω v (t j)
  calm_cold {v : FinPlace K} (f : ℕ → ∀ r, S.Ω v r → ℝ)
      (hb : ∀ n, 0 < n → ∀ r, 0 < r → Mean.Bdd (f n r))
      (h0 : ∀ n, 0 < n → ∀ r, 0 < r → ∀ s, 0 ≤ f n r s)
      (h : ∀ n, 0 < n → Tendsto (fun r => S.mean v r (f n r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun j => f (b j) (t j) (cold v j)) U (𝓝 0)
  /-- Thermal zoom at parameter κ. -/
  Z : FinPlace K → ℝ → Type
  pr : ∀ {v κ}, Z v κ → ∀ j, S.Ω v (κ / b j)
  mean : ∀ v κ, Mean (Z v κ)
  calm {v κ} (z : Z v κ) (f : ∀ n : ℕ, S.Ω v (κ / n) → ℝ)
      (hb : ∀ n, 0 < n → Mean.Bdd (f n))
      (h0 : ∀ n, 0 < n → ∀ s, 0 ≤ f n s)
      (h : Tendsto (fun n => S.mean v _ (f n)) atTop (𝓝 0)) :
    Tendsto (fun j => f (b j) (pr z j)) U (𝓝 0)
  fatou {v κ} (f : ∀ j, S.Ω v (κ / b j) → ℝ)
      (hb : ∀ j, Mean.Bdd (f j)) (h0 : ∀ j s, 0 ≤ f j s)
      {g : Z v κ → ℝ} (hg : Mean.Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, g z ≤ f j (pr z j) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, mean v κ g ≤ S.mean v _ (f j) + ε

end OAI.NumberTheory.Beal.Gauss
