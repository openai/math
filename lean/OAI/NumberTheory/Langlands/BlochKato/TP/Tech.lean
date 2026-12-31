module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Steep
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Matrix

/-!
# The local pull relation

Matrix algebra used to define the local decoder and the pull to larger fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local BKF DC

/-- Test a matrix congruence by a possibly noncommutative target. -/
theorem BKF.CongMat.realize {A B : Type*} [CommRing A] [Ring B] {d : A} {I J : Type*}
    {M N : Matrix I J A} (h : CongMat d M N) (f : A →+* B) (k : f d = 0) :
    M.map f = N.map f := by
  apply Matrix.ext
  intro i j
  obtain ⟨c,hc⟩ := h.entry i j
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, hc, map_mul, k, zero_mul]

variable {R : Type} [Ring R] {X Y : DC R} {I J K : Type}

namespace ENV

/-! ### Matrix and scalar action on columns -/

section
variable {A : Type*} [CommRing A] (φ : A →+* End X) (ψ : A →+* End Y)

/-- Apply a DC map to a column. -/
def across (f : X ⟶d Y) (x : I → X) : I → Y := fun i => f.f (x i)

theorem across_apply (f : X ⟶d Y) (x : I → X) (i) :
    across f x i = f.f (x i) := rfl

theorem across_inj (f : X ⟶d Y) (h : Function.Injective f.f) :
    Function.Injective (across f (I := I)) :=
  fun _ _ e => funext fun i => h (congrFun e i)

theorem across_add (f : X ⟶d Y) (x y : I → X) :
    across f (x + y) = across f x + across f y := funext fun _ => map_add f.f _ _

theorem across_sub (f : X ⟶d Y) (x y : I → X) :
    across f (x - y) = across f x - across f y := funext fun _ => map_sub f.f _ _

theorem across_zero (f : X ⟶d Y) : across f (0 : I → X) = 0 := funext fun _ => map_zero _

theorem across_comp {Z : DC R} (g : Y ⟶d Z) (f : X ⟶d Y) (x : I → X) :
    across (g.comp f) x = across g (across f x) := rfl

theorem across_comm (a b : A) (x : I → X) :
    across (φ a) (across (φ b) x) = across (φ b) (across (φ a) x) := by
  change across (φ a * φ b) x = across (φ b * φ a) x
  rw [← map_mul, ← map_mul, mul_comm]

variable [Fintype I]

/-- Apply a scalar-ring matrix to a column. -/
def glide (M : Matrix J I A) (x : I → X) := matVec (M.map φ) x

theorem glide_one [DecidableEq I] (x : I → X) : glide φ 1 x = x := by
  unfold glide
  rw [Matrix.map_one, one_matVec] <;> simp

theorem glide_mul [Fintype J] (M : Matrix K J A) (N : Matrix J I A) (x : I → X) :
    glide φ (M * N) x = glide φ M (glide φ N x) :=
  action_mul_matVec ..

theorem glide_smul (a : A) (M : Matrix J I A) (x : I → X) :
    glide φ (a • M) x = across (φ a) (glide φ M x) :=
  funext fun _ => (action_matVec ..).symm

theorem glide_comm (M : Matrix J I A) (a : A) (x : I → X) :
    glide φ M (across (φ a) x) = across (φ a) (glide φ M x) := by
  rw [← glide_smul]
  exact matVec_action _ _ _ (fun _ _ => Commute.all ..) x

theorem glide_across (f : X ⟶d Y) (h : ∀ a, (ψ a).comp f = f.comp (φ a))
    (M : Matrix J I A) (x : I → X) :
    glide ψ M (across f x) = across f (glide φ M x) :=
  funext fun j => matVec_congr f f (fun _ _ => h _) (fun _ => rfl) j

theorem glide_add (M : Matrix J I A) (x y : I → X) :
    glide φ M (x + y) = glide φ M x + glide φ M y := matVec_add ..

theorem glide_sub (M : Matrix J I A) (x y : I → X) :
    glide φ M (x - y) = glide φ M x - glide φ M y := by
  rw [eq_sub_iff_add_eq, ← glide_add, sub_add_cancel]

theorem glide_zero (M : Matrix J I A) : glide φ M 0 = 0 := matVec_zero _

theorem glide_congr {M N : Matrix J I A} {d} (h : CongMat d M N) (k : φ d = 0)
    (x : I → X) : glide φ M x = glide φ N x := by rw [glide, glide, h.realize φ k]

end

namespace Shader

variable {p : ℕ} [Fact p.Prime] [Fintype I] [DecidableEq I]
  (S : Shader p I) (ρ : AbsGal ℚ → Matrix I I ℤ_[p])
  (a c : ℝ) (m : ℕ)
  (φ : Light p →+* End X) (ψ : Light p →+* End Y)

/-- Pull relation at a common length: `t` is a meromorphic reading of `u`. -/
def Tech (u t : I → X) : Prop :=
  glide φ (S.steep ρ a m) t = across (φ (S.Q c)) u

variable {S ρ a c m φ}

namespace Tech

variable {u v t y : I → X}

theorem zero : S.Tech ρ a c m φ 0 0 := by rw [Tech, glide_zero, across_zero]

theorem add (h : S.Tech ρ a c m φ u t) (k : S.Tech ρ a c m φ v y) :
    S.Tech ρ a c m φ (u + v) (t + y) := by
  rw [Tech, across_add, glide_add, h, k]

theorem sub (h : S.Tech ρ a c m φ u t) (k : S.Tech ρ a c m φ v y) :
    S.Tech ρ a c m φ (u - v) (t - y) := by
  rw [Tech, across_sub, glide_sub, h, k]

theorem map (h : S.Tech ρ a c m φ u t) (f : X ⟶d Y)
    (l : ∀ b, (ψ b).comp f = f.comp (φ b)) :
    S.Tech ρ a c m ψ (across f u) (across f t) := by
  rw [Tech, glide_across φ ψ f l, h, ← across_comp, ← l, across_comp]

theorem lower {n} (le : m ≤ n) (hc : Continuous ρ)
    (k : φ ((p : Light p) ^ m) = 0) (h : S.Tech ρ a c n φ u t) :
    S.Tech ρ a c m φ u t :=
  (glide_congr _ (S.steep_coherent hc a le).symm k _).trans h

theorem map_lower {n} (le : m ≤ n) (hc : Continuous ρ)
    (f : X ⟶d Y) (l : ∀ b, (ψ b).comp f = f.comp (φ b))
    (k : ψ ((p : Light p) ^ m) = 0) (h : S.Tech ρ a c n φ u t) :
    S.Tech ρ a c m ψ (across f u) (across f t) :=
  (h.map ψ f l).lower le hc k

theorem decode_unique (mono : Function.Injective (φ (S.Q c)).f)
    (h : S.Tech ρ a c m φ u t) (k : S.Tech ρ a c m φ v t) : u = v :=
  across_inj _ mono (h.symm.trans k)

theorem step {a' c'} (s : S.Good)
    (mono : Function.Injective (φ (S.Q c)).f)
    (e : S.Step a c a' c')
    (h : S.Tech ρ a c m φ u t) :
    S.Tech ρ a' c' m φ (glide φ (S.rise a c a' c') u) t := by
  refine across_inj _ mono ?_
  rw [← glide_smul, ← s.rise_mul_steep ρ m e, glide_smul, glide_mul, h,
      glide_comm, across_comm]

end Tech

section

variable (s : S.Good) (hc : Continuous ρ) (e : ∀ g, ρ g * ρ g⁻¹ = 1)
    (k : φ ((p : Light p) ^ m) = 0)
include s hc e k

theorem Good.glide_steep_descent (a) (t : I → X) :
    glide φ (S.steep ρ a m) (glide φ (S.descent ρ a m) t) =
      across (φ (S.B a)) t := by
  rw [← glide_mul, glide_congr _ (s.steep_mul_descent hc e a m) k, glide_smul, glide_one]

theorem Good.glide_descent_steep (a) (t : I → X) :
    glide φ (S.descent ρ a m) (glide φ (S.steep ρ a m) t) =
      across (φ (S.B a)) t := by
  rw [← glide_mul, glide_congr _ (s.descent_mul_steep hc e a m) k, glide_smul, glide_one]

theorem Good.glide_steep_inj (mono : Function.Injective (φ (S.B a)).f) :
    Function.Injective (glide φ (S.steep ρ a m)) := by
  intro x y h
  apply across_inj _ mono
  rw [← s.glide_descent_steep hc e k,
      ← s.glide_descent_steep hc e k, h]

theorem Tech.unique (mono : Function.Injective (φ (S.B a)).f)
    {u x y} (hx : S.Tech ρ a c m φ u x) (hy : S.Tech ρ a c m φ u y) :
    x = y :=
  s.glide_steep_inj hc e k mono (hx.trans hy.symm)

theorem Good.tech_matrix (c)
    (g f : Y ⟶d X) (h : (φ (S.B a)).comp f = g) :
    ∃ M : Matrix I I (Y ⟶d X), ∀ u, S.Tech ρ a c m φ (across g u) (matVec M u) := by
  let b := (φ (S.Q c)).comp f
  refine ⟨((S.descent ρ a m).map φ).map (·.comp b), fun u => ?_⟩
  rw [Tech, ← matVec_map]
  change glide φ _ (glide φ _ (across (φ (S.Q c)) (across f u))) = _
  rw [s.glide_steep_descent hc e k, across_comm, ← h, across_comp]

end

end Shader
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
