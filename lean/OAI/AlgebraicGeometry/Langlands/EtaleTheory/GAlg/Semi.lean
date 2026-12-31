module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded

/-!
# Graded semilinear maps
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg


set_option autoImplicit false

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U]

@[ext]
structure Semi (σ : R →+* S) (A : GAlg R) (B : GAlg S) where
  f (i : ℕ) : A i →ₛₗ[σ] B i
  map_one : f 0 A.one = B.one
  map_cup {i j k : ℕ} (e : i + j = k) (x : A i) (y : A j) :
    f _ (A.cup e x y) = B.cup e (f _ x) (f _ y)

namespace Semi

variable {σ : R →+* S} {τ : S →+* U}
variable {A A' : GAlg R} {B B' : GAlg S} {C : GAlg U}

instance : CoeFun (Semi σ A B) (fun _ => ∀ i, A i →ₛₗ[σ] B i) := ⟨f⟩

attribute [simp] map_one map_cup

def of (h : A.Hom A') : Semi (RingHom.id R) A A' :=
  ⟨h.f,h.map_one,h.map_cup⟩

variable (f : Semi σ A B)

def comp {ρ} [RingHomCompTriple σ τ ρ] (g : Semi τ B C) (f : Semi σ A B) : Semi ρ A C where
  f i := (g i).comp (f i)
  map_one := by simp
  map_cup := by simp


variable {i : ℕ}

@[simp] lemma of_f (h : A.Hom A') (i : ℕ) : of h i = h i := rfl
@[simp] lemma comp_f (g : Semi τ B C) {ρ} [RingHomCompTriple σ τ ρ] (i : ℕ) :
    (g.comp f : Semi ρ A C) i = (g i).comp (f i) := rfl

lemma pow_smul (a : R) (x : A i) (m : ℕ) :
    A.pow (a • x) m = a ^ m • A.pow x m := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ,pow_succ,ih, _root_.pow_succ]
    simp [smul_smul,mul_comm]

@[simp] lemma map_pow (x : A i) (m : ℕ) :
    f _ (A.pow x m) = B.pow (f _ x) m := by
  induction m with
  | zero => exact f.map_one
  | succ _ ih => simp [pow_succ, ih]

/-- Commuting square with semilinear vertical sides. -/
def Square (f' : Semi σ A' B') (a : A.Hom A') (b : B.Hom B') : Prop :=
  ∀ (k : ℕ) (x : A k), f' k (a k x) = b k (f k x)

end Semi
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
