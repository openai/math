module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil

/-!
# Path-backed symbols

Path transport from an affine curve over ℚ, with a holomorphic filtration
on its truncated path torsor as an archimedean test. This criterion allows
arbitrary rational linear maps, but only one path module at a time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common TruncPath
open scoped Analytic _root_.Matrix

section
variable {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ} {ι : Type}

/-- Extension of scalars of a rational linear readout on a path space. -/
def prolong (K : Type*) [Field K] [CharZero K]
    (t : P ℚ d a b →ₗ[ℚ] (ι → ℚ)) :
    P K d a b →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => lift K d _
    ((((order_cls ℚ d).post t).post (LinearMap.proj i : (ι → ℚ) →ₗ[ℚ] ℚ)).post (Rat.castHom K))


variable (K : Type*) [Field K] [CharZero K] (t : P ℚ d a b →ₗ[ℚ] (ι → ℚ))

lemma prolong_cls (p : Arc a b) (i : ι) :
    prolong K t (cls _ _ p) i = t (cls _ _ p) i := by
  simp [prolong]

lemma prolong_extend (x : P ℚ d a b) (i : ι) :
    prolong K t (extend K x) i = t x i := by
  induction x <;> simp_all [prolong_cls, Algebra.smul_def]

lemma prolong_unique (u : P K d a b →ₗ[K] (ι → K))
    (h : ∀ x i, u (extend K x) i = t x i) : prolong K t = u := by
  apply LinearMap.ext
  intro x
  induction x with
  | cls p =>
    ext i
    rw [prolong_cls]
    simpa using (h (cls _ _ p) i).symm
  | _ => simp_all

lemma prolong_add (v : P ℚ d a b →ₗ[ℚ] (ι → ℚ)) :
    prolong K (t + v) = prolong K t + prolong K v :=
  prolong_unique K _ _ fun x i => by simp [prolong_extend]

lemma prolong_smul (q : ℚ) : prolong K (q • t) = (q : K) • prolong K t :=
  prolong_unique K _ _ fun x i => by simp [prolong_extend]

end

variable {V : Coeff}

/-- Geometric witness for a symbol. -/
structure Backing (s : Symbol V) where
  X : Sch ℚ
  [curve : X.IsAffineCurve]
  d : ℕ
  a : X.pts ℚ
  b : X.pts ℚ
  F : Flag d (cx X a)
  good : GoodFil (X.bc incQ) d (cx X a) F
  t : RatP X ℚ d a b →ₗ[ℚ] (V.ι → ℚ)
  fil (x) : x ∈ F (cx X b) → prolong ℂ t x + aug x • s.arch = 0
  gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (x) :
    prolong ℚ_[ℓ] t (galQ X d a b ℓ g x) =
    V.actQ ℓ g *ᵥ prolong ℚ_[ℓ] t x + aug x • s.z ℓ g

attribute [instance] Backing.curve

structure Backed (s : Symbol V) : Prop where
  arch_real : V.conj.castInt ℂ *ᵥ s.arch = star s.arch
  z_conj (ℓ : Nat.Primes) : s.z ℓ qbarConj = 0
  backing : Nonempty (Backing s)


def Backing.smul {s : Symbol V} (W : Backing s) (q : ℚ) : Backing (q • s) where
  X := W.X
  d := W.d
  a := W.a
  b := W.b
  F := W.F
  good := W.good
  t := q • W.t
  fil x hx := by
    rw [prolong_smul, LinearMap.smul_apply, arch_smul,
      ← Rat.cast_smul_eq_qsmul ℂ, smul_comm (aug x), ← smul_add, W.fil x hx, smul_zero]
  gal ℓ g x := by
    rw [prolong_smul, LinearMap.smul_apply, W.gal, z_smul, LinearMap.smul_apply,
      Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, ← Rat.cast_smul_eq_qsmul ℚ_[ℓ],
      smul_add, smul_comm (aug x)]

lemma Backed.smul {s : Symbol V} (h : s.Backed) (q : ℚ) : (q • s).Backed where
  arch_real := by simp [Matrix.mulVec_smul, h.arch_real]
  z_conj ℓ := by simp [h.z_conj]
  backing := h.backing.map fun W => W.smul q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
