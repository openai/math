module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic

/-!
# Integral labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
variable {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ}

lemma clear (x : P ℚ d a b) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ y : P ℤ d a b, extend ℚ y = (n:ℚ) • x := by
  induction x using P.inductionOn with
  | cls p => exact ⟨1,one_ne_zero,cls _ _ p,by simp⟩
  | zero => exact ⟨1,one_ne_zero,0,by simp⟩
  | add x y ih jh =>
    obtain ⟨n,hn,u,hu⟩ := ih
    obtain ⟨m,hm,v,hv⟩ := jh
    refine ⟨n*m,mul_ne_zero hn hm,m • u + n • v,?_⟩
    rw [map_add,map_zsmul,map_zsmul,hu,hv,← Int.cast_smul_eq_zsmul ℚ m,
      ← Int.cast_smul_eq_zsmul ℚ n,smul_smul,smul_smul,mul_comm (m:ℚ),Int.cast_mul,smul_add]
  | smul c x ih =>
    obtain ⟨n,hn,u,hu⟩ := ih
    refine ⟨n*c.den, mul_ne_zero hn (by exact_mod_cast c.den_ne_zero), c.num • u, ?_⟩
    rw [map_zsmul,hu,← Int.cast_smul_eq_zsmul ℚ c.num,smul_smul,smul_smul,Int.cast_mul,
      Int.cast_natCast,mul_assoc,Rat.den_mul_eq_num,mul_comm]

/-- Integer labels. -/
@[ext]
structure Label (d : ℕ) (a b : X) (V : Type) where
  z : P ℤ d a b →ₗ[ℤ] (V → ℤ)

namespace Label

variable {V : Type} (L : Label d a b V)

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S]

def read : P S d a b →ₗ[S] (V → S) :=
  LinearMap.pi fun v => lift S d _
    ((((order_cls ℤ d).post L.z).post (LinearMap.proj v : (V → ℤ) →ₗ[ℤ] ℤ)).post (Int.castRingHom S))

lemma read_cls (p : Arc a b) (v) : L.read S (cls _ _ p) v = L.z (cls _ _ p) v := by
  simp [read]

@[simp]
lemma read_int (x : P ℤ d a b) : L.read ℤ x = L.z x := by
  induction x with
  | cls => ext; simp [read_cls]
  | _ => simp_all

lemma read_extend [Algebra R S] (x : P R d a b) (v) :
    L.read S (extend S x) v = algebraMap R S (L.read R x v) := by
  induction x <;> simp_all [read_cls,Algebra.smul_def]

@[simp]
lemma read_extend_int (x : P ℤ d a b) (v) :
    L.read S (extend S x) v = L.z x v := by simp [read_extend]

end Label
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
