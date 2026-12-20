module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs

/-!
# Keys

Packaging a literal multiplier with a width. For convenience when
working with lists of literal tests as in the comparison and extraction
steps. `Key.Against[At]` is a literal ideal-membership test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult

@[ext] structure Key (E : Curve) where
  d : HMat ℕ
  m : LitMult E

namespace Key

variable {E : Curve}

instance : CommMonoid (Key E) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.d + y.d, x.m * y.m⟩
  npow n x := ⟨n • x.d, x.m ^ n⟩
  mul_assoc _ _ _ := Key.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Key.ext (zero_add ..) (one_mul ..)
  mul_one _ := Key.ext (add_zero ..) (mul_one ..)
  mul_comm _ _ := Key.ext (add_comm ..) (mul_comm ..)
  npow_zero _ := Key.ext (zero_smul ..) (pow_zero _)
  npow_succ _ _ := Key.ext (succ_nsmul ..) (pow_succ ..)

@[simp] lemma d_one : (1 : Key E).d = 0 := rfl
@[simp] lemma m_one : (1 : Key E).m = 1 := rfl
@[simp] lemma d_mul (x y : Key E) : (x*y).d = x.d + y.d := rfl
@[simp] lemma m_mul (x y : Key E) : (x*y).m = x.m * y.m := rfl
@[simp] lemma d_pow (x : Key E) (n : ℕ) : (x^n).d = n • x.d := rfl
@[simp] lemma m_pow (x : Key E) (n : ℕ) : (x^n).m = x.m ^ n := rfl

/-- Literal image containment against a list, for any allowed residual width. -/
def Against (ks : List (Key E)) (k : Key E) : Prop :=
  ∀ A, (A - k.d).Allowed →
    ImgLE A k.d k.m (fun i => (ks.get i).d) (fun i => (ks.get i).m)

/-- Local literal image containment against a list. -/
def AgainstAt {q : Nat.Primes} (v : Abs (some q)) (b : ℝ)
    (ks : List (Key E)) (k : Key E) : Prop :=
  ∀ A, (A - k.d).Allowed →
    ImgLEAt v b A k.d k.m (fun i => (ks.get i).d) (fun i => (ks.get i).m)

/-- Conjunction for keys. Named to allow a convenient constructor. -/
def All (P : Key E → Prop) (ks : List (Key E)) : Prop :=
  ∀ k ∈ ks, P k

namespace All
variable {P : Key E → Prop} {ks : List (Key E)} {k : Key E}

lemma get (h : All P ks) (i) : P (ks.get i) :=
  h _ (List.get_mem ..)

lemma nil : All P [] := by simp [All]

lemma cons (h : P k) (hs : All P ks) : All P (k :: ks) :=
  List.forall_mem_cons.mpr ⟨h,hs⟩

lemma single (h : P k) : All P [k] := .cons h .nil

lemma head (h : All P (k :: ks)) : P k := h _ List.mem_cons_self

lemma tail (h : All P (k :: ks)) : All P ks := (List.forall_mem_cons.mp h).2

lemma of_get (h : ∀ i, P (ks.get i)) : All P ks :=
  fun _ hx => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx; exact h _

end All
end Key
end OAI.NumberTheory.BSD.RADCOM.LitMult
