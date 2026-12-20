module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF

/-!
# Fields of definition for horizontal sections

A line and section are `Over F` if they are fixed by every automorphism
of `KB` fixing `F`. We use this criterion's linear-algebraic consequences,
not general descent results.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG
open Space

section
variable {A : Type} [CommRing A] {X Y Z : Space A}

namespace Space

def castExtend (σ : A →+* A) (e : X.base σ = Y) :
    X.Fn →+* Y.Fn := e ▸ X.extend σ

lemma castExtend_smul (σ : A →+* A) (e : X.base σ = Y)
    (k : A) (s : X.Fn) :
    castExtend σ e (k • s) = σ k • castExtend σ e s := by
  cases e; rfl

lemma castExtend_comp (σ τ : A →+* A) (e : X.base (σ.comp τ) = Z)
    (d : X.base τ = Y) (c : Y.base σ = Z) (s : X.Fn) :
    castExtend (σ.comp τ) e s = castExtend σ c (castExtend τ d s) := by
  cases d; cases c; rfl

end Space

namespace Line

def castBase (σ : A →+* A) (e : X.base σ = Y) :
    Line X →+ Line Y := e ▸ baseAdd σ

lemma castExtend_mem (σ : A →+* A) (e : X.base σ = Y)
    {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) :
    Space.castExtend σ e s ∈ (castBase σ e L).sects := by
  cases e; exact L.extend_mem σ hs

lemma castBase_comp (σ τ : A →+* A) (e : X.base (σ.comp τ) = Z)
    (d : X.base τ = Y) (c : Y.base σ = Z) (L : Line X) :
    castBase (σ.comp τ) e L = castBase σ c (castBase τ d L) := by
  cases d; cases c; rfl

end Line

end

variable {X : Space KB}

namespace Space

/-- Base changing the space along any Galois action is strictly the
same space, as is convenient for spaces defined over the integers. -/
class GalStable (X : Space KB) : Prop where
  base_eq (σ : Gal(KB/ℚ)) : X.base σ.toRingHom = X

/-- On explicit curve spaces, this reduces to `extend`. -/
def twist (X : Space KB) [X.GalStable] (σ : Gal(KB/ℚ)) : X.Fn →+* X.Fn :=
  castExtend σ.toRingHom (GalStable.base_eq σ)

variable [X.GalStable] (σ τ : Gal(KB/ℚ)) (s : X.Fn)

lemma twist_smul (k : KB) :
    X.twist σ (k • s) = σ k • X.twist σ s :=
  castExtend_smul σ.toRingHom _ _ _

lemma twist_algebraMap (k : KB) :
    X.twist σ (algebraMap KB X.Fn k) = algebraMap _ _ (σ k) := by
  simpa only [Algebra.smul_def, mul_one, map_one] using
    twist_smul σ (1 : X.Fn) k

@[simp] lemma twist_one : X.twist 1 s = s := rfl

lemma twist_mul :
    X.twist (σ * τ) s = X.twist σ (X.twist τ s) :=
  castExtend_comp σ.toRingHom τ.toRingHom _ _ _ _

@[simp] lemma twist_inv_twist : X.twist σ⁻¹ (X.twist σ s) = s := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

@[simp] lemma twist_twist_inv : X.twist σ (X.twist σ⁻¹ s) = s := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

end Space

namespace Line

variable [X.GalStable]

/-- Twist a line via Galois action. -/
def twist (σ : Gal(KB/ℚ)) : Line X →+ Line X :=
  castBase σ.toRingHom (GalStable.base_eq σ)

variable (σ τ : Gal(KB/ℚ)) (L : Line X)

lemma twist_mem {s : X.Fn} (hs : s ∈ L.sects) :
    X.twist σ s ∈ (twist σ L).sects :=
  castExtend_mem σ.toRingHom _ hs

@[simp] lemma twist_one : twist 1 L = L := rfl

lemma twist_mul : twist (σ * τ) L = twist σ (twist τ L) :=
  castBase_comp σ.toRingHom τ.toRingHom _ _ _ _

@[simp] lemma twist_inv_twist : twist σ⁻¹ (twist σ L) = L := by
  rw [← twist_mul, inv_mul_cancel, twist_one]

@[simp] lemma twist_twist_inv : twist σ (twist σ⁻¹ L) = L := by
  rw [← twist_mul, mul_inv_cancel, twist_one]

lemma twist_mem_iff {s : X.Fn} :
    X.twist σ s ∈ (twist σ L).sects ↔ s ∈ L.sects := by
  refine ⟨fun h => ?_, twist_mem σ L⟩
  simpa using twist_mem σ⁻¹ _ h

end Line

variable [X.GalStable]

namespace Space.Fn

/-- A raw function (e.g. a line section) defined over a given number
field, in Galois action sense. -/
def Over (F : NF) (s : X.Fn) : Prop :=
  ∀ σ ∈ F.field.fixingSubgroup, X.twist σ s = s

namespace Over

variable {F F' : NF} {s t : X.Fn}

lemma mono (hs : Over F s) (h : F ≤ F') : Over F' s :=
  fun σ hσ => hs σ (IntermediateField.fixingSubgroup_le h hσ)

lemma zero : Over F (0 : X.Fn) := fun _ _ => map_zero _

lemma one : Over F (1 : X.Fn) := fun _ _ => map_one _

lemma add (hs : Over F s) (ht : Over F t) : Over F (s + t) :=
  fun σ h => by rw [map_add, hs σ h, ht σ h]

lemma neg (hs : Over F s) : Over F (-s) :=
  fun σ h => by rw [map_neg, hs σ h]

lemma sub (hs : Over F s) (ht : Over F t) : Over F (s - t) :=
  fun σ h => by rw [map_sub, hs σ h, ht σ h]

lemma mul (hs : Over F s) (ht : Over F t) : Over F (s * t) :=
  fun σ h => by rw [map_mul, hs σ h, ht σ h]

lemma pow (hs : Over F s) (n : ℕ) : Over F (s ^ n) :=
  fun σ h => by rw [map_pow, hs σ h]

lemma smul (hs : Over F s) {a : KB} (ha : a ∈ F) : Over F (a • s) :=
  fun σ h => by
    have : σ a = a := (F.field.mem_fixingSubgroup_iff σ).mp h a ha
    rw [twist_smul, hs σ h, this]

lemma algebraMap {a : KB} (ha : a ∈ F) : Over F (algebraMap KB X.Fn a) := by
  simpa only [Algebra.smul_def, mul_one] using (one (X := X)).smul ha

variable {ι : Type*} {u : Finset ι} {f : ι → X.Fn}

lemma sum (hf : ∀ i ∈ u, Over F (f i)) : Over F (∑ i ∈ u, f i) :=
  fun σ h => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hf i hi σ h

lemma prod (hf : ∀ i ∈ u, Over F (f i)) : Over F (∏ i ∈ u, f i) :=
  fun σ h => by rw [map_prod]; exact Finset.prod_congr rfl fun i hi => hf i hi σ h

end Over
end Space.Fn

namespace Line

def Over (F : NF) (L : Line X) : Prop :=
  ∀ σ ∈ F.field.fixingSubgroup, twist σ L = L

namespace Over

variable {F F' : NF} {L M : Line X}

lemma twist_mem (hL : Over F L) {σ : Gal(KB/ℚ)}
    (h : σ ∈ F.field.fixingSubgroup) {s : X.Fn} (hs : s ∈ L.sects) :
    X.twist σ s ∈ L.sects := by
  simpa only [hL σ h] using Line.twist_mem σ L hs

lemma mono (hL : Over F L) (h : F ≤ F') : Over F' L :=
  fun σ hσ => hL σ (IntermediateField.fixingSubgroup_le h hσ)

lemma zero : Over F (0 : Line X) := fun _ _ => map_zero _

lemma add (hL : Over F L) (hM : Over F M) : Over F (L + M) :=
  fun σ h => by rw [map_add, hL σ h, hM σ h]

lemma neg (hL : Over F L) : Over F (-L) :=
  fun σ h => by rw [map_neg, hL σ h]

lemma sub (hL : Over F L) (hM : Over F M) : Over F (L - M) :=
  fun σ h => by rw [map_sub, hL σ h, hM σ h]

lemma nsmul (hL : Over F L) (n : ℕ) : Over F (n • L) :=
  fun σ h => by rw [map_nsmul, hL σ h]

lemma zsmul (hL : Over F L) (n : ℤ) : Over F (n • L) :=
  fun σ h => by rw [map_zsmul, hL σ h]

lemma sum {ι : Type*} {u : Finset ι} {f : ι → Line X}
    (hf : ∀ i ∈ u, Over F (f i)) : Over F (∑ i ∈ u, f i) :=
  fun σ h => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => hf i hi σ h

end Over
end Line

end OAI.NumberTheory.BSD.RADCOM.AG
