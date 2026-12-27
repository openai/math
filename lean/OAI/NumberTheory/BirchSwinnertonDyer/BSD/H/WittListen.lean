module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Listener

/-!
# Witt signals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

variable {p : Nat.Primes} {A : BandAlg (CPlus p)} {D E : Type}

instance BandAlg.wNice : WNice A where
  power_norm := A.norm_pow

instance BandAlg.fontFrame : FontFrame p A := Classical.choice (FontFrame.nonempty ..)

namespace Listener

open Font

variable (l : Listener D A)

lemma deep_zero (x : D → CPlus p) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖l.toRingHom x‖ ≤ 1 :=
  Deep.zero_iff.mp (l.deep (fun i => Deep.zero_iff.mpr (hx i)))

def font (l : Listener D A) : (D → Ink p) →ₐ[Ink p] Font p A where
  __ := familyMap l.toRingHom l.deep_zero
  commutes' x := by
    apply ext_ghost; intro j
    change ghost j (familyMap _ _ _) = _
    rw [ghost_familyMap, ghost_algebraMap]
    exact l.commutes (ghost j x)

def readZ : (D → ℤ) →+* Font p A :=
  l.font.toRingHom.comp (RingHom.pi (fun d => (Int.castRingHom _).comp (Pi.evalRingHom _ d)))


lemma readZ_eq (x : D → ℤ) : l.readZ x = l.font (fun d => x d) := rfl

lemma font_const (x : Ink p) : l.font (fun _ => x) = algebraMap _ _ x := l.font.commutes x

lemma readZ_const (x : ℤ) : l.readZ (fun _ => x) = x := by rw [readZ_eq, font_const, map_intCast]

lemma ghost_font (j : ℤ) (x : D → Ink p) :
    ghost j (l.font x) = l (fun i => ghost j (x i)) := ghost_familyMap l.toRingHom l.deep_zero x j

lemma sharp_digit_font (j : ℤ) (n : ℕ) (x : D → Ink p) :
    Tilt.sharp (Tilt.phi j ((l.font x).digit n)) =
      l (fun i => Tilt.sharp (Tilt.phi j ((x i).digit n))) := sharp_digit_familyMap l.toRingHom l.deep_zero x n j

lemma ghost_readZ (j : ℤ) (x : D → ℤ) :
    ghost j (l.readZ x) = l (fun i => x i) := by simp [readZ_eq, ghost_font]

lemma phi_font (j : ℤ) (x : D → Ink p) :
    phi j (l.font x) = l.font (fun i => phi j (x i)) := (familyMap_phi l.toRingHom l.deep_zero x j).symm

lemma phi_readZ (j : ℤ) (x : D → ℤ) : phi j (l.readZ x) = l.readZ x := by
  simp [readZ_eq, phi_font]

@[simp] lemma comp_font (f : D → E) (x : E → Ink p) :
    (l.comp f).font x = l.font (fun d => x (f d)) := by
  apply ext_ghost; intro j
  rw [ghost_font, comp_apply, ghost_font]

@[simp] lemma comp_readZ (f : D → E) (x : E → ℤ) :
    (l.comp f).readZ x = l.readZ (fun d => x (f d)) := by rw [readZ_eq, readZ_eq, comp_font]

end Listener

variable {K : Type} [Field K] [NumberField K] {ι : Type*}

namespace Twist

variable {R : Type} [CommRing R]

@[elab_as_elim]
lemma family_induction {motive : (D → Twist R K) → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (simple : ∀ r : D → R, ∀ x : 𝓞 K, motive (fun d => r d • inc R x)) (x : D → Twist R K) :
    motive x := by
  classical
  let b := RingOfIntegers.basis K
  have : x = ∑ i, fun d => coeff b i (x d) • inc R (b i) :=
    funext fun d => by rw [Finset.sum_apply, sum_coeff]
  rw [this]; clear this
  induction Finset.univ (α := Ix K) using Finset.induction with
  | empty => simpa
  | insert i _ h ih =>
    rw [Finset.sum_insert h]
    exact add _ _ (simple (fun d => coeff b i (x d)) _) ih

def familyHom (R : Type) [CommRing R] : Twist (D → R) K →+* (D → Twist R K) :=
  RingHom.pi (fun d => map (Pi.evalRingHom _ d))

omit [NumberField K] in
lemma familyHom_simple (r : D → R) (x : 𝓞 K) :
    familyHom R (r • inc (D → R) x) = fun d => r d • inc _ x := by
  funext d; simp [familyHom, map_smul', map_inc]

omit [NumberField K] in
lemma coeff_familyHom (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : Twist (D → R) K) (d : D) :
    coeff b i (familyHom R x d) = coeff b i x d := by simp [familyHom, coeff_map]

lemma bijective_familyHom : Function.Bijective (familyHom (D := D) (K := K) R) := by
  constructor
  · intro x y h
    apply coeff_ext (RingOfIntegers.basis K)
    intro i; funext d; rw [← coeff_familyHom, ← coeff_familyHom, h]
  · intro x
    induction x using family_induction with
    | zero => exact ⟨_,map_zero _⟩
    | add x y ih jh =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨y,rfl⟩ := jh
      exact ⟨_,map_add _ x y⟩
    | simple r x => exact ⟨_,familyHom_simple r x⟩

def familyInv (R : Type) [CommRing R] :
    (D → Twist R K) →+* Twist (D → R) K :=
  (RingEquiv.ofBijective _ bijective_familyHom).symm.toRingHom

lemma familyHom_inv (x : D → Twist R K) :
    familyHom R (familyInv R x) = x :=
  (RingEquiv.ofBijective _ bijective_familyHom).apply_symm_apply x

lemma coeff_familyInv (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : D → Twist R K) :
    coeff b i (familyInv R x) = fun d => coeff b i (x d) := by
  funext d; rw [← coeff_familyHom, familyHom_inv]

lemma familyInv_simple (r : D → R) (x : 𝓞 K) :
    familyInv R (fun d => r d • inc R x) = r • inc _ x := by
  apply bijective_familyHom.injective
  rw [familyHom_inv, familyHom_simple]

end Twist


namespace Listener

open Twist

variable (l : Listener D A)

def twist : (D → Twist (Ink p) K) →+* Twist (Font p A) K :=
  (Twist.map l.font.toRingHom).comp (familyInv (Ink p))

def readK : (D → 𝓞 K) →+* Twist (Font p A) K :=
  l.twist.comp (RingHom.pi (fun d => (inc _).comp (Pi.evalRingHom _ d)))

lemma readK_eq (x : D → 𝓞 K) : l.readK x = l.twist (fun d => inc _ (x d)) := rfl

lemma coeff_twist (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : D → Twist (Ink p) K) :
    coeff b i (l.twist x) = l.font (fun d => coeff b i (x d)) := by
  rw [twist, RingHom.comp_apply, coeff_map, coeff_familyInv, AlgHom.toRingHom_eq_coe]; rfl

lemma coeff_readK (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) (x : D → 𝓞 K) :
    coeff b i (l.readK x) = l.readZ (fun d => b.repr (x d) i) := by
  simp only [readK_eq, coeff_twist, coeff_inc, readZ_eq]

lemma twist_simple (x : D → Ink p) (y : 𝓞 K) :
    l.twist (fun d => x d • inc _ y) = l.font x • inc _ y := by
  rw [twist, RingHom.comp_apply, familyInv_simple, Twist.map_smul', Twist.map_inc]; rfl


lemma twist_left (x : D → Ink p) :
    l.twist (fun d => algebraMap _ (Twist _ K) (x d)) = algebraMap _ _ (l.font x) := by
  simpa only [map_one, Twist.smul_eq, mul_one] using twist_simple l x (1 : 𝓞 K)

lemma twist_smul (x : D → Ink p) (y : D → Twist (Ink p) K) :
    l.twist (fun d => x d • y d) = l.font x • l.twist y := by
  rw [Twist.smul_eq, ← twist_left, ← map_mul]
  congr 1; funext d; rw [Pi.mul_apply, Twist.smul_eq]

lemma twist_const (x : Twist (Ink p) K) :
    l.twist (fun _ => x) = Twist.base (Font p A) x := by
  apply coeff_ext (RingOfIntegers.basis K)
  intro i; rw [coeff_twist, font_const, coeff_base]

lemma twist_mul_const (x : Twist (Ink p) K) (y : D → Twist (Ink p) K) :
    l.twist (fun d => x * y d) = Twist.base (Font p A) x * l.twist y := by
  rw [← twist_const, ← map_mul]; rfl

lemma readK_const (x : 𝓞 K) : l.readK (fun _ => x) = inc _ x := by
  rw [readK_eq, twist_const, base_inc]

lemma readK_int (x : D → ℤ) :
    l.readK (fun d => (x d : 𝓞 K)) = algebraMap _ _ (l.readZ x) := by
  rw [readK_eq, readZ_eq, ← twist_left]
  simp

lemma phi_twist (j : ℤ) (x : D → Twist (Ink p) K) :
    phi j (l.twist x) = l.twist (fun d => phi j (x d)) := by
  apply coeff_ext (RingOfIntegers.basis K)
  intro i; simp [coeff_phi, coeff_twist, phi_font]

lemma phi_readK (j : ℤ) (x : D → 𝓞 K) : phi j (l.readK x) = l.readK x := by
  simp [readK_eq, phi_twist, phi_inc]

@[simp] lemma comp_twist (f : D → E) (x : E → Twist (Ink p) K) :
    (l.comp f).twist x = l.twist (fun d => x (f d)) := by
  apply coeff_ext (RingOfIntegers.basis K)
  intro i; rw [coeff_twist, comp_font, coeff_twist]

@[simp] lemma comp_readK (f : D → E) (x : E → 𝓞 K) :
    (l.comp f).readK x = l.readK (fun d => x (f d)) := by simp [readK_eq]


lemma eval_twist (j : ℤ) (σ : K →+* CPlus p) (x : D → Twist (Ink p) K) :
    Twist.eval j σ (l.twist x) = l (fun d => Twist.eval j σ (x d)) := by
  induction x using family_induction with
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    exact (map_zero l).symm
  | add _ _ ih jh =>
    rw [map_add, map_add, ih, jh, ← map_add]
    congr 1; funext d; rw [Pi.add_apply, Pi.add_apply, map_add]
  | simple r y =>
    simp only [twist_simple, eval_smul, eval_inc, Algebra.algebraMap_self_apply, ghost_font]
    rw [← AlgHomClass.commutes l, ← map_mul]; rfl

lemma eval_readK (j : ℤ) (σ : K →+* CPlus p) (x : D → 𝓞 K) :
    Twist.eval j σ (l.readK x) = l (fun d => σ (x d)) := by
  simp [readK_eq, eval_twist, eval_inc]

lemma depth_font {k : ℕ} {b : ℝ} (x : D → Ink p) (h : ∀ d, Font.Depth k b (x d)) :
    Font.Depth k b (l.font x) := by
  intro i hi
  rw [Deep, ← Tilt.norm_sharp, ← Tilt.phi_zero ((l.font x).digit i), l.sharp_digit_font]
  apply l.deep
  intro d
  rw [Deep, Tilt.norm_sharp, Tilt.phi_zero]
  exact h d i hi

end Listener
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
