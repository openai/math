module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Datum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.CohomSimplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Nonneg.Nonneg
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Finite-group cochains

Homogeneous cochains on J in an abelian category, presented in inhomogeneous
coordinates for the exact functor in each degree. On a coinduced term (cut),
evaluation there identifies these with unrestricted cochains in the cut summand;
contract by prepending the identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat

namespace Datum
open Category Preadditive BSD.Common Simplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

section
variable (I : Type) [Finite I]

abbrev Copies (A : C) := ∐ fun _ : I ↦ A

open scoped Classical in
def parts (A : C) : Parts (fun _ : I ↦ A) (Copies I A) := Parts.coproduct .finite

abbrev copies : C ⥤ C where
  obj := Copies I
  map f := (parts I _).diag (parts I _) (fun _ ↦ f)
  map_id _ := (parts I _).ι_ext (fun i ↦ by simp)
  map_comp _ _ := (parts I _).ι_ext (fun i ↦ by simp)

scoped instance : (copies (C := C) I).Additive where
  map_add := by
    intro X Y f g
    dsimp only [copies]
    exact (parts I _).ι_ext fun i ↦ by simp

scoped instance : (copies (C := C) I).PreservesHomology := by
  refine ((copies (C := C) I).exact_tfae.out 2 3).mp (fun S h ↦ ?_)
  exact (Parts.diag_exactPair (parts I S.X₁) (parts I _) (parts I _)
    (fun _ ↦ S.f) (fun _ ↦ S.g) (fun _ ↦ ShortComplex.Exact.pair h)).exact

end

abbrev Tuple (J : Type) (n : ℕ) := Fin (n+1) → J
abbrev Based (J : Type) [Group J] (n : ℕ) := {x : Tuple J n // x 0 = 1}

variable {J : Type} [Group J] {n : ℕ}

def shift (j : J) (x : Tuple J n) : Tuple J n := fun a ↦ j * x a

def based (x : Tuple J n) : Based J n := ⟨shift (x 0)⁻¹ x, inv_mul_cancel _⟩

lemma based_shift (j : J) (x : Tuple J n) : based (shift j x) = based x :=
  Subtype.ext <| funext fun a ↦ show (j * x 0)⁻¹ * (j * x a) = _ by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl

lemma based_val (x : Based J n) : based x.val = x :=
  Subtype.ext <| funext fun a ↦ show (x.val 0)⁻¹ * _ = _ by rw [x.property, inv_one, one_mul]

lemma shift_based (x : Tuple J n) : shift (x 0) (based x).val = x :=
  funext fun _ ↦ mul_inv_cancel_left ..

abbrev termFunctor (J : Type) [Group J] [Finite J] (n : ℕ) : C ⥤ C := copies (Based J n)
abbrev cube (J : Type) [Group J] [Finite J] (n : ℕ) (A : C) := (termFunctor J n).obj A

variable [Fintype J] {A B A' B' T : C} (d : Datum J A B)

def eval (x : Tuple J n) : cube J n A ⟶ A := (parts _ A).π (based x) ≫ d.ρ (x 0)

lemma eval_shift (j : J) (x : Tuple J n) :
    d.eval (shift j x) = d.eval x ≫ d.ρ j := by
  rw [eval, based_shift, eval, assoc, ← mul]
  rfl

lemma eval_based (x : Based J n) : d.eval x.val = (parts _ A).π x := by
  rw [eval, based_val, x.property, one, comp_id]

lemma eval_ext {f g : T ⟶ cube J n A} (h : ∀ x, f ≫ d.eval x = g ≫ d.eval x) :
    f = g := (parts _ _).π_ext fun x ↦ by rw [← d.eval_based]; exact h _

def pack (z : Tuple J n → (T ⟶ A)) : T ⟶ cube J n A :=
  (parts _ A).lift fun x ↦ z x.val

lemma pack_eval (z : Tuple J n → (T ⟶ A))
    (h : ∀ j x, z (shift j x) = z x ≫ d.ρ j) (x) :
    pack z ≫ d.eval x = z x := by
  rw [eval, pack, Parts.lift_π_assoc, ← h, shift_based]

omit [Group J] [Fintype J] in
lemma δ_post (z : Tuple J n → (T ⟶ A)) (f : A ⟶ B) (x) :
    δ z x ≫ f = δ (fun y ↦ z y ≫ f) x :=
  (δ_map (rightComp T f) _ _).symm

omit [Group J] [Fintype J] in
lemma δ_pre (f : T ⟶ A) (z : Tuple J n → (A ⟶ B)) (x) :
    f ≫ δ z x = δ (fun y ↦ f ≫ z y) x :=
  (δ_map (leftComp B f) _ _).symm

def coboundary (n : ℕ) : cube J n A ⟶ cube J (n+1) A := pack (δ d.eval)

lemma coboundary_eval (x : Tuple J (n+1)) :
    d.coboundary n ≫ d.eval x = δ d.eval x := by
  refine pack_eval d _ (fun j y ↦ ?_) x
  rw [δ_post]
  simp_rw [← eval_shift]
  rfl

lemma coboundary_sq (n) : d.coboundary n ≫ d.coboundary (n+1) = 0 := by
  refine d.eval_ext fun x ↦ ?_
  rw [zero_comp, assoc, coboundary_eval, δ_pre]
  simp_rw [coboundary_eval]
  rw [δ_sq]; rfl

/-- Homogeneous cochains. -/
abbrev nerve : CochainComplex C ℤ :=
  Nonneg.complex (fun n ↦ cube J n A) d.coboundary d.coboundary_sq

lemma nerve_neg {i : ℤ} (hi : i < 0) : IsZero (d.nerve.X i) := Nonneg.isZero_neg hi

lemma nerve_d (n : ℕ) : d.nerve.d n (n+1 : ℕ) = d.coboundary n := Nonneg.d ..

variable (e : Datum J A' B')

lemma map_eval (f : A ⟶ A') (hf : ∀ j, d.ρ j ≫ f = f ≫ e.ρ j) (x : Tuple J n) :
    (termFunctor J n).map f ≫ e.eval x = d.eval x ≫ f := by
  dsimp only [termFunctor, copies, eval]
  rw [Parts.diag_π_assoc, assoc, hf]

def nerveMap (f : A ⟶ A') (hf : ∀ j, d.ρ j ≫ f = f ≫ e.ρ j) :
    d.nerve ⟶ e.nerve :=
  Nonneg.mkHom d.nerve_neg (fun n ↦ (termFunctor J n).map f) <| by
    intro n
    rw [nerve_d, nerve_d]
    refine e.eval_ext fun x ↦ ?_
    rw [assoc, assoc, d.map_eval _ _ hf, ← assoc (d.coboundary n),
      coboundary_eval, coboundary_eval, δ_pre, δ_post]
    simp_rw [d.map_eval _ _ hf]

lemma nerveMap_f (f : A ⟶ A') (hf : ∀ j, d.ρ j ≫ f = f ≫ e.ρ j) (n : ℕ) :
    (d.nerveMap e f hf).f n = (termFunctor J n).map f := rfl

/-! The augmentation and exactness in degree zero. -/

namespace Stage

variable {d} (s : d.Stage)

def aug : s.X ⟶ cube J 0 A := pack fun _ ↦ s.ι

lemma aug_eval (x : Tuple J 0) : s.aug ≫ d.eval x = s.ι :=
  pack_eval d (fun _ ↦ s.ι) (fun j _ ↦ (s.fixed j).symm) x

instance : Mono s.aug := by
  have : Mono (s.aug ≫ d.eval 1) := by rw [s.aug_eval]; infer_instance
  exact mono_of_mono _ (d.eval 1)

lemma aug_zero : s.aug ≫ d.coboundary 0 = 0 := by
  refine d.eval_ext fun x ↦ ?_
  rw [zero_comp, assoc, coboundary_eval, δ_pre]
  simp [δ, Fin.sum_univ_succ, s.aug_eval]

lemma aug_kernel (g : T ⟶ cube J 0 A) (hg : g ≫ d.coboundary 0 = 0) :
    ∃ a, a ≫ s.aug = g := by
  have const (x : Tuple J 0) : g ≫ d.eval x = g ≫ d.eval (Fin.cons 1 Fin.elim0) := by
    have h : δ (fun y ↦ g ≫ d.eval y) (Fin.cons 1 x) = 0 := by
      rw [← δ_pre, ← coboundary_eval, ← assoc, hg, zero_comp]
    rw [δ_cons, δ_base] at h
    exact sub_eq_zero.mp h
  let x₀ : Tuple J 0 := Fin.cons 1 Fin.elim0
  have h : d.Fixed (g ≫ d.eval x₀) := fun j ↦ by rw [assoc, ← eval_shift]; exact const _
  exact ⟨(g ≫ d.eval x₀) ≫ s.p, d.eval_ext fun x ↦ by
    rw [assoc, s.aug_eval, s.lift h]; exact (const x).symm⟩

end Stage

/-! Evaluation on the cut identifies equivariant cochains with **unrestricted**
cochains valued in the cut summand. -/

namespace IsCut

variable {d} {t : A ⟶ A} (h : d.IsCut t)
include h

lemma idem : t ≫ t = t := by
  calc
    _ = (∑ j, d.ρ j⁻¹ ≫ t ≫ d.ρ j) ≫ t := by
      rw [sum_comp, Fintype.sum_eq_single 1]
      · rw [inv_one, d.one, id_comp, comp_id]
      · intro j hj
        rw [assoc, assoc, h.off j hj, comp_zero]
    _ = _ := by rw [h.trace, id_comp]

lemma ext {f g : T ⟶ cube J n A} (he : ∀ x, f ≫ d.eval x ≫ t = g ≫ d.eval x ≫ t) :
    f = g := by
  refine d.eval_ext fun x ↦ ?_
  rw [← cancel_mono (𝟙 A), ← h.trace, comp_sum, comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [assoc, assoc, ← assoc (d.eval x), ← d.eval_shift, ← assoc (d.eval _),
    ← assoc, he, assoc]

lemma lift_cuts (z : Tuple J n → (T ⟶ A)) :
    ∃ f : T ⟶ cube J n A, ∀ x, f ≫ d.eval x ≫ t = z x ≫ t := by
  let w (x : Tuple J n) := ∑ j, z (shift j⁻¹ x) ≫ t ≫ d.ρ j
  have hw (j : J) (x : Tuple J n) : w (shift j x) = w x ≫ d.ρ j := by
    unfold w
    rw [sum_comp]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft j) _ _ fun k ↦ ?_
    have e : shift (j*k)⁻¹ (shift j x) = shift k⁻¹ x := by
      funext i; simp [shift, mul_assoc]
    rw [Equiv.coe_mulLeft, e, d.mul, assoc, assoc]
  refine ⟨pack w, fun x ↦ ?_⟩
  rw [← assoc, d.pack_eval _ hw]
  unfold w
  rw [sum_comp, Fintype.sum_eq_single 1]
  · have : shift 1 x = x := funext fun _ ↦ one_mul _
    rw [inv_one, this, d.one, comp_id, assoc, h.idem]
  · intro j hj
    rw [assoc, assoc, h.off j hj, comp_zero]

lemma primitive (z : T ⟶ cube J (n+1) A) (hz : z ≫ d.coboundary (n+1) = 0) :
    ∃ f, f ≫ d.coboundary n = z := by
  obtain ⟨f,hf⟩ := h.lift_cuts fun x ↦ z ≫ d.eval (Fin.cons 1 x)
  have eq (x : Tuple J n) : (f ≫ d.eval x) ≫ t = (z ≫ d.eval (Fin.cons 1 x)) ≫ t :=
    (assoc ..).trans (hf x)
  refine ⟨f, h.ext fun x ↦ ?_⟩
  have e : δ (fun y ↦ z ≫ d.eval y) (Fin.cons 1 x) = 0 := by
    rw [← δ_pre, ← coboundary_eval, ← assoc, hz, zero_comp]
  rw [δ_cons, sub_eq_zero] at e
  rw [← assoc, ← assoc z, assoc f _ (d.eval _), coboundary_eval, δ_pre, e, δ_post, δ_post]
  simp_rw [eq]

lemma acyclic (i : ℤ) (hi : 0 < i) : d.nerve.ExactAt i := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
  have e : ExactPair (d.nerve.d n (n+1 : ℕ)) (d.nerve.d (n+1 : ℕ) (n+1+1 : ℕ)) := by
    rw [nerve_d, nerve_d]
    exact exactPair_of_lift (d.coboundary_sq n) h.primitive
  rw [exactAt_iff' d.nerve n _ (n+1+1 : ℕ) (by simp) (by simp)]
  exact e.exact

end IsCut

end Datum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
