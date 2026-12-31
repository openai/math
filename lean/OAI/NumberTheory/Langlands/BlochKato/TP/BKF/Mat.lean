module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
## Matrix toolkit

Maps, inverses, blocks and polynomial changes of variables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open Matrix (diagonal diagonal_map fromBlocks)

abbrev Sq (ι : Type*) (R : Type*) := Matrix ι ι R

section
variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] {a b : M}

abbrev back := Ring.inverse (M₀:=M)

lemma back_mul (ha : IsUnit a) : back a * a = 1 := Ring.inverse_mul_cancel _ ha
lemma mul_back (ha : IsUnit a) : a * back a = 1 := Ring.mul_inverse_cancel _ ha
lemma back_unit (ha : IsUnit a) : IsUnit (back a) := ⟨⟨_, _, back_mul ha, mul_back ha⟩, rfl⟩
lemma back_mul_eq (ha : IsUnit a) : back (a * b) = back b * back a := Ring.inverse_mul (.inl ha)
lemma map_back {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) (ha : IsUnit a) :
    f (back a) = back (f a) := (ha.map f).mul_right_cancel (by
  rw [← map_mul, back_mul ha, map_one, back_mul (ha.map f)])
lemma back_back (ha : IsUnit a) : back (back a) = a :=
  (back_unit ha).mul_right_cancel (by rw [back_mul (back_unit ha), mul_back ha])
end

variable {ι κ σ : Type*} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

lemma mmap_add (A B : Matrix ι κ R) (f : R →+* S) :
    (A + B).map f = A.map f + B.map f :=
  Matrix.map_add _ (_root_.map_add _) _ _

lemma mmap_inj {f : R →+* S} (hf : Function.Injective f) {A B : Matrix ι κ R}
    (e : A.map f = B.map f) : A = B := Matrix.map_injective hf e

lemma mmap_lift (f : R →+* S) {A : Matrix ι κ S}
    (h : ∀ i j, A i j ∈ Set.range f) : ∃ B : Matrix ι κ R, B.map f = A := by
  choose b hb using h
  exact ⟨Matrix.of b, Matrix.ext hb⟩

lemma mmap_flat {f : R →+* S} {g : S →+* T} {k : R →+* T}
    (h : ∀ x, g (f x) = k x) (A : Matrix ι κ R) :
    (A.map f).map g = A.map k := Matrix.ext fun _ _ => h _

lemma mmap_exchange {R' : Type*} [CommRing R'] {f : R →+* S} {g : S →+* T}
    {f' : R →+* R'} {g' : R' →+* T}
    (h : ∀ x, g (f x) = g' (f' x)) (A : Matrix ι κ R) :
    (A.map f).map g = (A.map f').map g' := Matrix.ext fun _ _ => h _

lemma mmap_diag [DecidableEq ι] (f : R →+* S) (d : ι → R) :
    (diagonal d).map f = diagonal (fun i => f (d i)) :=
  diagonal_map (map_zero f)

section
variable [Fintype ι] [DecidableEq ι] {A : Sq ι R}

lemma mmap_unit (f : R →+* S) (h : IsUnit A) : IsUnit (A.map f) :=
  h.map f.mapMatrix

lemma mmap_back (f : R →+* S) (h : IsUnit A) : (back A).map f = back (A.map f) :=
  map_back f.mapMatrix h

lemma back_mul_mul (h : IsUnit A) (B : Matrix ι κ R) : back A * (A * B) = B := by
  rw [← Matrix.mul_assoc, back_mul h, Matrix.one_mul]

lemma mul_back_mul (h : IsUnit A) (B : Matrix ι κ R) : A * (back A * B) = B := by
  rw [← Matrix.mul_assoc, mul_back h, Matrix.one_mul]

lemma unit_cancel (h : IsUnit A) {B C : Matrix ι κ R} (e : A * B = A * C) : B = C := by
  rw [← back_mul_mul h B, e, back_mul_mul h]

lemma unit_smul {c : R} (hc : IsUnit c) (h : IsUnit A) : IsUnit (c • A) := by
  rw [Algebra.smul_def]; exact (hc.map _).mul h

lemma unit_mat {B : Sq ι R} (e : A * B = 1) : IsUnit A :=
  ⟨⟨_, _, e, mul_eq_one_comm.mp e⟩, rfl⟩

lemma unit_diag (d : ι → R) (h : ∀ i, IsUnit (d i)) : IsUnit (diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => h i)

lemma block_unit [Fintype κ] [DecidableEq κ] {D : Sq κ R} (ha : IsUnit A)
    (hd : IsUnit D) (B) : IsUnit (fromBlocks A B 0 D) := by
  rw [Matrix.isUnit_iff_isUnit_det] at ha hd ⊢
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact ha.mul hd

def Based (f : R →+* S) (B : Sq ι S) := ∃ A : Sq ι R, IsUnit A ∧ A.map f = B

namespace Based
variable {f : R →+* S} {B C : Sq ι S}

lemma image (h : IsUnit A) : Based f (A.map f) := ⟨_, h, rfl⟩

lemma unit (h : Based f B) : IsUnit B := by obtain ⟨_, h, rfl⟩ := h;exact mmap_unit _ h

lemma reflect (h : Based f (A.map f)) (hf : Function.Injective f) : IsUnit A :=
  let ⟨_, ha, e⟩ := h
  mmap_inj hf e ▸ ha

lemma mul (h : Based f B) (k : Based f C) : Based f (B * C) :=
  let ⟨_, h, e⟩ := h
  let ⟨_, k, d⟩ := k
  ⟨_, h.mul k, by rw [Matrix.map_mul, e, d]⟩

lemma inv (h : Based f B) : Based f (back B) :=
  let ⟨_, h, e⟩ := h
  ⟨_, back_unit h, by rw [mmap_back _ h, e]⟩

lemma of_mul (h : Based f B) (k : Based f (B * C)) : Based f C := by
  simpa only [back_mul_mul h.unit] using h.inv.mul k

lemma of_mul' (h : Based f C) (k : Based f (B * C)) : Based f B := by
  simpa only [mul_assoc, mul_back h.unit, mul_one] using k.mul h.inv

lemma map {R' : Type*} [CommRing R'] {g : S →+* T} {f' : R →+* R'} {g' : R' →+* T}
    (h : Based f B) (he : ∀ x, g (f x) = g' (f' x)) : Based g' (B.map g) := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, mmap_unit f' h, (mmap_exchange he _).symm⟩

lemma of_lifts (hf : Function.Injective f) (hu : IsUnit B)
    (h : ∃ A : Sq ι R, A.map f = B) (k : ∃ A : Sq ι R, A.map f = back B) : Based f B := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, k⟩ := k
  exact ⟨a, unit_mat (B := b) (mmap_inj hf (by rw [Matrix.map_mul, mmap_one, k, mul_back hu])), rfl⟩

end Based
end

open Polynomial (C X)
open scoped Polynomial

abbrev rise := Polynomial.mapRingHom (R := R) (S := S)
abbrev ev := Polynomial.eval₂RingHom (R := R) (S := S)

def cv (f : R →+* S) (x : S) : R[X] →+* S[X] := ev (C.comp f) (X + C x)

section
variable (f : R →+* S) (x : S)

lemma rise_inj (hf : Function.Injective f) : Function.Injective (rise f) :=
  Polynomial.map_injective f hf

lemma coeff_rise (P : R[X]) (n) : (rise f P).coeff n = f (P.coeff n) :=
  Polynomial.coeff_map f n

lemma rise_C (a) : rise f (C a) = C (f a) := Polynomial.map_C f
lemma rise_X : rise f X = X := Polynomial.map_X f
lemma ev_C (a) : ev f x (C a) = f a := Polynomial.eval₂_C ..
lemma ev_X : ev f x X = x := Polynomial.eval₂_X ..
lemma cv_C (a) : cv f x (C a) = C (f a) := ev_C ..
lemma cv_X : cv f x X = X + C x := ev_X ..

lemma cv_zero : cv f 0 = rise f := Polynomial.ringHom_ext
  (fun _ => by rw [cv_C, rise_C]) (by rw [cv_X, rise_X, map_zero, add_zero])

lemma rise_id (P : R[X]) : rise (RingHom.id R) P = P := Polynomial.map_id

lemma rise_lift {P : S[X]} (h : ∀ n, P.coeff n ∈ Set.range f) : P ∈ Set.range (rise f) :=
  (Polynomial.mem_lifts P).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr h)

end

lemma poly_ext {f g : R[X] →+* S} (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X)
    (P) : f P = g P := DFunLike.congr_fun (Polynomial.ringHom_ext hc hx) _

section
variable {f : R →+* S} {g : S →+* T} {k : R →+* T}
    (h : ∀ a, g (f a) = k a) {x : S} {y z : T} (e : y + g x = z)
include h e

lemma cv_cv (P) : cv g y (cv f x P) = cv k z P :=
  poly_ext (f := (cv g y).comp (cv f x))
    (fun _ => by rw [RingHom.comp_apply, cv_C, cv_C, h, cv_C])
    (by rw [RingHom.comp_apply, cv_X, map_add, cv_X, cv_C, add_assoc, ← map_add, e, cv_X]) _

lemma ev_cv (P) : ev g y (cv f x P) = ev k z P :=
  poly_ext (f := (ev g y).comp (cv f x))
    (fun _ => by rw [RingHom.comp_apply, cv_C, ev_C, h, ev_C])
    (by rw [RingHom.comp_apply, cv_X, map_add, ev_X, ev_C, e, ev_X]) _

end

lemma poly_single {f : R[X] →+* S} {g : S →+* T} {k : R[X] →+* T}
    (hc : ∀ a, g (f (C a)) = k (C a)) (hx : g (f X) = k X) (P) :
    g (f P) = k P := poly_ext (f := g.comp f) hc hx _

lemma poly_exchange {R' : Type*} [CommRing R']
    {f : R[X] →+* S} {g : S →+* T} {f' : R[X] →+* R'} {g' : R' →+* T}
    (hc : ∀ a, g (f (C a)) = g' (f' (C a))) (hx : g (f X) = g' (f' X)) (P) :
    g (f P) = g' (f' P) := poly_single (k := g'.comp f') hc hx _

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
