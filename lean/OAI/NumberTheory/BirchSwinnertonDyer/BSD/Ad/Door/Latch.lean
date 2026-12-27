module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Punctured lines for arithmetic gates

A `Strip` is an affine line minus finitely many points over an algebraic field.
A `Latch` records the two strips `plus` (containing 0 and 1) and `minus`
(also delete 0).

`R` is the ring of a strip, `U` its set of complex points at our chosen
embedding, `atPoint` evaluates. `delete` restricts functions from plus to minus.

`simp` may miss some simp lemmas (e.g. `atPoint_C`) due to projection
indexing; use `rw` or `simp -index only`.

The defining polynomial is nonzero at both 0 and 1. Thus 1 remains available as
an auxiliary point after puncturing at 0.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Polynomial

local notation "Ω" => AlgebraicClosure ℚ

structure Strip (K : IntermediateField ℚ Ω) where
  p : K[X]
  ne : p ≠ 0

namespace Strip
variable {K : IntermediateField ℚ Ω} (S : Strip K)

/-- Implementation detail; localize opaquely. -/
structure Wrap (S : Strip K) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra K[X] carrier]
  loc : IsLocalization.Away S.p carrier

opaque model : Wrap S :=
  { carrier := Localization.Away S.p, loc := inferInstance }

/-- Localization away from `p`. -/
def R : Type := S.model.carrier
instance : CommRing S.R := S.model.ring
instance : Algebra K[X] S.R := S.model.alg
lemma loc : IsLocalization.Away S.p S.R := S.model.loc

/-- Implementation detail; helps infer `IsLocalization` even when the polynomial
is written without the projection `S.p`. -/
class MatchP (p q : K[X]) : Prop where
  eq : p = q

instance (p : K[X]) : MatchP p p := ⟨rfl⟩

instance (p : K[X]) [e : MatchP p S.p] : IsLocalization.Away p S.R := by
  rw [e.eq]
  exact S.loc

instance : Algebra K S.R :=
  ((algebraMap K[X] S.R).comp Polynomial.C).toAlgebra
instance : IsScalarTower K K[X] S.R :=
  .of_algebraMap_eq fun _ => rfl
instance : Algebra ℚ S.R :=
  ((algebraMap K S.R).comp (algebraMap ℚ K)).toAlgebra

abbrev C : K →+* S.R := algebraMap _ _
abbrev lc : K[X] →+* S.R := algebraMap _ _
def z : S.R := S.lc X
def emb (K : IntermediateField ℚ Ω) : K →+* ℂ := (qbarComplex.comp K.val).toRingHom
abbrev σ (_S : Strip K) := emb K
def U : Set ℂ := {x | S.p.eval₂ S.σ x ≠ 0}

lemma surj (r : S.R) : ∃ (n : ℕ) (q : K[X]), r * S.lc S.p ^ n = S.lc q :=
  IsLocalization.Away.surj S.p r

lemma unit_lc : IsUnit (S.lc S.p) :=
  IsLocalization.Away.algebraMap_isUnit S.p

lemma lc_C (x : K) : S.lc (Polynomial.C x) = S.C x := rfl

lemma eval₂_z (q : K[X]) : q.eval₂ S.C S.z = S.lc q := by
  suffices eval₂RingHom S.C S.z = S.lc by exact DFunLike.congr_fun this q
  apply Polynomial.ringHom_ext
  · intro x
    simp [lc_C]
  · simp [z]

lemma unit : IsUnit (S.p.eval₂ S.C S.z) := S.eval₂_z _ ▸ S.unit_lc

variable {D : Type*} [CommRing D] (f : K →+* D) (x : D) (h : IsUnit (S.p.eval₂ f x))

lemma ext {g g' : S.R →+* D} (hC : ∀ a, g (S.C a) = g' (S.C a))
    (hz : g S.z = g' S.z) : g = g' :=
  IsLocalization.ringHom_ext (Submonoid.powers S.p) (Polynomial.ringHom_ext hC hz)

opaque loadEval : {φ : S.R →+* D // ∀ q : K[X], φ (S.lc q) = q.eval₂ f x} :=
  ⟨_, IsLocalization.Away.lift_eq S.p (g := eval₂RingHom f x) h⟩

def eval : S.R →+* D := (S.loadEval f x h).val

lemma eval_lc (q : K[X]) : S.eval f x h (S.lc q) = q.eval₂ f x :=
  (S.loadEval f x h).property _

@[simp] lemma eval_C (a : K) : S.eval f x h (S.C a) = f a := by
  rw [← S.lc_C, eval_lc, eval₂_C]

@[simp] lemma eval_z : S.eval f x h S.z = x := by rw [z, eval_lc, eval₂_X]

lemma unit_hom (g : S.R →+* D) : IsUnit (S.p.eval₂ (g.comp S.C) (g S.z)) :=
  hom_eval₂ S.p S.C g S.z ▸ S.unit.map g

lemma mem_U {x : ℂ} : x ∈ S.U ↔ S.p.eval₂ S.σ x ≠ 0 := .rfl

def atPoint (x : S.U) : S.R →+* ℂ := S.eval S.σ x (Ne.isUnit x.2)

lemma atPoint_lc (x : S.U) (q : K[X]) :
    S.atPoint x (S.lc q) = q.eval₂ S.σ x := S.eval_lc ..

@[simp] lemma atPoint_C (x : S.U) (a : K) : S.atPoint x (S.C a) = S.σ a := S.eval_C ..

@[simp] lemma atPoint_z (x : S.U) : S.atPoint x S.z = x := S.eval_z ..

lemma finite_compl : S.Uᶜ.Finite := by
  apply (_root_.Polynomial.finite_setOfPred_isRoot (p := S.p.map S.σ) (map_ne_zero S.ne)).subset
  intro x hx
  change (S.p.map S.σ).eval x = 0
  rw [eval_map]
  exact not_not.mp hx

instance : Fact S.Uᶜ.Finite := ⟨S.finite_compl⟩

lemma isOpen_U : IsOpen S.U := isClosed_compl_iff.mp S.finite_compl.isClosed

end Strip

structure Latch where
  K : IntermediateField ℚ Ω
  finite : FiniteDimensional ℚ K
  p : K[X]
  ne_zero : p.eval 0 ≠ 0
  ne_one : p.eval 1 ≠ 0

namespace Latch
variable (B : Latch)
attribute [instance] finite

abbrev G := B.K.fixingSubgroup

lemma ne : B.p ≠ 0 := fun h => B.ne_zero (by rw [h, eval_zero])

abbrev plus : Strip B.K := ⟨B.p, B.ne⟩
opaque minusPoly : {p : B.K[X] // p = X*B.p} := ⟨_,rfl⟩
abbrev minus : Strip B.K :=
  ⟨B.minusPoly.val, by rw [B.minusPoly.property]; exact mul_ne_zero X_ne_zero B.ne⟩
lemma minus_p : B.minus.p = X*B.p := B.minusPoly.property

abbrev A := B.plus.R
abbrev R := B.minus.R
abbrev U := B.minus.U
abbrev σ := B.plus.σ

lemma mem_U {x : ℂ} : x ∈ B.U ↔ x ≠ 0 ∧ x ∈ B.plus.U := by
  change B.minus.p.eval₂ B.σ x ≠ 0 ↔ _
  rw [minus_p]
  rw [eval₂_mul, eval₂_X, mul_ne_zero_iff]
  rfl

lemma subset : B.U ⊆ B.plus.U := fun _ h => (B.mem_U.mp h).2

lemma zero_mem : (0:ℂ) ∈ B.plus.U := by
  rw [B.plus.mem_U, ← B.plus.σ.map_zero, eval₂_at_apply, map_zero]
  exact (_root_.map_ne_zero B.σ).mpr B.ne_zero

lemma one_mem : (1:ℂ) ∈ B.U := by
  refine B.mem_U.mpr ⟨one_ne_zero, ?_⟩
  rw [B.plus.mem_U, ← B.plus.σ.map_one, eval₂_at_apply]
  exact (_root_.map_ne_zero B.σ).mpr B.ne_one

def zero : B.plus.U := ⟨0, B.zero_mem⟩
def one : B.U := ⟨1, B.one_mem⟩

@[simp] lemma coe_zero : (B.zero : ℂ) = 0 := rfl
@[simp] lemma coe_one : (B.one : ℂ) = 1 := rfl

def center : B.A →+* B.K := B.plus.eval (.id _) 0 (Ne.isUnit B.ne_zero)
def aux : B.R →+* B.K :=
  B.minus.eval (.id B.K) 1 (Ne.isUnit (by
    change B.minus.p.eval (1:B.K) ≠ 0
    rw [minus_p]
    rw [eval_mul, eval_X, one_mul]
    exact B.ne_one))

@[simp] lemma center_C (a : B.K) : B.center (B.plus.C a) = a := B.plus.eval_C ..
@[simp] lemma aux_C (a : B.K) : B.aux (B.minus.C a) = a := B.minus.eval_C ..
@[simp] lemma center_z : B.center B.plus.z = 0 := B.plus.eval_z ..
@[simp] lemma aux_z : B.aux B.minus.z = 1 := B.minus.eval_z ..

lemma atPoint_zero : B.plus.atPoint B.zero = B.σ.comp B.center := by
  apply B.plus.ext
  · intro a
    rw [RingHom.comp_apply, center_C, Strip.atPoint_C]
  · simp

lemma atPoint_one : B.minus.atPoint B.one = B.σ.comp B.aux := by
  apply B.minus.ext
  · intro a
    rw [Strip.atPoint_C, RingHom.comp_apply, aux_C]
  · simp

lemma unit_iff {D : Type*} [CommRing D] (f : B.K →+* D) (x : D) :
    IsUnit (B.minus.p.eval₂ f x) ↔ IsUnit x ∧ IsUnit (B.p.eval₂ f x) := by
  rw [minus_p]
  rw [eval₂_mul, eval₂_X, IsUnit.mul_iff]

lemma unit_z : IsUnit B.minus.z := ((B.unit_iff ..).mp B.minus.unit).1

def delete : B.A →+* B.R :=
  B.plus.eval B.minus.C B.minus.z (((B.unit_iff ..).mp B.minus.unit).2)

@[simp] lemma delete_C (a : B.K) : B.delete (B.plus.C a) = B.minus.C a := B.plus.eval_C ..
@[simp] lemma delete_z : B.delete B.plus.z = B.minus.z := B.plus.eval_z ..

lemma atPoint_delete (x : B.U) :
    (B.minus.atPoint x).comp B.delete = B.plus.atPoint ⟨x, B.subset x.2⟩ := by
  apply B.plus.ext
  · intro a; rw [RingHom.comp_apply, delete_C, Strip.atPoint_C, Strip.atPoint_C]
  · simp

variable (e : ℕ+)

/-- Opaque to keep polynomial calculations out of definitional equality. -/
opaque rootPoly : {p : B.K[X] // p = B.p.comp (X^(e:ℕ))} := ⟨_,rfl⟩
abbrev root : Latch where
  K := B.K
  finite := B.finite
  p := (B.rootPoly e).val
  ne_zero := by rw [(B.rootPoly e).property, eval_comp, eval_pow, eval_X, zero_pow e.ne_zero]; exact B.ne_zero
  ne_one := by rw [(B.rootPoly e).property, eval_comp, eval_pow, eval_X, one_pow]; exact B.ne_one

lemma root_p : (B.root e).p = B.p.comp (X^(e:ℕ)) := (B.rootPoly e).property

lemma root_eval₂ {D : Type*} [CommRing D] (f : B.K →+* D) (x : D) :
    (B.root e).p.eval₂ f x = B.p.eval₂ f (x^(e:ℕ)) := by
  rw [root_p]
  rw [eval₂_comp, eval₂_pow, eval₂_X]

lemma root_mem_plus {x : ℂ} : x ∈ (B.root e).plus.U ↔ x^(e:ℕ) ∈ B.plus.U := by
  change (B.root e).p.eval₂ _ _ ≠ _ ↔ _
  rw [B.root_eval₂ e]; rfl

lemma root_mem {x : ℂ} : x ∈ (B.root e).U ↔ x^(e:ℕ) ∈ B.U := by
  rw [mem_U, mem_U, root_mem_plus, pow_ne_zero_iff e.ne_zero]

def powerA : B.A →+* (B.root e).A :=
  B.plus.eval (B.root e).plus.C ((B.root e).plus.z^(e:ℕ)) (by
    rw [show B.plus.p = B.p from rfl, ← B.root_eval₂ e]; exact (B.root e).plus.unit)

def power : B.R →+* (B.root e).R :=
  B.minus.eval (B.root e).minus.C ((B.root e).minus.z^(e:ℕ)) (by
    rw [B.unit_iff, ← B.root_eval₂ e]
    obtain ⟨h, H⟩ := ((B.root e).unit_iff ..).mp (B.root e).minus.unit
    exact ⟨h.pow _, H⟩)

def powPointA : C((B.root e).plus.U, B.plus.U) where
  toFun x := ⟨(x:ℂ)^(e:ℕ), (B.root_mem_plus e).mp x.2⟩
  continuous_toFun := by fun_prop

@[simp] lemma powerA_C (a : B.K) :
    B.powerA e (B.plus.C a) = (B.root e).plus.C a := B.plus.eval_C ..
@[simp] lemma powerA_z :
    B.powerA e B.plus.z = (B.root e).plus.z^(e:ℕ) := B.plus.eval_z ..

lemma atPoint_powerA (x : (B.root e).plus.U) :
    ((B.root e).plus.atPoint x).comp (B.powerA e) =
      B.plus.atPoint (B.powPointA e x) := by
  apply B.plus.ext
  · intro a; rw [RingHom.comp_apply, powerA_C, Strip.atPoint_C, Strip.atPoint_C]
  · rw [RingHom.comp_apply, powerA_z, map_pow, Strip.atPoint_z, Strip.atPoint_z]; rfl

lemma center_powerA : (B.root e).center.comp (B.powerA e) = B.center := by
  apply B.plus.ext
  · intro a; rw [RingHom.comp_apply, powerA_C, center_C, center_C]
  · rw [RingHom.comp_apply, powerA_z, map_pow, center_z, center_z, zero_pow e.ne_zero]

@[simp] lemma powPointA_zero : B.powPointA e (B.root e).zero = B.zero := Subtype.ext (zero_pow e.ne_zero)

def powPoint : C((B.root e).U, B.U) where
  toFun x := ⟨(x:ℂ)^(e:ℕ), (B.root_mem e).mp x.2⟩
  continuous_toFun := by fun_prop

@[simp] lemma power_C (a : B.K) :
    B.power e (B.minus.C a) = (B.root e).minus.C a := B.minus.eval_C ..
@[simp] lemma power_z :
    B.power e B.minus.z = (B.root e).minus.z^(e:ℕ) := B.minus.eval_z ..

lemma atPoint_power (x : (B.root e).U) :
    ((B.root e).minus.atPoint x).comp (B.power e) =
      B.minus.atPoint (B.powPoint e x) := by
  apply B.minus.ext
  · intro a; rw [RingHom.comp_apply, power_C, Strip.atPoint_C, Strip.atPoint_C]
  · rw [RingHom.comp_apply, power_z, map_pow, Strip.atPoint_z, Strip.atPoint_z]; rfl

lemma aux_power : (B.root e).aux.comp (B.power e) = B.aux := by
  apply B.minus.ext
  · intro a; rw [RingHom.comp_apply, power_C, aux_C, aux_C]
  · rw [RingHom.comp_apply, power_z, map_pow, aux_z, aux_z, one_pow]

@[simp] lemma powPoint_one : B.powPoint e (B.root e).one = B.one := Subtype.ext (one_pow _)

lemma power_delete :
    (B.power e).comp B.delete = (B.root e).delete.comp (B.powerA e) := by
  apply B.plus.ext
  · intro a; rw [RingHom.comp_apply, RingHom.comp_apply, delete_C, power_C, powerA_C, delete_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, delete_z, power_z, powerA_z, map_pow, delete_z]

end Latch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
