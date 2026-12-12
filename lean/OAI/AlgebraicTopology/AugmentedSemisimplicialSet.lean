import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import OAI.AlgebraicTopology.NatChainComplex

/-!
Face maps give an alternating differential on finitely supported chains. The index counts vertices,
with index zero reserved for the augmentation.
-/

/-! ## Alternating face complex of sets of cells including with zero vertices -/

namespace OAI.AlgebraicTopology

noncomputable section

universe u v w w'
structure AugmentedSemisimplicialSet where
  C : ℕ → Type u
  face : ∀ {n}, Fin (n+1) → C (n+1) → C n
  face_face : ∀ {n} (i : Fin (n+2)) (j : Fin (n+1)) (x : C (n+2)),
    face (j.predAbove i) (face (i.succAbove j) x) = face j (face i x)

namespace AugmentedSemisimplicialSet
open Function LinearMap NatChainComplex
variable (A : AugmentedSemisimplicialSet.{u}) {B : AugmentedSemisimplicialSet.{v}} (k : Type w)
  [CommRing k]
variable {n : ℕ}

abbrev Ch (n) := A.C n →₀ k

theorem ext_single {X : Type*} [AddCommGroup X] [Module k X] {f g : Ch A k n →ₗ[k] X}
 (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro x r; rw [show Finsupp.single x r = r• Finsupp.single x (1 : k) by simp, map_smul, map_smul, h x]

def δ {n : ℕ} : A.Ch k (n+1) →ₗ[k] A.Ch k n :=
  Finsupp.linearCombination k fun x => ∑ i : Fin (n+1), (-1 : k) ^ (i : ℕ) • Finsupp.single
    (A.face i x) 1

lemma δ_single (x : A.C (n+1)) :
    A.δ k (Finsupp.single x 1)=∑ i : Fin (n+1), (-1 : k)^(i : ℕ) • Finsupp.single
      (A.face i x) 1 := by
  rw [δ, Finsupp.linearCombination_single, one_smul]

lemma sign_exchange (i : Fin (n+1)) (j : Fin n) :
    (-1 : k)^((i.succAbove j) : ℕ)*(-1)^((j.predAbove i) : ℕ) =
    -((-1)^ (i : ℕ) * (-1)^ (j : ℕ)) := by
  rcases lt_or_ge j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]; simp only [Fin.val_castSucc]
    have J : i ≠ 0 := Fin.ne_zero_of_lt h; have I := congrArg Fin.val (Fin.succ_pred i J)
    change (-1 : k)^ (j : ℕ) * (-1)^((i.pred J) : ℕ) = _
    have T : (-1 : k)^(i : ℕ) = (-1)^ ((i.pred J) : ℕ) * (-1) :=
      (congrArg (fun x => (-1 : k)^x) I.symm).trans (pow_succ ..)
    rw [T, mul_neg, mul_one, neg_mul, neg_neg, mul_comm]
  rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]; simp only [Fin.val_succ, Fin.coe_castPred, pow_succ, mul_neg, mul_one, neg_mul]
  rw [mul_comm]

lemma δ_comp_δ : (A.δ k (n := n)) ∘ₗ A.δ k = 0 := by
  apply ext_single A k; intro x; change A.δ k (A.δ k (Finsupp.single x 1)) = 0
  rw [δ_single, map_sum]; simp_rw [map_smul, δ_single, Finset.smul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  apply Finset.sum_ninvolution (fun (ij : Fin (n+2) × Fin (n+1)) => (ij.1.succAbove ij.2,
        ij.2.predAbove ij.1))
  · rintro ⟨i, j⟩; exact (show (-1 : k)^ (i : ℕ) • ((-1 : k)^ (j : ℕ) • (Finsupp.single (A.face j (A.face i x)) (1 : k))) +
       (-1 : k)^ ((i.succAbove j) : ℕ) • ((-1 : k)^ ((j.predAbove i) : ℕ) • (Finsupp.single (A.face _ (A.face (i.succAbove j) x)) (1 : k))) = 0 by
       rw [A.face_face i j x, smul_smul, smul_smul, sign_exchange k i j, neg_smul, add_neg_cancel])
  · rintro ⟨i, j⟩ _ e; exact Fin.succAbove_ne _ _ (congrArg Prod.fst e)
  · intro; apply Finset.mem_univ
  rintro ⟨i, j⟩; exact Prod.ext (Fin.succAbove_succAbove_predAbove ..) (Fin.predAbove_predAbove_succAbove ..)

@[implicit_reducible] def chain : NatChainComplex.{w, max u w} k :=
  { M := A.Ch k, d := A.δ k, d_d := fun x => DFunLike.congr_fun (A.δ_comp_δ k) x }

variable {A k} {X : Type w'} [AddCommGroup X] [Module k X]

abbrev generator (x : A.C n) : (A.chain k).M n := Finsupp.single x 1

lemma d_generator (x : A.C (n+1)) :
    (A.chain k).d (generator x)=∑ i : Fin (n+1), (-1 : k)^(i : ℕ) • generator (A.face i x) :=
  A.δ_single k x

def free (f : A.C n → X) : (A.chain k).M n →ₗ[k] X := Finsupp.linearCombination k f

lemma free_generator (f : A.C n → X) (x : A.C n) :
    (free f : (A.chain k).M n →ₗ[k] X) (generator x) = f x := by
  change Finsupp.linearCombination k f (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

lemma ext_generator {f g : (A.chain k).M n →ₗ[k] X} (h : ∀ x : A.C n, f (generator x) =
      g (generator x)) :
    f = g :=
  ext_single A k h

def map {f : ∀ n, A.C n → B.C n} (h : ∀ n (i : Fin (n+1)) (x), B.face i (f (n+1) x) =
      f n (A.face i x)) :
    Hom (A.chain k) (B.chain k) := by
  let l (n) : (A.chain k).M n →ₗ[k] (B.chain k).M n := free (fun x => generator (f n x))
  refine ⟨l _, fun {n} x => DFunLike.congr_fun (show (B.chain k).d ∘ₗ l (n+1) =
        l n ∘ₗ (A.chain k).d from ?_) x⟩
  apply ext_generator; intro x
  simp_rw [LinearMap.comp_apply, l, free_generator, d_generator, map_sum, map_smul, free_generator, h]

end AugmentedSemisimplicialSet

end

end OAI.AlgebraicTopology

/-! ## Supports and windows -/

namespace OAI.AlgebraicTopology.AugmentedSemisimplicialSet

noncomputable section

open LinearMap NatChainComplex NatChainComplex.Subcomplex Set Function
universe u v w w'
variable {A : AugmentedSemisimplicialSet.{u}} {B : AugmentedSemisimplicialSet.{v}} {k : Type w}
  [CommRing k]
 {W : Type w'} [AddCommGroup W] [Module k W]
variable {n m : ℕ}
variable {x : (A.chain k).M n} {u : A.C n}
variable (S S' : Set (A.C n))

def supported : Submodule k ((A.chain k).M n) := Finsupp.supported k k S

lemma mem_supported_iff (x : (A.chain k).M n) :
    x ∈ supported S ↔ ((x : A.Ch k n).support : Set (A.C n)) ⊆ S := Iff.rfl

lemma supported_univ : supported (k := k) (Set.univ : Set (A.C n))=⊤ := Finsupp.supported_univ

lemma supported_mono (p : S ⊆ S') : supported (k := k) S ≤ supported S' := Finsupp.supported_mono p

lemma supported_inter : supported (k := k) (S∩S') = supported S⊓supported S' :=
  Finsupp.supported_inter S S'

lemma supported_eq_span : supported (k := k) S = Submodule.span _ (generator '' S) :=
  Finsupp.supported_eq_span_single k S

lemma generator_mem_supported (hu : u ∈ S) : (generator u : (A.chain k).M n) ∈ supported S :=
  Finsupp.single_mem_supported k 1 hu

lemma supported_le {L : Submodule k ((A.chain k).M n)} (h : ∀ x : A.C n, x ∈ S → generator x ∈ L) :
    supported S ≤ L := by
 rw [supported_eq_span]; apply Submodule.span_le.mpr; rintro _ ⟨x, hx, rfl⟩; exact h x hx

lemma map_supported_le (f : (A.chain k).M n →ₗ[k] W) (L : Submodule k W)
    (h : ∀ x : A.C n, x ∈ S → f (generator x) ∈ L) :
    supported S ≤ L.comap f :=
  supported_le S h

lemma range_le_of_generators (f : (A.chain k).M n →ₗ[k] W) (L : Submodule k W)
    (h : ∀ x : A.C n, f (generator x) ∈ L) (x) :
    f x ∈ L :=
 map_supported_le _ f L (fun x _ => h x) (show x ∈ supported univ by rw [supported_univ]; exact Submodule.mem_top)

def supportedSubcomplex (P : ∀ n, Set (A.C n)) (h : ∀ n (i : Fin (n+1)),
      MapsTo (A.face i) (P (n+1)) (P n)) :
    Subcomplex (A.chain k) :=
  ⟨supported (P _), fun {n x} hx => map_supported_le (P (n+1)) (L := supported (P n))
      (f := (A.chain k).d)
     (fun z hz => by rw [d_generator]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (generator_mem_supported _ (h n i hz))) hx⟩

end

end OAI.AlgebraicTopology.AugmentedSemisimplicialSet

namespace OAI.AlgebraicTopology.AugmentedSemisimplicialSet

noncomputable section

open NatChainComplex Function LinearMap
universe u v w
variable {k : Type u} [CommRing k]
variable (A : AugmentedSemisimplicialSet.{v}) {n : ℕ} (K : Type w) [CommRing K]
open Finsupp
section
variable {K}
variable (f : k →+* K)

private def semilinearMap : k →ₛₗ[f] K := { f with map_smul' := fun x y => map_mul f x y }

def changeCoeffs (n) : (A.chain k).M n →ₛₗ[f] (A.chain K).M n :=
  mapRange.linearMap (semilinearMap f)

private lemma changeCoeffs_generator (a : A.C n) :
    changeCoeffs A f n (generator a) = generator a := by
 change mapRange (semilinearMap f) ((semilinearMap f).map_zero) (single a 1) = single a _
 rw [mapRange_single]; exact congrArg _ f.map_one

lemma d_changeCoeffs (x : (A.chain k).M (n+1)) :
    (A.chain K).d (changeCoeffs A f _ x) = changeCoeffs A f _ ((A.chain k).d x) := by
 let p := (A.chain K).d.comp (changeCoeffs A f (n+1)); let q := (changeCoeffs A f n).comp (A.chain k).d
 refine DFunLike.congr_fun (show p = q from ?_) x
 have J (a : A.C (n+1)) : p (generator a) = q (generator a) := by
   dsimp only [p, q]; rw [LinearMap.comp_apply, LinearMap.comp_apply, changeCoeffs_generator, d_generator, d_generator, map_sum]; simp [map_smulₛₗ, changeCoeffs_generator]
 apply lhom_ext ; intro a r
 rw [show single a r = r• single a (1 : k) by simp]; exact (map_smulₛₗ p r _).trans ((congrArg _ (J a)).trans (map_smulₛₗ q r _).symm)

lemma changeCoeffs_cycle {x : (A.chain k).M n} (h : (A.chain k).IsCycle x) :
    (A.chain K).IsCycle (changeCoeffs A f _ x) := by
 cases n with | zero => exact IsCycle.degree_zero _ | succ n => apply (IsCycle.iff_d_eq_zero _).mpr; rw [d_changeCoeffs,(IsCycle.iff_d_eq_zero _).mp h,map_zero]

end

private lemma surjective_mod (r : ℕ) (y : (A.chain (ZMod r)).M n) :
    ∃ x, changeCoeffs A (Int.castRingHom (ZMod r)) _ x = y := by
 change y ∈ Set.range (@mapRange (A.C n) _ _ _ _ (semilinearMap (Int.castRingHom (ZMod r)))
     (map_zero _))
 rw [range_mapRange]; exact fun i => ZMod.intCast_surjective _

private lemma dvd_of_mod_eq_zero (r : ℕ) {x : (A.chain ℤ).M n}
    (e : changeCoeffs A (Int.castRingHom (ZMod r)) _ x = 0) :
   ∃ z : (A.chain ℤ).M n, (r : ℤ)•z = x := by
 have J (i : A.C n) := DFunLike.congr_fun (F := A.Ch (ZMod r) n) e i
 let f (x : ℤ) := (r : ℤ)*x
 let l := Finsupp.mapRange (α := A.C n) f (show f 0 = 0 from mul_zero _)
 have L : x ∈ Set.range l := by
   rw [show l = mapRange _ _ from rfl, range_mapRange]
   intro i
   obtain ⟨z, p⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp (show (((show A.Ch ℤ n from x) i : ℤ) : ZMod r) = 0 from J i); exact ⟨z, p.symm⟩
 obtain ⟨z, rfl⟩ := L; exact ⟨z, rfl⟩

private lemma int_smul_cancel (r : ℕ) (hr : 0 < r) {x y : (A.chain ℤ).M n}
    (h : (r : ℤ)•x = (r : ℤ)•y) :
    x = y :=
  Finsupp.ext (fun i => smul_right_injective _ (show (r : ℤ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hr)
      (show (r : ℤ)•(show A.Ch ℤ n from x) i = (r : ℤ)•(show A.Ch ℤ n from y)
        i from DFunLike.congr_fun (F := A.Ch ℤ n) h i))

lemma boundary_of_smul_boundary (r) (hr : 0 < r) (h : (A.chain (ZMod r)).ExactAt (n+1))
    {x : (A.chain ℤ).M n} (w : (A.chain ℤ).IsBoundary ((r : ℤ) • x)) :
    (A.chain ℤ).IsBoundary x := by
 obtain ⟨y, hy⟩ := w; let l := changeCoeffs A (Int.castRingHom (ZMod r)); obtain ⟨U, V⟩ := h (l _ y) ((IsCycle.iff_d_eq_zero _).mpr (by dsimp only [l]; rw [d_changeCoeffs, hy, map_smulₛₗ]; simp))
 obtain ⟨t, rfl⟩ := surjective_mod A r U; rw [d_changeCoeffs] at V
 obtain ⟨u, e⟩ := dvd_of_mod_eq_zero A r (x := y-(A.chain ℤ).d t) (by rw [map_sub, V, sub_self]); exact ⟨u, int_smul_cancel A r hr (by rw [← map_zsmul, e, map_sub, (A.chain ℤ).d_d, sub_zero, hy])⟩

private def rationalize (α : Type*) : (α→₀ℤ) →ₛₗ[Int.castRingHom ℚ] α→₀ℚ :=
  mapRange.linearMap (semilinearMap (Int.castRingHom ℚ))

private lemma rationalize_single {α : Type*} (a : α) (z : ℤ) :
    rationalize α (single a z) = single a (z : ℚ) :=
  mapRange_single (hf := (semilinearMap (Int.castRingHom ℚ)).map_zero)

-- Clear denominators by product, induct.
private lemma clear_denominators {α : Type*} (x : α→₀ℚ) :
    ∃ r : ℕ, 0 < r ∧ ∃ z, (r : ℚ)•x = rationalize α z := by
 classical
 induction x using Finsupp.induction with
 | zero => exact ⟨1,by norm_num,0,by simp⟩
 | single_add a b x ax bz ih =>
    obtain ⟨r, hr, z, e⟩ := ih
    have K : (b.den : ℚ)*b = (b.num : ℚ) := Rat.den_mul_eq_num b
    refine ⟨r*b.den, Nat.mul_pos hr b.den_pos, (r : ℤ)• single a b.num+(b.den : ℤ)•z, ?_⟩
    rw [map_add, map_smulₛₗ, map_smulₛₗ, rationalize_single, ← e, Nat.cast_mul, smul_add]
    congr 1
    · simp [smul_single, mul_assoc, K]
    rw [← mul_smul]; simp [mul_comm]

private lemma rationalize_injective : Injective (rationalize (A.C n)) :=
  mapRange_injective _ ((semilinearMap (Int.castRingHom ℚ)).map_zero) (Int.cast_injective (α := ℚ))

lemma exactAt_int (h : (A.chain ℚ).ExactAt n) (p : ∀ r, 0 < r → (A.chain (ZMod r)).ExactAt (n+1)) :
    (A.chain ℤ).ExactAt n := by
 intro x e; obtain ⟨y, hy⟩ := h _ (changeCoeffs_cycle A (Int.castRingHom ℚ) e); obtain ⟨r, hr, z, Z⟩ := clear_denominators y
 refine boundary_of_smul_boundary A r hr (p _ hr) ⟨z, ?_⟩; apply rationalize_injective A (n := n); change changeCoeffs A (Int.castRingHom ℚ) n _ = changeCoeffs A _ _ _; rw [map_smulₛₗ, ←d_changeCoeffs, ←hy]; rw [show changeCoeffs A (Int.castRingHom ℚ) (n+1) z = (r : ℚ)• y from Z.symm]; simp

end

end OAI.AlgebraicTopology.AugmentedSemisimplicialSet

/-!
## Chains of formal tuples and cones

Slot 0 again allowed for augmentation. Carry along into the singular chain complex by an
affine map once specified.
-/

namespace OAI.AlgebraicTopology.AugmentedSemisimplicialSet

noncomputable section

open LinearMap Function NatChainComplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} {n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module k W]

def deleteVertex {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → X) := x ∘ i.succAbove

@[implicit_reducible] def Tuple (X : Type v) : AugmentedSemisimplicialSet where
  C n := Fin n → X
  face := deleteVertex
  face_face i j x := funext fun t => congrArg x (Fin.succAbove_succAbove_succAbove_predAbove i j t)

namespace Tuple

abbrev tupleChains (k : Type u) [CommRing k] (X : Type v) := (Tuple X).chain k

abbrev tupleChain (x : Fin n → X) : (tupleChains k X).M n := generator x

abbrev extendLinear (f : (Fin n → X) → W) : (tupleChains k X).M n →ₗ[k] W := free f

@[simp] lemma extendLinear_tupleChain (f : (Fin n→X)→W) (x) :
    extendLinear (k := k) f (tupleChain x) = (f x : W) :=
  free_generator (A := Tuple X) (k := k) f x

lemma d_tupleChain (x : Fin (n+1) → X) :
    (tupleChains k X).d (tupleChain x)=∑ i : Fin (n+1), (-1 : k)^(i : ℕ)• tupleChain
      (deleteVertex i x) :=
  d_generator _

lemma ext_tupleChain {f g : (tupleChains k X).M n →ₗ[k] W} (h : ∀ x : Fin n→ X, f (tupleChain x) =
      g (tupleChain x)) :
    f = g :=
  ext_generator h

def push (f : X→ Y) : (tupleChains k X).Hom (tupleChains k Y) :=
  map (f := fun _ a => f ∘ a) (fun _ _ _ => rfl)

@[simp] lemma push_tupleChain (f : X→Y) (a : Fin n→ X) :
    (push (k := k) f).f (tupleChain a) = tupleChain (f ∘ a) :=
    extendLinear_tupleChain _ _

lemma push_comp (f : X→Y) (g : Y→ Z) (x : (tupleChains k X).M n) :
    (push g).f ((push f).f x) = (push (g ∘ f)).f x := by
  refine DFunLike.congr_fun (show (push g).f (n := n) ∘ₗ (push (k := k) f).f =
      (push (g ∘ f)).f from ?_) x
  apply ext_tupleChain; intro a; simp only [LinearMap.comp_apply, push_tupleChain]; rfl

def cone (p : X) : (tupleChains k X).M n →ₗ[k] (tupleChains k X).M (n+1) :=
  extendLinear (fun a => tupleChain (Fin.cons p a))

lemma cone_tupleChain (p : X) (a : Fin n → X) :
    cone p (tupleChain a) = (tupleChain (Fin.cons p a) : (tupleChains k X).M _) :=
  extendLinear_tupleChain _ _

lemma deleteVertex_zero (a : Fin n → X) (p) : deleteVertex 0 (Fin.cons p a) = a := by
  ext; simp [deleteVertex]

lemma deleteVertex_succ (i : Fin (n+1)) (a : Fin (n+1) → X) (p) :
    deleteVertex i.succ (Fin.cons p a) = Fin.cons p (deleteVertex i a) := by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [deleteVertex]

lemma d_cone_zero (p : X) (x : (tupleChains k X).M 0) : (tupleChains k X).d (cone p x) = x := by
 refine DFunLike.congr_fun (show (tupleChains k X).d ∘ₗ cone p =
     .id (M := (tupleChains k X).M 0) from ?_) x
 apply ext_tupleChain; intro a; change (tupleChains k X).d (cone p (tupleChain a)) = _; rw [cone_tupleChain, d_tupleChain]; simp [deleteVertex_zero]

lemma d_cone (p : X) (x : (tupleChains k X).M (n+1)) :
    (tupleChains k X).d (cone p x) = x-cone p ((tupleChains k X).d x) := by
 refine DFunLike.congr_fun (show (tupleChains k X).d ∘ₗ cone p = LinearMap.id
     (M := (tupleChains k X).M (n+1)) - (cone p) ∘ₗ (tupleChains k X).d from ?_) x
 apply ext_tupleChain; intro a; change (tupleChains k X).d (cone p (tupleChain a)) = tupleChain a-cone p ((tupleChains k X).d (tupleChain a)); rw [cone_tupleChain, d_tupleChain, Fin.sum_univ_succ, d_tupleChain, map_sum]; simp_rw [deleteVertex_succ, map_smul, cone_tupleChain]
 simp [deleteVertex_zero, pow_succ, sub_eq_add_neg]

lemma d_cone_of_cycle (p : X) {x : (tupleChains k X).M n} (hx : (tupleChains k X).IsCycle x) :
    (tupleChains k X).d (cone p x) = x := by
  cases n with
  | zero => exact d_cone_zero ..
  | succ n => rw [d_cone,(IsCycle.iff_d_eq_zero _).mp hx,map_zero,sub_zero]

lemma comp_cons (f : X→ Y) (x : Fin n→X) (p) : f ∘ Fin.cons p x = Fin.cons (f p) (f ∘ x) := by
  funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma push_cone (f : X → Y) (p : X) (x : (tupleChains k X).M n) :
    (push f).f (cone p x) = cone (f p) ((push f).f x) := by
  refine DFunLike.congr_fun (show (push f).f ∘ₗ cone p = cone (k := k) (f p) (n := n) ∘ₗ
      (push f).f from ?_) x
  apply ext_tupleChain; intro a; simp [cone_tupleChain, comp_cons]

end Tuple

end

end OAI.AlgebraicTopology.AugmentedSemisimplicialSet

/-! Given two chain maps `tupleChains`, suppose they agree in degree slot zero. Construct a
homotopy, natural with respect to couples of maps applied vertexwise when the vertex used to
fill is natural on input tuples. -/

namespace OAI.AlgebraicTopology.AugmentedSemisimplicialSet.Tuple

noncomputable section

open Function NatChainComplex
universe u v w w' v'
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w} {X' : Type v'} {Y' : Type w'} {n : ℕ}
variable (f g : (tupleChains k X).Hom (tupleChains k Y)) (s : ∀ n, (Fin (n+1) → X) → Y)

namespace ConeHomotopy

def operator : ∀ n, (tupleChains k X).M n →ₗ[k] (tupleChains k Y).M (n+1)
 | 0 => 0
 | n+1 => extendLinear fun a => cone (s n a) (f.f (tupleChain a) -g.f (tupleChain a) -operator n ((tupleChains k X).d (tupleChain a)))

lemma operator_tupleChain (a : Fin (n+1)→ X) : operator f g s (n+1) (tupleChain a) =
 cone (s n a) (f.f (tupleChain a)-g.f (tupleChain a)-operator f g s n ((tupleChains k X).d (tupleChain a))) := by rw [operator,extendLinear_tupleChain]

variable (P : f.f (n := 0) = g.f)
include P
lemma comm_zero (x : (tupleChains k X).M 0) :
    f.f x - g.f x = (tupleChains k Y).d (operator f g s 0 x) := by
  rw [P, sub_self, operator, LinearMap.zero_apply, map_zero]

lemma comm_succ (x : (tupleChains k X).M (n+1)) :
    f.f x-g.f x = (tupleChains k Y).d (operator f g s (n+1) x)+operator f g s n
      ((tupleChains k X).d x) := by
 induction n with
 | zero =>
   refine DFunLike.congr_fun (show f.f-g.f = (tupleChains k Y).d ∘ₗ operator f g s
       1+(operator f g s 0) ∘ₗ (tupleChains k X).d from ?_) x
   apply ext_tupleChain; intro a; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, operator_tupleChain]
   rw [d_cone_of_cycle, sub_add_cancel]; apply (IsCycle.iff_d_eq_zero _).2
   rw [map_sub, map_sub, f.comm, g.comm, comm_zero f g s P, sub_self]
 | succ n ih =>
   refine DFunLike.congr_fun (show f.f-g.f = (tupleChains k Y).d ∘ₗ operator f g s
       (n+1+1)+(operator f g s (n+1)) ∘ₗ (tupleChains k X).d from ?_) x
   apply ext_tupleChain; intro a; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
   rw [operator_tupleChain, d_cone_of_cycle, sub_add_cancel]; apply (IsCycle.iff_d_eq_zero _).2
   rw [map_sub, map_sub, f.comm, g.comm, ih, (tupleChains k X).d_d, map_zero, add_zero, sub_self]

def homotopy : Homotopy f g := ⟨operator f g s _, comm_zero f g s P, comm_succ f g s P⟩

omit P
variable (F G : (tupleChains k X').Hom (tupleChains k Y')) (t : ∀ n, (Fin (n+1)→ X') → Y')
 (p : X→ X') (q : Y→Y')

lemma naturality (W : ∀ n a, t n (p ∘ a) = q (s n a))
 (a : f.trans (push q) = (push p).trans F) (b : g.trans (push q) = (push p).trans G)
   (x : (tupleChains k X).M n) :
   (push q).f (operator f g s n x) = operator F G t n ((push p).f x) := by
 induction n with
 | zero => rw [operator,operator,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
 | succ n ih =>
   refine DFunLike.congr_fun (show (push q).f ∘ₗ operator f g s (n+1) = operator F G t (n+1) ∘ₗ
       (push p).f from ?_) x
   apply ext_tupleChain; intro d
   rw [LinearMap.comp_apply, LinearMap.comp_apply, push_tupleChain, operator_tupleChain,
       operator_tupleChain, W, push_cone]
   apply congrArg; rw [map_sub, map_sub, ih]
   refine congrArg₂ (· - ·) (congrArg₂ (·-·) ?_ ?_) ?_
   · refine (show (push q).f (f.f (tupleChain d)) = F.f ((push p).f (tupleChain d)) from congrArg
         (fun L => Hom.f L (tupleChain d)) a).trans (congrArg _ (push_tupleChain ..))
   · refine (show (push q).f (g.f (tupleChain d)) = G.f ((push p).f (tupleChain d)) from congrArg
         (fun L => Hom.f L (tupleChain d)) b).trans (congrArg _ (push_tupleChain ..))
   rw [← push_tupleChain, (push p).comm]

end ConeHomotopy

end

end OAI.AlgebraicTopology.AugmentedSemisimplicialSet.Tuple
