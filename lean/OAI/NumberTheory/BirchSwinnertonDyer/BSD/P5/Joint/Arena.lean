module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Overlap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv

/-! Shared rational arena. Mixed traces and ordinary model for the projected spectral pieces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Delta P4 P4.Invariant Basket
open scoped TensorProduct

attribute [-simp] End.one_def End.mul_def

variable {Y : Primary} {p : Nat.Primes} {s : Setting}
variable {N : Mask} {J : Type*} [Ring J]

section

open Common.Hodge Polynomial

abbrev Period (Y : Primary) (p : Nat.Primes) := Cris (base p) (Y.obj.localRep p).V
abbrev Ops (Y : Primary) (p : Nat.Primes) := Module.End ℚ_[p] (Period Y p)

abbrev phi (Y : Primary) (p : Nat.Primes) : Ops Y p := Cris.phi _ _

def ro (Y : Primary) (p : Nat.Primes) : End Y.obj →+* Ops Y p where
  toFun f := Cris.map (base p) (f.coeHom.localV p)
  map_one' := by rw [End.coeHom_one, Coeff.id_localV]; exact D.map_id ..
  map_mul' f g := by rw [End.coeHom_mul, Coeff.comp_localV]; exact D.map_comp ..
  map_zero' := by rw [End.coeHom_zero, Coeff.zero_localV]; exact D.map_zero ..
  map_add' f g := by
    rw [End.coeHom_add, Coeff.Hom.localV, Coeff.add_atPrimeV]
    exact D.map_add ..

lemma ro_phi (p : Nat.Primes) (f : End Y.obj) :
    Commute (ro Y p f) (phi Y p) :=
  LinearMap.ext fun x => (Cris.phi_map _ _ x).symm

/-- Polynomial mask obtained rationally from a period annihilator. -/
def Mask.Fits (N : Mask) (Y : Primary) (p : Nat.Primes) : Prop :=
  ∃ P : ℚ[X], N.P = P.map (algebraMap ℚ ℂ) ∧
    aeval (phi Y p) (P.map (algebraMap ℚ ℚ_[p])) = 0

lemma Mask.exists_fits {P : ℚ[X]} (hp : P ≠ 0)
    (h : aeval (phi Y p) (P.map (algebraMap ℚ ℚ_[p])) = 0) :
    ∃ N : Mask, N.Fits Y p ∧ (P.Separable → N.P.Separable) := by
  rw [aeval_map_algebraMap] at h
  have e : IsLeftRegular (phi Y p) := fun _ _ h =>
    LinearMap.ext fun x => (Cris.phiEquiv _ _).injective (LinearMap.congr_fun h x)
  obtain ⟨Q,hd,hz,hq⟩ := Mask.strip e hp h
  have hz' : (Q.map (algebraMap ℚ ℂ)).eval 0 ≠ 0 := by
    rw [← map_zero (algebraMap ℚ ℂ), eval_map_apply,map_zero]
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hz
  exact ⟨⟨_,hz'⟩, ⟨Q,rfl,by rw [aeval_map_algebraMap, hq]⟩,
    fun h => (h.of_dvd hd).map⟩

end

variable {I : Type} [Fintype I] [DecidableEq I]

open Common

namespace Stock
section
variable (p) (r : J →+* End Y.obj)

def entry (a : J) (n : ℕ) := ro Y p (r a) * phi Y p ^ n

def entries : Submonoid (Ops Y p) where
  carrier := {x | ∃ a n, entry p r a n = x}
  one_mem' := ⟨1,0,by simp [entry]⟩
  mul_mem' := by
    rintro _ _ ⟨a,m,rfl⟩ ⟨b,n,rfl⟩
    exact ⟨a*b,m+n,by
      rw [entry,map_mul,map_mul,pow_add,((ro_phi p (r b)).pow_right m).mul_mul_mul_comm]
      rfl⟩

/-- Rational algebra of joint operations on periods. -/
def stock := Algebra.adjoin ℚ (entries p r : Set (Ops Y p))

abbrev Arena : Type := stock p r

def F : Arena p r := ⟨phi Y p,Algebra.subset_adjoin ⟨1,1,by simp [entry]⟩⟩

def lit : J →+* Arena p r :=
  ((ro Y p).comp r).codRestrict _ (fun a =>
    Algebra.subset_adjoin ⟨a,0,by simp [entry]⟩)

lemma comm (a) : Commute (lit p r a) (F p r) :=
  Subtype.ext (ro_phi p (r a))

variable {p r}

lemma elim {P : Arena p r → Prop} (gen : ∀ a (n : ℕ), P (lit p r a * F p r ^ n))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (q : ℚ) x, P x → P (q • x)) (x) : P x := by
  obtain ⟨x,h⟩ := x
  have e : (stock p r).toSubmodule = Submodule.span ℚ ↑(entries p r) := by
    rw [stock,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  exact Submodule.span_induction
    (p := fun x h => P ⟨x,e.ge h⟩)
    (by rintro _ ⟨a,n,rfl⟩; exact gen a n) zero
    (fun _ _ _ _ => add _ _) (fun q _ _ => smul q _) (e.le h)

variable {D : Type*} [Ring D]

lemma ext [Algebra ℚ D] (f g : Arena p r →ₐ[ℚ] D)
    (h : f (F p r) = g (F p r)) (k : ∀ a, f (lit p r a) = g (lit p r a)) (x) :
    f x = g x := by
  induction x using elim with
  | gen => rw [map_mul,map_mul,map_pow,map_pow,h,k]
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j]
  | smul _ _ i => rw [map_smul,map_smul,i]

/-! ### Projected spectral piece expressions -/

variable [Algebra ℂ D] (f : Arena p r →+* D)

open Polynomial in
lemma kills (h : N.Fits Y p) : N.Kills (f (F p r)) := by
  let := Algebra.compHom D (algebraMap ℚ ℂ)
  obtain ⟨P,e,h⟩ := h
  rw [Mask.Kills,e,aeval_map_algebraMap]
  change aeval (f.toRatAlgHom _) P = 0
  have e' : aeval (F p r) P = 0 := by
    rw [aeval_map_algebraMap] at h
    apply (show Function.Injective (stock p r).val from Subtype.val_injective)
    rw [← aeval_algHom_apply,map_zero]
    exact h
  rw [aeval_algHom_apply,e',map_zero]

def coeff := liftCoeff (f.comp (lit p r))

lemma coeff_tmul (z : ℂ) (a) :
    coeff f (z ⊗ₜ a) = z • f (lit p r a) := liftCoeff_tmul ..

lemma coeff_comm (b) : Commute (coeff f b) (f (F p r)) := by
  induction b with
  | tmul z a => rw [coeff_tmul]; exact ((comm p r a).map f).smul_left z
  | add _ _ ih ih' => rw [map_add]; exact ih.add_left ih'

def mark (b) (j : N.roots) := coeff f b * N.e (f (F p r)) j

lemma mark_idem (h : N.Fits Y p) {b} (hb : IsIdempotentElem b) (j : N.roots) :
    IsIdempotentElem (mark f b j) :=
  (hb.map _).mul_of_commute (N.commute (coeff_comm ..) j) ((kills f h).idem j)

lemma natural {D' : Type*} [Ring D'] [Algebra ℂ D']
    (g : Arena p r →+* D') (k : D →ₐ[ℂ] D') (h : ∀ x, k (f x) = g x) (b) (j : N.roots) :
    k (mark f b j) = mark g b j := by
  rw [mark,mark,map_mul,← Mask.e_map,h]
  congr 1
  induction b with
  | tmul => rw [coeff_tmul,map_smul,h,coeff_tmul]
  | add _ _ i j => rw [map_add,map_add,i,j,map_add]

/-! ### Matrix model -/

variable (r)
variable (g : Module.Basis I ℚ_[p] (Period Y p))

def table : Arena p r →ₐ[ℚ] Mat I ℚ_[p] :=
  (LinearMap.toMatrixAlgEquiv g).toRingEquiv.toRingHom.toRatAlgHom.comp (stock p r).val

variable [Algebra ℚ_[p] ℂ]

abbrev card : Arena p r →+* Mat I ℂ := (proofprint (table r g)).toRingHom

lemma card_trace (x : Arena p r) :
    algebraMap ℚ_[p] ℂ (LinearMap.trace _ _ x.val) = (card r g x).trace := by
  rw [LinearMap.trace_eq_matrix_trace _ g, Matrix.trace, map_sum]
  rfl

lemma card_injective : Function.Injective (card r g) :=
  (Matrix.map_injective (algebraMap ℚ_[p] ℂ).injective).comp
    ((LinearMap.toMatrixAlgEquiv g).injective.comp Subtype.val_injective)

end
end Stock

open Stock

/-- Arithmetic criterion. Rational mixed traces for powers of Frobenius;
on the chosen coefficient projector the traces give the Euler power sums. -/
structure Tallies (Y : Primary) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    (r : J →+* End Y.obj) (b : ℂ ⊗[ℤ] J) (E : Euler Nat.Primes) : Prop where
  idem : IsIdempotentElem b
  monic : (E p).Monic
  mixed : ∃ t : ℕ → ℂ ⊗[ℤ] J →ₗ[ℂ] ℂ,
    (∀ n, E.tr p n = t n b) ∧
    (∀ n a, t n (1 ⊗ₜ a) = algebraMap ℚ_[p] ℂ
      (LinearMap.trace _ _ (ro Y p (r a) * phi Y p ^ n))) ∧
    (∀ n a, ∃ q : ℚ, t n (1 ⊗ₜ a) = q)

variable {E : Euler Nat.Primes} {b : ℂ ⊗[ℤ] J}

namespace Tallies
variable [Algebra ℚ_[p] ℂ] {r : J →+* End Y.obj}
variable (g : Module.Basis I ℚ_[p] (Period Y p))

private lemma trace (h : Tallies Y p r b E) (n) :
    E.tr p n = (coeff (card r g) b * card r g (F p r) ^ n).trace ∧
    ∀ a, (card r g (lit p r a * F p r ^ n)).trace ∈ (⊥ : Subalgebra ℚ ℂ) := by
  obtain ⟨t,tr,e,rat⟩ := h.mixed
  have r' (x) : t n (1 ⊗ₜ x) = (card r g (lit p r x * F p r ^ n)).trace :=
    (e n x).trans (card_trace r g (lit p r x * F p r ^ n))
  have a (x) := r' x
  simp only [map_mul,map_pow] at a
  constructor
  · rw [tr]
    clear tr h
    induction b with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_mul,Matrix.trace_add]
    | tmul z x =>
      rw [coeff_tmul,smul_mul_assoc,Matrix.trace_smul,← a,← map_smul]
      simp [TensorProduct.smul_tmul']
  · intro x
    obtain ⟨q,hq⟩ := rat n x
    rw [← r',hq]
    exact (⊥ : Subalgebra ℚ ℂ).algebraMap_mem q

lemma data (h : Tallies Y p r b E) :
    MatrixData (proofprint (table r g)) := by
  refine ⟨card_injective .., fun x => ?_⟩
  induction x using Stock.elim with
  | gen a n => exact (h.trace g n).2 a
  | zero => rw [map_zero,Matrix.trace_zero]; exact zero_mem _
  | add _ _ i j => rw [map_add,Matrix.trace_add]; exact add_mem i j
  | smul q _ i => rw [map_smul,Matrix.trace_smul]; exact Subalgebra.smul_mem _ i q

private lemma roots (h : Tallies Y p r b E) (t : N.Fits Y p) :
    (E p).roots = N.mult (fun i => (mark (card r g) b i).rank) :=
  (kills (card r g) t).traces (coeff_comm _ b) (h.idem.map _) (fun n => (h.trace g n).1)

lemma count (h : Tallies Y p r b E) (t : N.Fits Y p) (j : N.roots) :
    (E p).roots.count j.val = (mark (card r g) b j).rank := by
  rw [h.roots g t, Mask.count_mult, dite_eq_left j.prop]

/-- All the Euler roots are on the mask, with their given multiplicities. -/
lemma mult (h : Tallies Y p r b E) (t : N.Fits Y p) :
    (E p).roots = N.mult (fun i => (E p).roots.count i.val) := by
  let g := Module.finBasis ℚ_[p] (Period Y p)
  simp_rw [h.count g t]
  exact h.roots g t

/-- In the unprojected case use only the Frobenius algebra. -/
lemma minimal (h : Tallies Y p r 1 E) :
    Tallies Y p (r.comp (Int.castRingHom _)) 1 E := by
  obtain ⟨t,a,b,c⟩ := h.mixed
  let f := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (Int.castRingHom J).toIntAlgHom
  refine ⟨.one,h.monic,fun n => (t n).comp f.toLinearMap,?_,?_,?_⟩
  · intro n
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one,a]
  · intro n z
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Algebra.TensorProduct.map_tmul,map_one,b]
    rfl
  · intro n z
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Algebra.TensorProduct.map_tmul,map_one]
    exact c ..

end Tallies
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
