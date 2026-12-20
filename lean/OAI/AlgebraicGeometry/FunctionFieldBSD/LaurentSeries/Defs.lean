module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The base Laurent ring and two boundary maps

The labels for ends of the multiplicative group are Bool
(false = zero, true = infinity). Geometric rings use
extension of scalars on constants, even at boundary where
we thus get the maximal unramified extension and not its completion.

Use abbreviation G,L over prime fields, Gg,Lg geometric; k = algebraic closure.
Prefixes:
* c : extension from arithmetic to geometric
* a : arithmetic Frobenius (coefficients)
* φ : geometric Frobenius (coefficients)
* ι : global→local.

-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev G (p : ℕ) := LaurentPolynomial (ZMod p)
abbrev L (p : ℕ) := LaurentSeries (ZMod p)

def sgn : Bool → ℤ
  | false => 1
  | true => -1

def Gmap (f : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom _ f

def Lmap (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun := fun a => a.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

def endMonomial (v : Bool) : Multiplicative ℤ →* LaurentSeries R where
  toFun n := HahnSeries.single (sgn v * n.toAdd) 1
  map_one' := by rw [toAdd_one, mul_zero]; rfl
  map_mul' x y := by rw [HahnSeries.single_mul_single, one_mul, toAdd_mul, mul_add]

def ι (v : Bool) : LaurentPolynomial R →+* LaurentSeries R :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C (endMonomial v) (fun _ _ => Commute.all ..)

lemma coeff_Gmap (f : R →+* S) (a : LaurentPolynomial R) (i : ℤ) :
    (Gmap f a).coeff i = f (a.coeff i) := rfl

lemma coeff_Lmap (f : R →+* S) (a : LaurentSeries R) (i : ℤ) :
    (Lmap f a).coeff i = f (a.coeff i) := rfl

lemma ι_single (v : Bool) (i : ℤ) (a : R) :
    ι v (AddMonoidAlgebra.single i a) = HahnSeries.single (sgn v * i) a := by
  rw [ι, AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.single 0 a * HahnSeries.single (sgn v * i) 1 = _
  rw [HahnSeries.single_mul_single, zero_add, mul_one]

lemma sgntwist (v : Bool) (i : ℤ) : sgn v * (sgn v * i) = i := by
  cases v <;> simp [sgn]

lemma sgn_eq (v : Bool) (i j : ℤ) : sgn v * i = j ↔ i = sgn v * j :=
  ⟨fun h => by rw [← h, sgntwist], fun h => by rw [h, sgntwist]⟩

lemma coeff_ι (v : Bool) (a : LaurentPolynomial R) (i : ℤ) :
    (ι v a).coeff i = a.coeff (sgn v * i) := by
  induction a using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, HahnSeries.coeff_add, hx, hy]; rfl
  | C_mul_T n r =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, ι_single,
      HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [(show i = sgn v * n ↔ n = sgn v * i from eq_comm.trans (sgn_eq ..))]

def Gequiv (f : R ≃+* S) : LaurentPolynomial R ≃+* LaurentPolynomial S :=
  RingEquiv.ofRingHom (Gmap f) (Gmap f.symm)
    (by apply RingHom.ext; intro x; ext; simp [coeff_Gmap]) (by apply RingHom.ext; intro x; ext; simp [coeff_Gmap])

def Lequiv (f : R ≃+* S) : LaurentSeries R ≃+* LaurentSeries S :=
  RingEquiv.ofRingHom (Lmap f) (Lmap f.symm)
    (by ext x i; simp [coeff_Lmap]) (by ext x i; simp [coeff_Lmap])

lemma coeff_Gequiv (f : R ≃+* S) (x : LaurentPolynomial R) (i : ℤ) :
    (Gequiv f x).coeff i = f (x.coeff i) := rfl

lemma coeff_Lequiv (f : R ≃+* S) (x : LaurentSeries R) (i : ℤ) :
    (Lequiv f x).coeff i = f (x.coeff i) := rfl

lemma Lmap_ι (f : R →+* S) (v : Bool) (a : LaurentPolynomial R) :
    Lmap f (ι v a) = ι v (Gmap f a) := by
  ext; simp only [coeff_Lmap, coeff_ι, coeff_Gmap]

lemma Lequiv_ι (f : R ≃+* S) (v : Bool) (a : LaurentPolynomial R) :
    Lequiv f (ι v a) = ι v (Gequiv f a) := Lmap_ι _ _ _

def Returns {X : Type*} (f : X → X) (x : X) := ∃ n : ℕ, 0 < n ∧ f^[n] x = x

theorem Returns.map {X Y : Type*} {f : X → X} {g : Y → Y} {x : X} (h : Returns f x)
    (i : X → Y) (hi : Function.Semiconj i f g) : Returns g (i x) := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn, by rw [← hi.iterate_right n x,e]⟩

theorem Returns.both {X : Type*} {f : X → X} {x y : X} (h : Returns f x) (h' : Returns f y) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ f^[n] y = y := by
  obtain ⟨n,hn,ex⟩ := h
  obtain ⟨m,hm,ey⟩ := h'
  refine ⟨n*m,by positivity,?_,?_⟩
  · rw [Function.iterate_mul]; exact Function.iterate_fixed ex m
  · rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed ey n

def returnSubring (f : R ≃+* R) : Subring R where
  carrier := {x | Returns f x}
  zero_mem' := ⟨1, Nat.zero_lt_one, by simp⟩
  one_mem' := ⟨1, Nat.zero_lt_one, by simp⟩
  add_mem' h h' := by
    obtain ⟨n,hn,e,e'⟩ := Returns.both h h'
    exact ⟨n,hn, by rw [iterate_map_add,e,e']⟩
  mul_mem' h h' := by
    obtain ⟨n,hn,e,e'⟩ := Returns.both h h'
    exact ⟨n,hn, by rw [iterate_map_mul,e,e']⟩
  neg_mem' h := Returns.map h _ (fun x => (map_neg f x).symm)

def returnSubfield {F : Type*} [Field F] (f : F ≃+* F) : Subfield F where
  toSubring := returnSubring f
  inv_mem' _ h := Returns.map h _ (fun x => (map_inv₀ f x).symm)

def returnEquiv (f : R ≃+* R) : returnSubring f ≃+* returnSubring f where
  toFun x := ⟨f x, Returns.map x.property f (fun _ => rfl)⟩
  invFun x := ⟨f.symm x, Returns.map x.property f.symm (fun x => by simp)⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)
  map_add' _ _ := Subtype.ext (map_add f _ _)

variable (p : ℕ) [Fact p.Prime]
abbrev k := AlgebraicClosure (ZMod p)
abbrev Gg := LaurentPolynomial (k p)

def ak : k p ≃+* k p := frobeniusEquiv _ p
def aG : Gg p ≃+* Gg p := Gequiv (ak p)

def lg : Subfield (LaurentSeries (k p)) := returnSubfield (Lequiv (ak p))
abbrev Lg := (lg p : Type)

def aL : Lg p ≃+* Lg p := returnEquiv (Lequiv (ak p))

private lemma returns_of_fin {X : Type*} [Finite X] {f : X → X}
    (hf : Function.Injective f) (x : X) : Returns f x := by
  obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => f^[n] x)
  wlog lt : a < b generalizing a b
  · exact this b a h.symm e.symm (by omega)
  refine ⟨b-a,by omega,(hf.iterate a) ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
  exact e.symm

open IntermediateField in
lemma returns_k (x : k p) : Returns (ak p) x := by
  let E := (ZMod p)⟮x⟯
  let y : E := ⟨x, mem_adjoin_simple_self _ _⟩
  have : FiniteDimensional (ZMod p) E :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite (ZMod p)
  exact Returns.map (g := ak p)
    (returns_of_fin (frobenius E p).injective y) E.val (fun z => map_pow _ _ _)

lemma returns_Gg (x : Gg p) : Returns (aG p) x := by
  change x ∈ returnSubring (aG p)
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => exact add_mem hx hy
  | C_mul_T i a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    refine Returns.map (returns_k _ _) (AddMonoidAlgebra.single i) ?_
    intro b
    exact (AddMonoidAlgebra.mapRingHom_single (ak p).toRingHom _ _).symm

variable {p} in
def ιg (v : Bool) : Gg p →+* Lg p :=
  (ι v).codRestrict (lg p) (fun x =>
    (returns_Gg p x).map (ι v) (fun _ => (Lequiv_ι (ak p) _ _).symm))

def ck : ZMod p →+* k p := algebraMap _ _

def cG : G p →+* Gg p := Gmap (ck p)

lemma ak_ck (x : ZMod p) : ak p (ck p x) = ck p x := by
  exact RingHom.congr_fun (Subsingleton.elim ((ak p).toRingHom.comp (ck p)) _) x

def cL : L p →+* Lg p :=
  (Lmap (ck p)).codRestrict (lg p) (by
    intro x
    exact ⟨1,Nat.zero_lt_one, by
      rw [Function.iterate_one]
      ext; rw [coeff_Lequiv, coeff_Lmap, ak_ck]⟩)

/-- Geometric Frobenius. -/
def φk := (ak p).symm
def φG := (aG p).symm
def φL := (aL p).symm

def CLg : k p →+* Lg p := (ιg false).comp LaurentPolynomial.C

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
