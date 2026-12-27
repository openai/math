module
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.DualNumber

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

/-! Vector fields, absolute and along a map. Everything here is over k. -/

variable {k R S T : Type} [Field k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

def alongSpace (p : R →ₐ[k] S) : Submodule S (R →ₗ[k] S) where
  carrier := {d | ∀ x y, d (x * y) = p x * d y + p y * d x}
  zero_mem' _ _ := by simp
  add_mem' {d e} h g x y := by simp only [LinearMap.add_apply, h x y, g x y]; ring
  smul_mem' a d h x y := by simp only [LinearMap.smul_apply, h x y, smul_eq_mul]; ring

def Along (p : R →ₐ[k] S) := ↥(alongSpace p)

abbrev VF (k R : Type) [Field k] [CommRing R] [Algebra k R] := Along (AlgHom.id k R)

namespace Along

variable {p : R →ₐ[k] S}

instance : AddCommGroup (Along p) := inferInstanceAs (AddCommGroup (alongSpace p))
instance : Module S (Along p) := inferInstanceAs (Module S (alongSpace p))

def lin (d : Along p) : R →ₗ[k] S := d.1

instance : FunLike (Along p) R S :=
  ⟨fun d => d.lin, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩

instance : LinearMapClass (Along p) k R S where
  map_add d := map_add d.lin
  map_smulₛₗ d := map_smul d.lin

@[simp] lemma lin_apply (d : Along p) (x) : d.lin x = d x := rfl
@[simp] lemma zero_apply (x) : (0 : Along p) x = 0 := rfl
@[simp] lemma smul_apply (d : Along p) (s : S) (x) : (s • d) x = s * d x := rfl
@[simp] lemma add_apply (d e : Along p) (x) : (d + e) x = d x + e x := rfl
@[simp] lemma sub_apply (d e : Along p) (x) : (d - e) x = d x - e x := rfl

def eval (p : R →ₐ[k] S) (x : R) : Along p →ₗ[S] S where
  toFun d := d x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sum_apply {ι : Type*} (d : ι → Along p) (s : Finset ι) (x) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x :=
  map_sum (eval p x) _ _

lemma mul (d : Along p) (x y) : d (x * y) = p x * d y + p y * d x := d.2 ..

@[simp] lemma one (d : Along p) : d 1 = 0 := by
  simpa using d.mul 1 1

@[simp] lemma alg (d : Along p) (x : k) : d (algebraMap k R x) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma pow (d : Along p) (x : R) (n : ℕ) :
    d (x^(n+1)) = (n+1 : S) * p x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul,map_pow,ih,pow_succ,Nat.cast_succ]; ring

def pre (d : Along p) (r : T →ₐ[k] R) : Along (p.comp r) :=
  ⟨d.lin.comp r.toLinearMap,fun x y => by simp [mul]⟩

@[simp] lemma pre_apply (d : Along p) (r : T →ₐ[k] R) (x) : d.pre r x = d (r x) := rfl

def post (d : Along p) (s : S →ₐ[k] T) : Along (s.comp p) :=
  ⟨s.toLinearMap.comp d.lin,fun x y => by simp [mul]⟩

@[simp] lemma post_apply (d : Along p) (s : S →ₐ[k] T) (x) : d.post s x = s (d x) := rfl

def cast {q : R →ₐ[k] S} (d : Along p) (h : p = q) : Along q :=
  ⟨d.lin, h ▸ d.2⟩

def dual (d : Along p) : R →ₐ[k] DualNumber S where
  toFun x := ⟨p x,d x⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul]; exact mul_comm ..
  commutes' _ := by ext <;> simp <;> rfl

def ofDual (u : R →ₐ[k] DualNumber S) (h : ∀ x, (u x).fst = p x) : Along p :=
  ⟨{ toFun := fun x => (u x).snd
     map_add' := by simp
     map_smul' := by simp }, fun x y => by simp [h]; exact mul_comm ..⟩

def diff (q : R →ₐ[k] S) (h : ∀ x y, (p x - q x) * (p y - q y) = 0) : Along p :=
  ⟨p.toLinearMap - q.toLinearMap, fun x y => by simp; linear_combination -(h x y)⟩

@[simp] lemma diff_apply (q : R →ₐ[k] S) (h) (x) :
    diff (p:=p) q h x = p x - q x := rfl

def minus (d : Along p) (h : ∀ x y, d x * d y = 0) : R →ₐ[k] S where
  toFun x := p x - d x
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by rw [map_add,map_add]; ring
  map_mul' x y := by rw [map_mul,mul]; linear_combination -(h x y)
  commutes' _ := by simp

@[simp] lemma minus_apply (d : Along p) (h) (x) : d.minus h x = p x - d x := rfl

lemma desc {u : R →ₐ[k] S} (hu : Function.Surjective u) {v : S →ₐ[k] T}
    (d : Along (v.comp u)) (h : ∀ x, u x = 0 → d x = 0) :
    ∃ e : Along v, ∀ x, e (u x) = d x := by

  let w := u.liftOfSurjective hu d.dual (fun x hx => by
    change u x = 0 at hx
    change (⟨v (u x), d x⟩ : DualNumber T) = 0
    rw [h x hx,hx,map_zero]
    rfl)
  have hw (x) : w (u x) = d.dual x := AlgHom.liftOfSurjective_apply ..
  refine ⟨ofDual w ?_, fun x => congrArg TrivSqZeroExt.snd (hw x)⟩
  intro x
  obtain ⟨x,rfl⟩ := hu x
  rw [hw]; rfl

end Along

/-! In the essentially smooth case, a finite tuple of vector fields and
functions reconstruct any derivation along an algebra map. -/

open KaehlerDifferential

structure Table (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  I : Type
  [fin : Fintype I]
  vf : I → VF k R
  f : I → R
  repr {S : Type} [CommRing S] [Algebra k S] {p : R →ₐ[k] S} (d : Along p) (x : R) :
    (∑ i, d (f i) * p (vf i x)) = d x

attribute [instance] Table.fin

namespace Table

private lemma along_repr {I : Type} [Fintype I] {p : R →ₐ[k] S} (d : Along p) (x : R)
    (a f : I → R) (e : (∑ i, a i • D k R (f i)) = D k R x) :
    (∑ i, d (f i) * p (a i)) = d x := by
  let := p.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ => (p.commutes _).symm
  let δ : Derivation k R S := ⟨d.lin,d.one,d.mul⟩
  have h := congrArg δ.liftKaehlerDifferential e
  simp only [map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D] at h
  exact (Finset.sum_congr rfl (fun i _ => mul_comm ..)).trans h

def fromFunctional (u : Ω[R⁄k] →ₗ[R] R) : VF k R :=
  ⟨(u.restrictScalars k).comp (D k R).toLinearMap,fun x y => by
    change u (D k R (x*y)) = _
    rw [Derivation.leibniz,map_add,map_smul,map_smul]
    rfl⟩

lemma nonempty [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R] :
    Nonempty (Table k R) := by
  have fg := (span_range_derivation k R).symm ▸ (Module.Finite.fg_top (R:=R) (M:=Ω[R⁄k]))
  obtain ⟨s,h,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose f hf using fun i : s => h i.property
  have surj : Function.Surjective (Fintype.linearCombination R (fun i => D k R (f i))) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,funext hf]
    rw [Subtype.range_val, ← e,span_range_derivation]
  obtain ⟨u,hu⟩ := Module.projective_lifting_property _ LinearMap.id surj
  refine ⟨⟨s,fun i => fromFunctional ((LinearMap.proj i).comp u),f,?_⟩⟩
  intro _ _ _ _ d x
  have e := LinearMap.congr_fun hu (D k R x)
  rw [LinearMap.comp_apply,Fintype.linearCombination_apply] at e
  exact along_repr d x (u (D k R x)) f e

lemma generate (t : Table k R) {p : R →ₐ[k] S} (d : Along p) :
    (∑ i, d (t.f i) • (show Along p from (t.vf i).post p)) = d := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [Along.sum_apply]
  exact t.repr d x

end Table

variable {I : Ideal R}

section

variable [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R]

lemma Along.lift {u : S →ₐ[k] T} (hu : Function.Surjective u) (p : R →ₐ[k] S)
    (d : Along (u.comp p)) : ∃ e : Along p, ∀ x, u (e x) = d x := by
  obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
  choose a ha using fun i => hu (d (t.f i))
  refine ⟨∑ i, a i • (show Along p from (t.vf i).post p),fun x => ?_⟩
  rw [sum_apply,map_sum]
  refine Eq.trans ?_ (t.repr d x)
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply,map_mul,ha]; rfl

end

/-- Euler field along a center. -/
structure Euler (I : Ideal R) (d : VF k R) : Prop where
  mem (x : R) : d x ∈ I
  eqn ⦃x : R⦄ (hx : x ∈ I) : x - d x ∈ I^2

def Clean (k : Type) [Field k] [Algebra k R] (I : Ideal R) : Prop :=
  ∃ d : VF k R, Euler I d

abbrev ker (p : R →ₐ[k] S) := RingHom.ker p.toRingHom

lemma clean_ker_iff [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R]
    {p : R →ₐ[k] S} (hp : Function.Surjective p) :
    Clean k (ker p) ↔ Algebra.FormallySmooth k S := by
  let q := Ideal.Quotient.mkₐ k ((ker p)^2)
  let r := p.kerSquareLift
  have h (x) : r (q x) = p x := rfl
  have zero (x y) (hx : r x = 0) (hy : r y = 0) : x * y = 0 := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ y
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul hx hy)
  rw [Algebra.FormallySmooth.iff_split_surjection p hp]
  constructor
  · rintro ⟨d,e⟩
    let f := (d.post q).minus (fun x y => zero _ _ (e.mem x) (e.mem y))
    have sub : ker p ≤ ker f := by
      intro x hx
      change q x - q (d x) = 0
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (e.eqn hx)
    refine ⟨p.liftOfSurjective hp f sub, AlgHom.ext fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hp y
    rw [AlgHom.comp_apply,AlgHom.liftOfSurjective_apply]
    change r (q x - q (d x)) = p x
    rw [map_sub,h,h,show p (d x) = 0 from e.mem x,sub_zero]
  · rintro ⟨g,e⟩
    have ker (x) : r (q x - g (p x)) = 0 := by
      rw [map_sub,h,sub_eq_zero]
      exact (AlgHom.congr_fun e (p x)).symm
    obtain ⟨d,hd⟩ := Along.lift (u:=q) (Ideal.Quotient.mkₐ_surjective _ _) (AlgHom.id k R)
      (Along.diff (g.comp p) (fun x y => zero _ _ (ker x) (ker y)))
    change ∀ x, q (d x) = q x - g (p x) at hd
    refine ⟨d,⟨fun x => ?_, fun x hx => ?_⟩⟩
    · exact show p (d x) = 0 by rw [← h,hd,ker]
    · change p x = 0 at hx
      have : q (x - d x) = 0 := by rw [map_sub,hd,hx,map_zero,sub_zero,sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp this

namespace Euler

variable {d : VF k R}

/-- Checking Euler on any generating set suffices. -/
lemma of_span (t : Set R) (e : Ideal.span t = I) (mem : ∀ x, d x ∈ I)
    (eqn : ∀ x ∈ t, x - d x ∈ I^2) : Euler I d := by
  refine ⟨mem,fun x hx => ?_⟩
  subst I
  induction hx using Submodule.span_induction with
  | mem => exact eqn _ ‹_›
  | zero => simp
  | add _ _ _ _ h g => rw [map_add, add_sub_add_comm]; exact add_mem h g
  | smul a x hx h =>
    rw [smul_eq_mul,d.mul, AlgHom.id_apply, AlgHom.id_apply, ← sub_sub,← mul_sub]
    exact sub_mem (Ideal.mul_mem_left _ _ h) (by rw [sq]; exact Ideal.mul_mem_mul hx (mem a))

lemma pow (h : Euler I d) (n : ℕ) {x} (hx : x ∈ I^n) :
    n * x - d x ∈ I^(n+1) := by
  induction n generalizing x with
  | zero => simpa using h.mem x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on hx (fun x hx y hy => ?_) (fun x y a b => ?_)
    · rw [smul_eq_mul,d.mul,AlgHom.id_apply,AlgHom.id_apply,Nat.cast_succ,
          show (↑n + 1) * (x * y) - (x * d y + y * d x) =
            (↑n * x - d x) * y + x * (y - d y) by ring]
      apply add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hx) hy
      · rw [show n+1+1 = n+2 from rfl,pow_add]
        exact Ideal.mul_mem_mul hx (h.eqn hy)
    · rw [mul_add,map_add,add_sub_add_comm]
      exact add_mem a b

end Euler

lemma VF.low (d : VF k R) {n : ℕ} {x} (hx : x ∈ I^(n+1)) : d x ∈ I^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on hx (fun x hx y hy => ?_) (fun x y a b => ?_)
    · rw [smul_eq_mul,d.mul,AlgHom.id_apply,AlgHom.id_apply]
      refine add_mem ?_ (Ideal.mul_mem_right _ _ hy)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx (ih hy)
    · rw [map_add]; exact add_mem a b

lemma Clean.high [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R] [CharZero k]
    (h : Clean k I) {n : ℕ} {x : R} (hx : x ∈ I) (hd : ∀ d : VF k R, d x ∈ I^n) :
    x ∈ I^(n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have h' := ih (fun d => Ideal.pow_le_pow_right (Nat.le_succ _) (hd d))
    obtain ⟨e,he⟩ := h
    have hz : ((n+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply (Submodule.smul_mem_iff _ hz).mp
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,
      ← sub_add_cancel (((n+1 : ℕ) : R) * x) (e x)]
    refine add_mem (he.pow _ h') ?_
    obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
    rw [← t.repr e x,pow_succ']
    exact sum_mem fun i _ => Ideal.mul_mem_mul (he.mem _) (hd (t.vf i))

/-- Coefficient lemma: high order follows from high order on a hypersurface
and high order of a transverse derivative (even allowing a zeroth order correction).
Just raise the exponent in `f ∈ (h^j) + I^(n+1)` one step at a time. -/
lemma high_of_derivative [CharZero k] (d : VF k R) {h : R} (hh : h ∈ I) (u : IsUnit (d h))
    {n : ℕ} {f a : R}
    (hf : f ∈ Ideal.span {h} ⊔ I^(n+1))
    (hd : d f - a * f ∈ I^n) : f ∈ I^(n+1) := by
  suffices ∀ j : ℕ, f ∈ Ideal.span {h^(j+1)} ⊔ I^(n+1) by
    have le : Ideal.span {h^(n+1)} ≤ I^(n+1) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hh _))
    simpa [sup_eq_right.mpr le] using this n
  intro j
  induction j with
  | zero => simpa
  | succ j ih =>
    let J := Ideal.span {h^(j+1+1)} ⊔ I^(n+1)
    have hJ : h^(j+1+1) ∈ J :=
      Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have eJ : I^(n+1) ≤ J := le_sup_right
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp ih
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have un : IsUnit (j+1 : R) := by
      simpa using ((Nat.cast_ne_zero (R:=k)).mpr (Nat.succ_ne_zero j)).isUnit.map (algebraMap k R)
    apply (J.unit_mul_mem_iff_mem (un.mul u)).mp
    rw [show (j+1 : R) * d h * f =
      h * (d f - a * f) + h^(j+1+1) * (a * b - d b) - h * d y +
      ((j+1 : R) * d h + h * a) * y by
      rw [← hxy,map_add,d.mul,d.pow]
      simp only [AlgHom.id_apply]
      ring]
    have inc {z} (hz : z ∈ I^n) : h * z ∈ J :=
      eJ (by rw [pow_succ']; exact Ideal.mul_mem_mul hh hz)
    exact add_mem (sub_mem (add_mem (inc hd) (Ideal.mul_mem_right _ _ hJ)) (inc (d.low hy)))
      (Ideal.mul_mem_left _ _ (eJ hy))

def delta (k : Type) [Field k] [Algebra k R] (I : Ideal R) : Ideal R :=
  I ⊔ Ideal.span {y | ∃ d : VF k R, ∃ x ∈ I, d x = y}

lemma le_delta : I ≤ delta k I := le_sup_left

lemma delta_mem (d : VF k R) {x} (h : x ∈ I) : d x ∈ delta k I :=
  Submodule.mem_sup_right (Ideal.subset_span ⟨d,x,h,rfl⟩)

lemma delta_le {J : Ideal R} (h : I ≤ J) (hd : ∀ d : VF k R, ∀ x ∈ I, d x ∈ J) :
    delta k I ≤ J :=
  sup_le h (Ideal.span_le.mpr (by rintro _ ⟨d,x,hx,rfl⟩; exact hd d x hx))

lemma delta_mono : Monotone (delta (R:=R) k) :=
  fun _ _ h => delta_le (h.trans le_delta) (fun d _ hx => delta_mem d (h hx))

lemma delta_span_le {J : Ideal R} {t : Set R}
    (h : ∀ x ∈ t, x ∈ J) (hd : ∀ d : VF k R, ∀ x ∈ t, d x ∈ J) :
    delta k (Ideal.span t) ≤ J := by
  have a : Ideal.span t ≤ J := Ideal.span_le.mpr h
  refine delta_le a fun d x hx => ?_
  induction hx using Submodule.span_induction with
  | mem => exact hd d _ ‹_›
  | zero => simp
  | add => rw [map_add]; exact add_mem ‹_› ‹_›
  | smul b x hx e =>
    rw [smul_eq_mul,d.mul]
    exact add_mem (Ideal.mul_mem_left _ _ e) (Ideal.mul_mem_right _ _ (a hx))

lemma delta_low {J : Ideal R} {n : ℕ} (h : J ≤ I^(n+1)) :
    delta k J ≤ I^n :=
  delta_le (h.trans (Ideal.pow_le_pow_right (Nat.le_succ _))) fun d _ hx => d.low (h hx)

lemma Clean.delta_high [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R] [CharZero k]
    (h : Clean k I) {J : Ideal R} {n : ℕ} (hn : 0 < n) :
    delta k J ≤ I^n ↔ J ≤ I^(n+1) :=
  ⟨fun g _ hx => h.high (Ideal.pow_le_self hn.ne' (g (le_delta hx))) (fun d => g (delta_mem d hx)),
    delta_low⟩

lemma delta_map_le [Algebra.FormallySmooth k R] [Algebra.EssFiniteType k R]
    (p : R →ₐ[k] S) :
    delta k (I.map p) ≤ (delta k I).map p := by
  obtain ⟨t⟩ : Nonempty (Table k R) := Table.nonempty
  apply delta_span_le
  · rintro _ ⟨x,hx,rfl⟩; exact Ideal.mem_map_of_mem _ (le_delta hx)
  · rintro d _ ⟨x,hx,rfl⟩
    rw [show d (p x) = _ from (t.repr (d.pre p) x).symm]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem p (delta_mem _ hx))

lemma map_delta_le (p : R →ₐ[k] S)
    (h : ∀ d : VF k R, ∃ e : VF k S, ∀ x, p (d x) = e (p x)) :
    (delta k I).map p ≤ delta k (I.map p) := by
  rw [Ideal.map_le_iff_le_comap]
  refine delta_le (Ideal.map_le_iff_le_comap.mp le_delta) fun d x hx => ?_
  obtain ⟨e,he⟩ := h d
  rw [Ideal.mem_comap,he]
  exact delta_mem _ (Ideal.mem_map_of_mem _ hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
