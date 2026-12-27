module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Idempotents
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Idempotents over an integral algebra in a geometric fiber

To get prescribed geometric cuts after étale localization, we
construct idempotents by evaluating lifted coprime factorizations.
Cf. Mathlib/RingTheory/Etale/QuasiFinite for a related argument
(separating primes in a fiber).

Key: each locus where a given b takes a given scalar value. Such
cuts suffice to lift *all* idempotents, since Boolean combinations
lift, and functions on the geometric fiber defined by tensor elements
have finite range.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Polynomial TensorProduct

variable {A B K R S : Type} [CommRing A] [CommRing B] [Field K] [CommRing R] [CommRing S]
  [Algebra A B] [Algebra A K] [Algebra A R] [Algebra A S]

namespace FiberCut

open UniversalCoprimeFactorizationRing in
theorem factor_aux {m n : ℕ} (p : MonicDegreeEq A (m+n))
    (q : MonicDegreeEq K m) (r : MonicDegreeEq K n)
    (mul : q.val * r.val = p.val.map (algebraMap A K)) (co : IsCoprime q.val r.val) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T), Algebra.Etale A T ∧
      ∃ (f : T →ₐ[A] K) (Q H : T[X]), Q * H = p.val.map (algebraMap A T) ∧
        IsCoprime Q H ∧ Q.map f = q.val := by
  let T := UniversalCoprimeFactorizationRing m n rfl p
  let idT := AlgHom.id A T
  obtain ⟨f,h⟩ := (homEquiv K m n rfl p).surjective ⟨(q,r),mul,co⟩
  let w := homEquiv T m n rfl p idT
  have e : q = w.val.1.map f :=
    (congrArg (fun s ↦ s.val.1) h.symm).trans (homEquiv_comp_fst T m n rfl p idT f)
  exact ⟨T, _, _, inferInstance, f, _, _, w.property.1, w.property.2, congrArg Subtype.val e.symm⟩

theorem factor_at (p : A[X]) (hp : p.Monic) (c : K) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T), Algebra.Etale A T ∧
      ∃ (f : T →ₐ[A] K) (Q H : T[X]), Q * H = p.map (algebraMap A T) ∧
        IsCoprime Q H ∧
        ∀ x, (p.map (algebraMap A K)).IsRoot x → ((Q.map f).IsRoot x ↔ x = c) := by
  let P := p.map (algebraMap A K)
  have hP : P.Monic := hp.map _
  let q := (X - C c) ^ P.rootMultiplicity c
  obtain ⟨r,m,hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP.ne_zero c
  have hq : q.Monic := (monic_X_sub_C _).pow _
  have rmon := hq.of_mul_monic_left (m ▸ hP)
  have d : p.natDegree = q.natDegree + r.natDegree :=
    (hp.natDegree_map (algebraMap A K)).symm.trans
      ((congrArg natDegree m).trans (hq.natDegree_mul rmon))
  obtain ⟨T,_,_,ht,f,Q,H,e,b,v⟩ := factor_aux (.mk p hp d) (.mk q hq rfl)
    (.mk r rmon rfl) m.symm
    (((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hr).pow_left)
  refine ⟨T,_,_,ht,f,Q,H,e,b,fun x hx ↦ ?_⟩
  change Q.map f = q at v
  rw [v]
  simp only [q, IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
  constructor
  · exact fun h ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  · rintro rfl
    rw [sub_self, zero_pow ((rootMultiplicity_pos hP.ne_zero).mpr hx).ne']

theorem mask {x y : R} (hxy : x * y = 0) (co : IsCoprime x y) :
    ∃ i, IsIdempotentElem i ∧ i*x = 0 ∧ x ∣ 1-i := by
  obtain ⟨a,b,m⟩ := co
  have z : b*y*x = 0 := by rw [mul_assoc, mul_comm y x, hxy, mul_zero]
  have w : b*y*(x*a) = 0 := by rw [← mul_assoc, z, zero_mul]
  have v : x*a = 1 - b*y := by rw [mul_comm]; exact eq_sub_iff_add_eq.mpr m
  rw [v, mul_sub, mul_one, sub_eq_zero] at w
  exact ⟨b*y, w.symm, z, a, v.symm⟩

theorem mask_detect {i x : R} (z : i*x = 0) (d : x ∣ 1-i) (φ : R →+* K) :
    φ i ≠ 0 ↔ φ x = 0 := by
  constructor
  · intro h
    simpa [h] using congrArg φ z
  · intro h j
    simpa [h,j] using map_dvd φ d

/-- Joint evaluation on a tensor element. -/
def read (f : R →ₐ[A] K) (y : B →ₐ[A] K) : R ⊗[A] B →ₐ[A] K :=
  Algebra.TensorProduct.lift f y (fun _ _ ↦ Commute.all ..)

@[simp] theorem read_tmul (f : R →ₐ[A] K) (y : B →ₐ[A] K) (r b) :
    read f y (r ⊗ₜ b) = f r * y b :=
  Algebra.TensorProduct.lift_tmul ..

theorem read_aeval (f : R →ₐ[A] K) (y : B →ₐ[A] K) (b) (q : R[X]) :
    read f y (aeval (1 ⊗ₜ[A] b : R ⊗[A] B) q) = (q.map f).eval (y b) := by
  simpa using map_aeval_eq_aeval_map (φ := f.toRingHom) (ψ := (read f y).toRingHom)
    (RingHom.ext fun r ↦ by
      change f r = read f y (r ⊗ₜ 1)
      simp) q (1 ⊗ₜ b)

theorem read_map (g : S →ₐ[A] K) (y : B →ₐ[A] K) (m : R →ₐ[A] S) (f : R →ₐ[A] K)
    (e : ∀ r, g (m r) = f r) (i : R ⊗[A] B) :
    read g y (Algebra.TensorProduct.map m (AlgHom.id A B) i) = read f y i := by
  induction i <;> simp [*]

theorem scalar_root (b : B) (p : A[X]) (h : aeval b p = 0)
    (y : B →ₐ[A] K) : (p.map (algebraMap A K)).IsRoot (y b) := by
  rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply, h, map_zero]

/-- Subsets of the fiber specified by a clopen after étale localization. -/
def Cut (s : Set (B →ₐ[A] K)) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T), Algebra.Etale A T ∧
    ∃ (f : T →ₐ[A] K) (i : T ⊗[A] B), IsIdempotentElem i ∧
      ∀ y, read f y i ≠ 0 ↔ y ∈ s

theorem Cut.basic [Algebra.IsIntegral A B] (b : B) (c : K) :
    Cut {y : B →ₐ[A] K | y b = c} := by
  obtain ⟨p,hp,e⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  obtain ⟨T,_,_,et,f,Q,H,w,m,d⟩ := factor_at p hp c
  change aeval b p = _ at e
  let a : T ⊗[A] B := 1 ⊗ₜ b
  have z : aeval a Q * aeval a H = 0 := by
    rw [← map_mul, w, aeval_map_algebraMap]
    change aeval (Algebra.TensorProduct.includeRight b : T ⊗[A] B) p = 0
    rw [aeval_algHom_apply, e, map_zero]
  obtain ⟨i,hi,u,v⟩ := mask z (m.map (aeval (R := T) a).toRingHom)
  refine ⟨T,_,_,et,f,i,hi,fun y ↦ (mask_detect u v (read f y).toRingHom).trans ?_⟩
  change read f y (aeval (1 ⊗ₜ b) Q) = 0 ↔ y b = c
  rw [read_aeval]
  exact d _ (scalar_root b p e y)

variable {s t : Set (B →ₐ[A] K)}

theorem Cut.empty : Cut (∅ : Set (B →ₐ[A] K)) :=
  ⟨A, _, _, inferInstance, Algebra.ofId A K, 0, .zero, by simp⟩

theorem Cut.compl (h : Cut s) : Cut sᶜ := by
  obtain ⟨T,_,_,et,f,i,hi,e⟩ := h
  refine ⟨T,_,_,et,f,1-i,hi.one_sub,fun y ↦ ?_⟩
  rw [Set.mem_compl_iff, ← e, map_sub, map_one]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hi.map (read f y)) with z|z <;> simp [z]

theorem Cut.inter (h : Cut s) (k : Cut t) : Cut (s ∩ t) := by
  obtain ⟨R,_,_,_,f,i,hi,ei⟩ := h
  obtain ⟨S,_,_,_,g,j,hj,ej⟩ := k
  let a : R →ₐ[A] R ⊗[A] S := Algebra.TensorProduct.includeLeft
  let b : S →ₐ[A] R ⊗[A] S := Algebra.TensorProduct.includeRight
  refine ⟨R ⊗[A] S, _, _, Algebra.Etale.comp A R _, read f g,
    Algebra.TensorProduct.map a (AlgHom.id A B) i *
      Algebra.TensorProduct.map b (AlgHom.id A B) j,
    (hi.map _).mul (hj.map _), fun y ↦ ?_⟩
  have u (r) : read f g (a r) = f r := by simp [a]
  have v (t) : read f g (b t) = g t := by simp [b]
  rw [map_mul, read_map _ _ _ _ u, read_map _ _ _ _ v,
    mul_ne_zero_iff, ei, ej, Set.mem_inter_iff]

theorem Cut.union (h : Cut s) (k : Cut t) : Cut (s ∪ t) := by
  simpa [Set.compl_inter] using (h.compl.inter k.compl).compl

theorem Cut.univ : Cut (Set.univ : Set (B →ₐ[A] K)) := by
  simpa using (Cut.empty (A := A) (B := B) (K := K)).compl

theorem Cut.finiteUnion {I : Type} (t : Finset I) (P : I → Set (B →ₐ[A] K))
    (h : ∀ i, Cut (P i)) :
    Cut (⋃ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Cut.empty]
  | insert i t _ ih => simpa using (h i).union ih

variable [Algebra.IsIntegral A B]

theorem cut_read (e : K ⊗[A] B) (P : K → Set (B →ₐ[A] K)) (h : ∀ c, Cut (P c)) :
    Cut {y | y ∈ P (read (AlgHom.id A K) y e)} := by
  induction e generalizing P with
  | add e d u v =>
    simp only [map_add]
    exact u (fun a ↦ {y | y ∈ P (a + read (AlgHom.id A K) y d)})
      (fun a ↦ v (fun b ↦ P (a+b)) (fun _ ↦ h _))
  | tmul r b =>
    classical
    obtain ⟨p,hp,e⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    let t := (p.map (algebraMap A K)).roots.toFinset
    have m (y : B →ₐ[A] K) : y b ∈ t := Multiset.mem_toFinset.mpr
      ((mem_roots (hp.map _).ne_zero).mpr (scalar_root b p e y))
    refine Eq.mp (congrArg Cut ?_) (Cut.finiteUnion t _ (fun c ↦
      (Cut.basic b c).inter (h (r*c))))
    ext y
    simp [m]

theorem cut_nonzero (e : K ⊗[A] B) :
    Cut {y | read (AlgHom.id A K) y e ≠ 0} :=
  cut_read e (fun c ↦ {_y | c ≠ 0}) (by
    intro c
    by_cases h : c = 0
    · simp [h, Cut.empty]
    · simp [h, Cut.univ])

variable [IsAlgClosed K]

theorem nilpotent_of_zero {L : Type} [CommRing L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) (h : ∀ φ : L →ₐ[K] K, φ x = 0) : IsNilpotent x := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro p (hp : p.IsPrime)
  let e := AlgEquiv.ofBijective (Algebra.ofId K (L ⧸ p))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine Ideal.Quotient.eq_zero_iff_mem.mp (e.symm.injective ?_)
  rw [map_zero]
  exact h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K p))

theorem nilpotent_of_read (x : K ⊗[A] B) (h : ∀ y, read (AlgHom.id A K) y x = 0) :
    IsNilpotent x := by
  refine nilpotent_of_zero (K := K) x (fun φ ↦ ?_)
  let y := (φ.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have u : φ.restrictScalars A = read (AlgHom.id A K) y := by
    ext
    · simp; exact φ.commutes _
    · simp [y]
  exact (DFunLike.congr_fun u x).trans (h y)

theorem idem_ext {e e' : K ⊗[A] B} (h : IsIdempotentElem e) (h' : IsIdempotentElem e')
    (eq : ∀ y, read (AlgHom.id A K) y e ≠ 0 ↔ read (AlgHom.id A K) y e' ≠ 0) :
    e = e' := by
  refine eq_of_isNilpotent_sub_of_isIdempotentElem h h' (nilpotent_of_read _ (fun y ↦ ?_))
  specialize eq y
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (read (AlgHom.id A K) y)) with a|a <;>
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h'.map (read (AlgHom.id A K) y)) with b|b <;>
    simp [a,b] at eq ⊢

end FiberCut

open FiberCut

theorem lift_idem [IsAlgClosed K] [Algebra.IsIntegral A B]
    (e : K ⊗[A] B) (he : IsIdempotentElem e) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R), Algebra.Etale A R ∧
      ∃ (f : R →ₐ[A] K) (i : R ⊗[A] B), IsIdempotentElem i ∧
        Algebra.TensorProduct.map f (AlgHom.id A B) i = e := by
  obtain ⟨R,_,_,et,f,i,hi,j⟩ := cut_nonzero e
  refine ⟨R,_,_,et,f,i,hi,idem_ext (hi.map _) he (fun y ↦ ?_)⟩
  rw [read_map _ _ _ f (fun _ ↦ rfl)]
  exact j y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
