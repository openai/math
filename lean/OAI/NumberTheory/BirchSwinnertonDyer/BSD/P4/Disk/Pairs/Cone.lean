module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Homogeneous normalization

A finite projection criterion via testing on valuation subrings of an ambient field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MvPolynomial IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {R B L : Type} [CommRing R] [CommRing B] [Algebra R B]

lemma common_divisor [PreValuationRing R] {ι : Type} (s : Finset ι) (hne : s.Nonempty)
    (x : ι → R) : ∃ i ∈ s, ∀ j ∈ s, x i ∣ x j := by
  obtain ⟨i, hi, hi'⟩ := s.exists_maximalFor (fun i => Ideal.span {x i}) hne
  refine ⟨i, hi, fun j hj => ?_⟩
  exact (ValuationRing.dvd_total _ _).elim id fun h =>
    Ideal.span_singleton_le_span_singleton.mp (hi' hj (Ideal.span_singleton_le_span_singleton.mpr h))

private lemma direction [IsDomain R] [ValuationRing R] [Infinite (ResidueField R)]
    [IsDomain B] [FaithfulSMul R B] {n : ℕ} (v : Fin (n+1) → B)
    (h : ¬ Function.Injective (aeval (R := R) v)) :
    ∃ (P : MvPolynomial _ R) (a : Fin (n+1) → R),
      aeval v P = 0 ∧ IsUnit (eval a P) ∧ IsUnit (a 0) := by
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨Q, hQ, hQ'⟩ := h
  obtain ⟨m, hm, hd⟩ :=
    common_divisor _ (support_nonempty.mpr hQ') (fun i => AddMonoidAlgebra.coeff Q i)
  let b := AddMonoidAlgebra.coeff Q m
  have hb : b ≠ 0 := mem_support_iff.mp hm
  obtain ⟨P, hP⟩ : C b ∣ Q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : AddMonoidAlgebra.coeff Q i = 0
    · simp [hi]
    · exact hd i (mem_support_iff.mpr hi)
  have e : aeval v P = 0 := by
    rw [hP, map_mul, aeval_C] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hb)
  have hb' : AddMonoidAlgebra.coeff P m = 1 := by
    apply mul_left_cancel₀ hb
    rw [mul_one, ← coeff_C_mul, ← hP]
  have hres : map (residue R) P ≠ 0 := by
    intro h
    have := coeff_map (residue R) P m
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hb', map_one] at this
    exact zero_ne_one this
  obtain ⟨x, hx⟩ : ∃ x, eval x (map (residue R) P * X 0) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hres (X_ne_zero _)) (MvPolynomial.funext (by simpa using h))
  choose a ha using fun i => residue_surjective (x i)
  have haw : _ ∘ a = x := funext ha
  refine ⟨P, a, e, ?_⟩
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  rwa [← residue_ne_zero_iff_isUnit, map_eval, haw, ← residue_ne_zero_iff_isUnit, ha]

variable [Field L] [Algebra R L]

/-- The scaling property is the shadow of homogeneity we'll need.
The second condition says that the coordinates are large enough to test boundedness.
-/
private def Balanced (j : B →ₐ[R] L) {n : ℕ} (v : Fin n → B) :=
  (∀ x : L, ∃ f : B →ₐ[R] L, ∀ i, f (v i) = x * j (v i)) ∧
  (∀ V : ValuationSubring L, (∀ r, algebraMap R L r ∈ V) →
    (∀ i, j (v i) ∈ V) → ∀ b, j b ∈ V)

private lemma scaledReduction {ι : Type} (V : ValuationSubring L)
    (hr : ∀ r, algebraMap R L r ∈ V)
    (P : MvPolynomial ι R) (a : ι → R) (hu : IsUnit (eval a P))
    (x : V) (hx : residue V x = 0) (w : ι → V) :
    aeval (fun i => algebraMap R L (a i) + (x : L) * (w i : L)) P ≠ 0 := by
  let g : R →+* V := (algebraMap R L).codRestrict V hr
  let b i := g (a i) + x * w i
  intro h
  have h' : eval₂ g b P = 0 := by
    apply (show Function.Injective V.toSubring.subtype from Subtype.val_injective)
    rw [eval₂_comp_left, map_zero]
    exact h
  apply (hu.map ((residue V).comp g)).ne_zero
  rw [eval₂_comp]
  have t : ((residue V).comp g) ∘ a = (residue V) ∘ b := by ext; simp [b, hx]
  rw [t, ← eval₂_comp_left, h', map_zero]

private lemma dropCoordinate (j : B →ₐ[R] L) {n : ℕ} (v : Fin (n+1) → B)
    (h : Balanced j v) (P : MvPolynomial (Fin (n+1)) R) (hP : aeval v P = 0)
    (a : Fin (n+1) → R) (hu : IsUnit (eval a P)) (ha : IsUnit (a 0)) :
    ∃ w : Fin n → B, Balanced j w := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ha
  let w i := v i - algebraMap R B (a i * c) * v 0
  refine ⟨fun i => w i.succ, ?_, ?_⟩
  · intro x
    obtain ⟨f,hf⟩ := h.1 x
    exact ⟨f, fun i => by
      simp only [w, map_sub, map_mul, AlgHom.commutes, hf]
      ring⟩
  intro V hr hwi
  have hw (i) : j (w i) ∈ V := by
    cases i using Fin.cases with
    | zero => simp only [w, hc, map_one, one_mul, sub_self, map_zero]; exact V.zero_mem
    | succ i => exact hwi i
  suffices t : j (v 0) ∈ V by
    apply h.2 V hr
    intro i
    specialize hw i
    unfold w at hw
    rw [map_sub, map_mul, AlgHom.commutes] at hw
    simpa only [sub_add_cancel] using add_mem hw (mul_mem (hr (a i * c)) t)
  by_contra bad
  have hv : j (v 0) ≠ 0 := fun h => bad (h ▸ V.zero_mem)
  have hinv : (j (v 0))⁻¹ ∈ (V.nonunits : Set L) := V.inv_mem_nonunits_iff.mpr (.inr bad)
  rw [← ValuationSubring.image_maximalIdeal] at hinv
  obtain ⟨y,hy,hyi⟩ := hinv
  let x : V := (⟨_,hr (a 0)⟩ : V) * y
  have hx : residue V x = 0 := (residue_eq_zero_iff _).mpr ((maximalIdeal V).mul_mem_left _ hy)
  apply scaledReduction V hr P a hu x hx (fun i => ⟨_,hw i⟩)
  obtain ⟨f,hf⟩ := h.1 x
  have hcoord :
      (fun i => algebraMap R L (a i) + (x : L) * j (w i)) = fun i => f (v i) := by
    funext i
    rw [hf]
    have q : (x : L) * j (v 0) = algebraMap R L (a 0) := by
      change (_ * y.val) * _ = _
      rw [hyi, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    have e : algebraMap R L (a 0) * algebraMap R L c = 1 := by rw [← map_mul, hc, map_one]
    unfold w
    rw [map_sub, map_mul, AlgHom.commutes, map_mul]
    linear_combination
      -(algebraMap R L (a i) * algebraMap R L c)*q - algebraMap R L (a i) * e
  change aeval (fun i => algebraMap R L (a i) + (x : L) * j (w i)) P = _
  rw [hcoord, ← comp_aeval_apply, hP, map_zero]

private lemma viaValuation {A K : Type} [CommRing A] [Field K] (f : A →+* K) (x : K)
    (h : ∀ V : ValuationSubring K, (∀ a, f a ∈ V) → x ∈ V) : f.IsIntegralElem x := by
  let := f.toAlgebra
  have : IsIntegrallyClosedIn (integralClosure A K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A K) K)
  by_contra bad
  have bad' : x ∉ (integralClosure A K).toSubring := bad
  obtain ⟨V,hV,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn bad'
  exact hx (h V (fun a => hV ((integralClosure A K).algebraMap_mem a)))

private lemma coordinatesIntegral (j : B →ₐ[R] L) (hj : Function.Injective j)
    {n : ℕ} (v : Fin n → B) (h : Balanced j v) :
    (aeval (R := R) v).toRingHom.IsIntegral := by
  intro b
  apply RingHom.IsIntegralElem.of_map (g := j.toRingHom) hj
  apply viaValuation
  intro V hp
  change ∀ P : MvPolynomial (Fin n) R, j (aeval v P) ∈ V at hp
  exact h.2 V (fun r => by simpa using hp (C r)) (fun i => by simpa using hp (X i)) b

variable [IsDomain R] [ValuationRing R] [Infinite (ResidueField R)]
    [IsDomain B] [FaithfulSMul R B]

private lemma reduceCone (j : B →ₐ[R] L) (hj : Function.Injective j)
    {n : ℕ} (v : Fin n → B) (h : Balanced j v) :
    ∃ (m : ℕ) (f : MvPolynomial (Fin m) R →ₐ[R] B),
      Function.Injective f ∧ f.toRingHom.IsIntegral := by
  induction n with
  | zero =>
    exact ⟨_, _, aeval_injective_iff_of_isEmpty.mpr (FaithfulSMul.algebraMap_injective R B),
      coordinatesIntegral j hj v h⟩
  | succ n ih =>
    by_cases he : Function.Injective (aeval (R := R) v)
    · exact ⟨_, _, he, coordinatesIntegral j hj v h⟩
    obtain ⟨P,a,hP,hu,ha⟩ := direction v he
    obtain ⟨w,hw⟩ := dropCoordinate j v h P hP a hu ha
    exact ih w hw

/-- Noether normalization of a cone algebra over a valuation ring with infinite residue
field. A grading is unnecessary: for homogeneity, ask that the generators can be scaled,
in an ambient field. -/
lemma coneProjection (j : B →ₐ[R] L) (hj : Function.Injective j)
    {ι : Type} [Finite ι] (v : ι → B) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (scales : ∀ x : L, ∃ f : B →ₐ[R] L, ∀ i, f (v i) = x * j (v i)) :
    ∃ (m : ℕ) (f : MvPolynomial (Fin m) R →ₐ[R] B),
      Function.Injective f ∧ f.toRingHom.IsIntegral := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  apply reduceCone j hj (v ∘ e.symm)
  constructor
  · intro x
    obtain ⟨f,hf⟩ := scales x
    exact ⟨f, fun i => hf _⟩
  intro V hr hwi b
  have hb : b ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; exact trivial
  induction hb using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    simpa using hwi (e i)
  | algebraMap => simpa using hr _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
