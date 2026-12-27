module
public import Mathlib.RingTheory.RingHom.StandardSmooth

/-! # Étale tube around a smooth affine

Over an arbitrary commutative ring, via equations coming from the first-order
retraction, we find an étale neighborhood in affine space admitting a retraction.

For a polynomial lift s of that first-order retraction, impose the equation
`y − s(y) − s′(y)(x − y) = 0`. Its Jacobian in y is the identity along the
diagonal. After shrinking around the diagonal of the smooth affine, projection
to x is étale and projection to y gives the retraction in `etale_tube`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey

open Algebra Function MvPolynomial

variable {R σ : Type} [CommRing R] [Fintype σ]

variable {A : Type} [CommRing A]

open PreSubmersivePresentation in
private lemma localize_jacobian {S : Type} [CommRing S] [Algebra R S]
    (P : PreSubmersivePresentation R S σ σ) (e : S →+* A)
    (h : IsUnit (e P.jacobian)) :
    ∃ (W : Type) (_ : CommRing W) (j : S →+* W) (r : W →+* A),
      (j.comp (algebraMap R S)).Etale ∧ r.comp j = e := by
  let W := Localization.Away P.jacobian
  refine ⟨W, inferInstance, algebraMap S W, IsLocalization.Away.lift _ h, ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap]
    have hu : IsUnit ((algebraMap S W) P.jacobian) :=
      IsLocalization.map_units W (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers P.jacobian)
    let Q : SubmersivePresentation R W (Unit ⊕ σ) (Unit ⊕ σ) :=
      ⟨(localizationAway W P.jacobian).comp P, by
        rw [comp_jacobian_eq_jacobian_smul_jacobian,
          localizationAway_jacobian, Algebra.smul_def]
        exact hu.mul hu⟩
    have : IsStandardSmoothOfRelativeDimension 0 R W :=
      Q.isStandardSmoothOfRelativeDimension (Nat.sub_self _)
    infer_instance
  · exact RingHom.ext (IsLocalization.Away.lift_eq _ h)


open PreSubmersivePresentation in
private lemma solve_implicit [DecidableEq σ] (v : σ → MvPolynomial σ R)
    (e : MvPolynomial σ R →+* A) (he : ∀ i, e (v i) = 0)
    (hd : ∀ i j, e (pderiv i (v j)) = if i = j then 1 else 0) :
    ∃ (W : Type) (_ : CommRing W) (j : MvPolynomial σ R →+* W) (r : W →+* A),
      (j.comp C).Etale ∧ (∀ i, j (v i) = 0) ∧ r.comp j = e := by
  let I := Ideal.span (Set.range v)
  have hI : I ≤ RingHom.ker e := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)
  let S := MvPolynomial σ R ⧸ I
  let q : MvPolynomial σ R →+* S := Ideal.Quotient.mk _
  let e' : S →+* A := Ideal.Quotient.lift I e (fun _ h => hI h)
  let P : PreSubmersivePresentation R S σ σ := naive (v := v) id injective_id
  have hq (p : MvPolynomial σ R) : algebraMap P.Ring S p = q p := by
    rw [Generators.algebraMap_apply]
    have : aeval P.val = Ideal.Quotient.mkₐ R I := by
      ext; rw [aeval_X]; rfl
    rw [this]; rfl
  have h : IsUnit (e' P.jacobian) := by
    rw [jacobian_eq_jacobiMatrix_det, hq]
    change IsUnit (e P.jacobiMatrix.det)
    rw [RingHom.map_det]
    have : e.mapMatrix P.jacobiMatrix = 1 := by
      ext i k
      rw [Matrix.one_apply]
      change e (P.jacobiMatrix i k) = _
      rw [jacobiMatrix_apply]
      exact hd i k
    rw [this, Matrix.det_one]; exact isUnit_one
  obtain ⟨W, _, j, r, h, h'⟩ := localize_jacobian P e' h
  refine ⟨W, inferInstance, j.comp q, r, h, fun i => ?_, ?_⟩
  · have : q (v i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self i))
    rw [RingHom.comp_apply, this, map_zero]
  · rw [← RingHom.comp_assoc, h']; rfl

local notation "P" => MvPolynomial σ R

/-- Étale projection in a neighborhood of diagonal, with the other
projection landing in the same affine space for now. -/
private lemma diagonal_aux (q : P →+* A) (s : P →ₐ[R] P)
    (hs : ∀ f, q (s f) = q f) :
    ∃ (W : Type) (_ : CommRing W) (x y : P →+* W) (e : W →+* A),
      x.Etale ∧ e.comp x = q ∧ e.comp y = q ∧ x.comp C = y.comp C ∧
      ∀ i, y (X i) - y (s (X i)) =
        ∑ j, y (pderiv j (s (X i))) * (x (X j) - y (X j)) := by
  classical
  let v (i : σ) : MvPolynomial σ P :=
    X i - map C (s (X i)) -
      ∑ j, map C (pderiv j (s (X i))) * (C (X j) - X j)
  let d := eval₂Hom q (fun i => q (X i))
  have dx i : d (X i) = q (X i) := eval₂Hom_X' _ _ _
  have dc p : d (C p) = q p := eval₂Hom_C _ _ _
  have dy : d.comp (map C) = q := by
    apply MvPolynomial.ringHom_ext <;> simp [dx, dc]
  have dy' f : d (map C f) = q f := DFunLike.congr_fun dy _
  have h0 i : d (v i) = 0 := by simp [v, dx, dc, dy', hs]
  have hd i k : d (pderiv i (v k)) = if i = k then 1 else 0 := by
    simp only [v, map_sub, map_sum, pderiv_map, Derivation.leibniz, pderiv_X, pderiv_C,
      smul_eq_mul, map_add, map_mul, dx, dc, sub_self, zero_mul, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply, apply_ite d, eq_comm]
    · intro j _ h; simp [h]
    · simp
  obtain ⟨W, _, j, e, hj, h0', he⟩ := solve_implicit v d h0 hd
  refine ⟨W, inferInstance, _, j.comp (map C), e, hj, ?_, ?_, ?_, fun i => ?_⟩
  · rw [← RingHom.comp_assoc, he]; exact RingHom.ext dc
  · rw [← RingHom.comp_assoc, he, dy]
  · exact RingHom.ext (fun a => by simp only [RingHom.comp_apply, map_C])
  · have := h0' i
    simp only [v, map_sub, map_sum, map_mul] at this
    simpa only [RingHom.comp_apply, map_X] using sub_eq_zero.mp this

variable {W : Type} [CommRing W]

private lemma taylor_aux (q : P →+* A) (s : P →ₐ[R] P)
    (hs : ∀ f, q (s f) = q f) (hs' : ∀ f ∈ RingHom.ker q, s f ∈ RingHom.ker q ^ 2)
    (x y : P →+* W) (e : W →+* A)
    (hx : e.comp x = q) (hy : e.comp y = q)
    (h : ∀ i, y (X i) - y (s (X i)) =
        ∑ j, y (pderiv j (s (X i))) * (x (X j) - y (X j))) :
    (RingHom.ker q).map y ≤ ((RingHom.ker q).map y) * RingHom.ker e := by
  let I := RingHom.ker q
  let J := I.map y
  let K := RingHom.ker e
  have hj : J ≤ K := Ideal.map_le_iff_le_comap.mpr (by
    intro f hf; change (e.comp y) f = 0; rw [hy]; exact hf)
  let D (f : P) := ∑ i, y (pderiv i f) * (x (X i) - y (X i))
  have add f g : D (f + g) = D f + D g := by
    simp [D, add_mul, Finset.sum_add_distrib]
  have prod f g : D (f * g) = y f * D g + y g * D f := by
    simp only [D, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

  have hJ f : y f - y (s f) ∈ J := by
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (show q _ = 0 by rw [map_sub, hs, sub_self])
  have tay f : y f - y (s f) - D (s f) ∈ J * K := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [show s (C a) = C a from s.commutes a]
      simp [D]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, add]
      convert (J * K).add_mem hf hg using 1
      ring
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul, prod, ← show _ = D (s (X i)) from h i]
      convert (J * K).add_mem ((J * K).mul_mem_left (y (s (X i))) hf)
        (Ideal.mul_mem_mul (hJ f) (hj (hJ (X i)))) using 1
      ring
  have dk f : D f ∈ K := by
    apply K.sum_mem
    intro i _
    apply K.mul_mem_left
    rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hx, ← RingHom.comp_apply, hy, sub_self]
  have hsquare f (hf : f ∈ I * I) : D f ∈ J * K := by
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro f hf g hg
      rw [prod]
      exact (J * K).add_mem
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hf) (dk g))
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hg) (dk f))
    · intro f g hf hg; rw [add]; exact (J * K).add_mem hf hg
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  change y f ∈ J * K
  have hsq : s f ∈ I * I := by rw [← pow_two]; exact hs' _ hf
  have : y (s f) ∈ J * J := by
    unfold J; rw [← Ideal.map_mul]; exact Ideal.mem_map_of_mem _ hsq
  have ys : y (s f) ∈ J * K := (Ideal.mul_mono_right hj) this
  simpa using (J * K).add_mem ((J * K).add_mem (tay f) (hsquare _ hsq)) ys

variable [Algebra R A] [Smooth R A]

omit [Fintype σ] in
private lemma approximate_retract (q : P →ₐ[R] A) (hq : Surjective q) :
    ∃ s : P →ₐ[R] P, (∀ f, q (s f) = q f) ∧ ∀ f ∈ RingHom.ker q, s f ∈ RingHom.ker q ^ 2 := by
  let I := RingHom.ker q
  let p := Ideal.Quotient.mkₐ R (I ^ 2)
  let g := Ideal.Quotient.liftₐ (I ^ 2) q (show I ^ 2 ≤ I from Ideal.pow_le_self (by decide))
  have hg : Surjective g := by
    intro a; obtain ⟨f, rfl⟩ := hq a; exact ⟨p f, rfl⟩
  have hk : RingHom.ker g = I.map p :=
    (Ideal.map_comap_of_surjective p (Ideal.Quotient.mkₐ_surjective _ _) _).symm
  have hn : IsNilpotent (RingHom.ker g) := by
    refine ⟨2, ?_⟩
    rw [hk, ← Ideal.map_pow]
    exact bot_unique (Ideal.map_le_iff_le_comap.mpr fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let t := FormallySmooth.liftOfSurjective (AlgHom.id R A) g hg hn
  choose y hy using fun i : σ => (show Surjective p from (Ideal.Quotient.mkₐ_surjective _ _))
    (t (q (X i)))
  let s := aeval (R := R) y
  have hs : p.comp s = t.comp q := by
    ext i; simp [s, hy]
  refine ⟨s, fun f => ?_, fun f (hf : q f = 0) => ?_⟩
  · change g ((p.comp s) f) = _
    rw [hs]
    exact FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (p.comp s) f = 0
    rw [hs, AlgHom.comp_apply, hf, map_zero]

/-- An affine smooth scheme embedded in affine space admits an étale tube:
the immersion factors via an affine scheme étale over the space,
retracting onto the original scheme (as schemes over the base). -/
theorem etale_tube (q : P →ₐ[R] A) (hq : Surjective q) :
    ∃ (W : Type) (_ : CommRing W) (x : P →+* W) (e : W →+* A) (r : A →+* W),
      x.Etale ∧ e.comp x = q.toRingHom ∧
      r.comp (algebraMap R A) = x.comp C ∧ e.comp r = RingHom.id A := by
  obtain ⟨s, hs, hs'⟩ := approximate_retract q hq
  let p := q.toRingHom
  obtain ⟨S, _, x, y, e, het, hx, hy, hxy, heq⟩ := diagonal_aux p s hs
  have ha := taylor_aux p s hs hs' x y e hx hy heq
  rw [mul_comm] at ha
  have hfg := Ideal.FG.map (FinitePresentation.ker_fG_of_surjective q hq) y
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker e) _ hfg ha
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hg
  let W := Localization.Away g
  let t := algebraMap S W
  have hker : RingHom.ker p ≤ RingHom.ker (t.comp y) := by
    intro f hf
    have h : g * y f = 0 := hg' _ (Ideal.mem_map_of_mem _ hf)
    have u : IsUnit (t g) :=
      IsLocalization.map_units W (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers g)
    change t (y f) = 0
    rw [← u.mul_right_eq_zero, ← map_mul, h, map_zero]

  let r := p.liftOfSurjective hq ⟨_, hker⟩
  have hr : r.comp p = t.comp y :=
    RingHom.ext (p.liftOfSurjective_comp_apply hq ⟨_, hker⟩)
  let e' : W →+* A := IsLocalization.Away.lift g (show IsUnit (e g) by simp [hg])
  have he : e'.comp t = e := RingHom.ext (IsLocalization.Away.lift_eq g (by simp [hg]))
  refine ⟨W, inferInstance, t.comp x, e', r, ?_, ?_, ?_, ?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _ het
      (RingHom.etale_algebraMap.mpr (Etale.of_isLocalizationAway g))
  · rw [← RingHom.comp_assoc, he, hx]
  · rw [show algebraMap R A = p.comp C from (RingHom.ext q.commutes).symm,
      ← RingHom.comp_assoc, hr, RingHom.comp_assoc, ← hxy]
    rfl
  · have : (e'.comp r).comp p = p := by
      rw [RingHom.comp_assoc, hr, ← RingHom.comp_assoc, he, hy]
    exact RingHom.ext (hq.forall.mpr (DFunLike.congr_fun this))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey
