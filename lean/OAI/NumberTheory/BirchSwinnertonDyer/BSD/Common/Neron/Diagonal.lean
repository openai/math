module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Center

/-!
# Diagonal criterion

Given a smooth affine chart, we would like that, locally on a smooth test
scheme, fitting the chart can be reflected by any local map from the local
ring to a torsion-free algebra (cf. `J.Sticky`).

To check this it suffices to check a formal-subtraction test involving only
points in generic position over the special fibre. The argument is a purified
version of Weil's extension argument with the diagonal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open scoped TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {G : GS K}

section Descent

variable {A B W : Type} [CommRing A] [CommRing B] [CommRing W]
    [Algebra R A] [Algebra R B] [Algebra R W]
    [Algebra A B] [IsScalarTower R A B]

variable [Module.FaithfullyFlat A B]

private lemma equalizer {b : B} (h : fst A B B b = snd A B B b) :
    b ∈ (alg R A B).range := by
  let S := LinearMap.range (Algebra.linearMap A B)
  have : S.mkQ (1 : B) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
    ⟨1, (map_one (algebraMap A B))⟩
  change b ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] b at h
  apply_fun S.mkQ.lTensor B at h
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, this, TensorProduct.tmul_zero] at h
  exact (Submodule.Quotient.mk_eq_zero S).mp
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff ..).mp h.symm)

namespace J

variable [IsFractionRing R K] [G.Separated]

lemma Thin.descend [Module.IsTorsionFree R A] {w : J R G W} (hw : w.Thin)
    {x : J R G A} (h : (x.extend B).Fits w) : x.Fits w := by
  have : Module.IsTorsionFree R B := .trans A
  have : Module.IsTorsionFree R (B ⊗[A] B) := .trans A
  obtain ⟨g,hg⟩ := h
  refine fits_of_mem _ (FaithfulSMul.algebraMap_injective A B) g hg ?_
  have aux (u : B →ₐ[A] (B ⊗[A] B)) :
      map ((u.restrictScalars R).comp g) w = map (alg R A _) x := by
    rw [map_comp, hg, extend, ← map_comp, over_res]
  have := hw ((aux (fst A B B)).trans (aux (snd A B B)).symm)
  exact fun z => equalizer (DFunLike.congr_fun this z)

omit [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B] in
lemma Thin.descend_local [Module.IsTorsionFree R A] {w : J R G W} (hw : w.Thin)
    [IsLocalRing A] [IsLocalRing B] (i : A →ₐ[R] B) [IsLocalHom i] (hi : i.toRingHom.Flat)
    {x : J R G A} (h : (map i x).Fits w) : x.Fits w := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq (fun r => (i.commutes r).symm)
  have : Module.Flat A B := hi
  have : IsLocalHom (algebraMap A B) := ⟨IsLocalHom.map_nonunit (f := i)⟩
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  exact hw.descend (B := B) h

end J

end Descent

namespace J

variable [IsDomain R] [IsDiscreteValuationRing R]
    {B W : Type} [CommRing B] [CommRing W] [Algebra R B] [Algebra R W]

/-- In the generic fibre, fitting the probe reflects along local maps. -/
def GenericSticky (w : J R G W) : Prop :=
  ∀ {C} [CommRing C] [Algebra R C] [IsLocalRing C],
    IsUnit (varpi R C) →
    ∀ {D} [CommRing D] [Algebra R D] [IsLocalRing D]
      (δ : C →ₐ[R] D) [IsLocalHom δ] (y : J R G C),
      (map δ y).Fits w → y.Fits w

/-- Hypotheses of the diagonal criterion. -/
structure Diagonal (w : J R G W) : Prop where
  thin : w.Thin
  generic : w.GenericSticky
  special : ∀ {B} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (x : J R G B)
    {C D : Type} [CommRing C] [Algebra R C] [IsLocalRing C] [Module.IsTorsionFree R C]
      [CommRing D] [Algebra R D] [IsLocalRing D] [Module.IsTorsionFree R D]
    (δ : C →ₐ[R] D) [IsLocalHom δ]
    (i j : B →ₐ[R] C) (t : W →ₐ[R] C),
    δ.comp i = δ.comp j → Centered (pair i t) →
      (map i x - map j x + map t w).Fits w

/-- Translations from smooth schemes preserve our patch at general points
of the special fibre. -/
def Translates (w : J R G W) : Prop :=
  ∀ {B} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (x : J R G B)
    {C} [CommRing C] [Algebra R C] [IsLocalRing C] [Module.IsTorsionFree R C]
    (i : B →ₐ[R] C) (t : W →ₐ[R] C),
    Centered (pair i t) →
      ∃ t', map t' w = map i x + map t w ∧ Centered (pair i t')

variable {w : J R G W}

lemma Translates.diagonal (ht : w.Translates) (hw : w.Thin) (hg : w.GenericSticky) :
    w.Diagonal := by
  refine ⟨hw,hg,?_⟩
  intro B _ _ _ x C D _ _ _ _ _ _ _ _ δ _ i j t hij hit
  obtain ⟨t',ht',hit'⟩ := ht x i t hit
  have hjt' : Centered (pair j t') := by
    rwa [← Centered.comp_iff _ δ, comp_pair, ← hij, ← comp_pair, Centered.comp_iff]
  obtain ⟨t'',ht'',_⟩ := ht (-x) j t' hjt'
  exact ⟨t'', by rw [ht'', map_neg, ht', ← add_assoc, neg_add_eq_sub]⟩

variable [IsFractionRing R K] [G.Separated] [Algebra.Smooth R B]
    {C D : Type} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]

namespace Diagonal

section Purified

variable [Module.IsTorsionFree R C] [Module.IsTorsionFree R D]
    [IsDomain C] [UniqueFactorizationMonoid C]

/-- The same conclusion as for the special test follows in more general
situations: C factorial and the pair after δ flat. -/
private lemma purified (hw : w.Diagonal) (x : J R G B)
    (hD : ¬ IsUnit (varpi R D) → Prime (varpi R D))
    (δ : C →ₐ[R] D) [IsLocalHom δ] (i j : B →ₐ[R] C) (t : W →ₐ[R] C)
    (hij : δ.comp i = δ.comp j) (hf : (δ.comp (pair i t)).toRingHom.Flat) :
    (map i x - map j x + map t w).Fits w := by
  apply Thin.fits_of_nonunit hw.thin
  intro a ha
  obtain ⟨q,hq,ha',hq'⟩ := exists_prime_over_nonunit hD (δ a) (by rwa [isUnit_map_iff])
  let v := alg R D (Localization.AtPrime q)
  let p := center (v.comp δ)
  let u := alg R C (Localization.AtPrime p)
  let d := atLift p (v.comp δ) rfl
  have hd : d.comp u = v.comp δ := atLift_comp ..
  have hij' : d.comp (u.comp i) = d.comp (u.comp j) := by
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hd,
      AlgHom.comp_assoc, AlgHom.comp_assoc, hij]
  refine ⟨p,inferInstance,?_,?_⟩
  · change δ a ∈ center v
    rwa [center_at]
  rw [extend, map_add, map_sub, ← map_comp, ← map_comp, ← map_comp]
  rcases hq' with h|h
  · refine hw.generic ?_ d _ ?_
    · rw [← isUnit_map_iff d, map_varpi, varpi_at_unit_iff]
      exact h
    · rw [map_add, map_sub, ← map_comp, ← map_comp, hij', sub_self, zero_add]
      exact ⟨d.comp (u.comp t),rfl⟩
  · have := tf_at (R := R) p
    have := tf_at (R := R) q
    apply hw.special x d _ _ _ hij'
    rw [← comp_pair, ← Centered.comp_iff _ d, ← AlgHom.comp_assoc, hd, AlgHom.comp_assoc]
    exact (Centered.loc h).comp _ hf

end Purified

variable [IsLocalRing C] [IsLocalRing D]

section Square

variable {P Q : Type} [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q]
    [Algebra.Smooth R P] [Algebra.Smooth R Q]

private lemma square (hw : w.Diagonal) (x : J R G B)
    (d : P →ₐ[R] Q) (i j : B →ₐ[R] P) (t : W →ₐ[R] P)
    (hij : d.comp i = d.comp j) (hf : (d.comp (pair i t)).toRingHom.Flat)
    (a : P →ₐ[R] C) (b : Q →ₐ[R] D)
    (δ : C →ₐ[R] D) [IsLocalHom δ] (he : δ.comp a = b.comp d) :
    (map (a.comp i) x - map (a.comp j) x + map (a.comp t) w).Fits w := by
  let p := center a
  let q := center b
  let u := alg R P (Localization.AtPrime p)
  let v := alg R Q (Localization.AtPrime q)
  have hc : center (v.comp d) = p := by
    change (center v).comap d.toRingHom = center a
    rw [center_at, ← center_comp a δ, he]; rfl
  let d' := atLift p (v.comp d) hc
  have hd : d'.comp u = v.comp d := atLift_comp ..
  have := tf_at (R := R) p
  have := tf_at (R := R) q
  have := domain_at R p
  have := regular_at R p
  have := Regular.factorial (Localization.AtPrime p)
  have : (map (u.comp i) x - map (u.comp j) x + map (u.comp t) w).Fits w := by
    refine hw.purified x (prime_varpi_at R Q q) d' _ _ _ ?_ ?_
    · rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hd,
        AlgHom.comp_assoc, AlgHom.comp_assoc, hij]
    · rw [← comp_pair, ← AlgHom.comp_assoc, hd, AlgHom.comp_assoc]
      exact hf.comp (alg_flat R Q _)
  let a' := atLift p a rfl
  have ha : a'.comp u = a := atLift_comp ..
  rw [← ha, AlgHom.comp_assoc, AlgHom.comp_assoc, AlgHom.comp_assoc,
    map_comp a', map_comp a', map_comp a', ← map_sub, ← map_add]
  exact this.map _

end Square

variable [Algebra.Smooth R W]

/-- Universal diagonal lemma. -/
lemma test (hw : w.Diagonal) (x : J R G B)
    (δ : C →ₐ[R] D) [IsLocalHom δ] (i j : B →ₐ[R] C) (t : W →ₐ[R] C)
    (hij : δ.comp i = δ.comp j) :
    (map i x - map j x + map t w).Fits w := by
  let Q := B ⊗[R] W
  have : Algebra.Smooth R Q := .comp R B Q
  have : Algebra.Smooth R (Q ⊗[R] B) := .comp R Q _
  let k := fst R B W
  let s := snd R B W
  let u := fst R Q B
  let v := snd R Q B
  let d := pair (AlgHom.id R Q) k
  let a := pair (pair i t) j
  let b := δ.comp (pair i t)
  have hu : d.comp u = AlgHom.id _ _ := pair_fst ..
  have hi : a.comp (u.comp k) = i := by
    rw [← AlgHom.comp_assoc, pair_fst, pair_fst]
  have hj : a.comp v = j := pair_snd ..
  have ht : a.comp (u.comp s) = t := by
    rw [← AlgHom.comp_assoc, pair_fst, pair_snd]
  rw [← hi, ← hj, ← ht]
  refine hw.square x d _ _ _ ?_ ?_ a b δ ?_
  · rw [← AlgHom.comp_assoc, hu, pair_snd]
    rfl
  · have : pair (u.comp k) (u.comp s) = u := tensor_ext (pair_fst ..) (pair_snd ..)
    rw [this,hu]
    exact .of_bijective Function.bijective_id
  · apply tensor_ext
    · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, pair_fst, hu]
      rfl
    · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hj, pair_snd]
      unfold b
      rw [AlgHom.comp_assoc, pair_fst, hij]

variable [Module.IsTorsionFree R C] [Module.IsTorsionFree R D]

lemma reflect (hw : w.Diagonal) (x : J R G B)
    (b : B →ₐ[R] C) (f : C →ₐ[R] D) [IsLocalHom f]
    (h : (map (f.comp b) x).Fits w) : (map b x).Fits w := by
  obtain ⟨t,ht⟩ := h
  let d := pair f (AlgHom.id R D)
  let p := center d
  let u := alg R (C ⊗[R] D) (Localization.AtPrime p)
  let i := u.comp (fst R C D)
  let j := u.comp (snd R C D)
  let δ := atLift p d rfl
  have hd : δ.comp u = d := atLift_comp ..
  have hi : δ.comp i = f := by
    rw [← AlgHom.comp_assoc, hd, pair_fst]
  have hj : δ.comp j = AlgHom.id R D := by
    rw [← AlgHom.comp_assoc, hd, pair_snd]
  have : IsLocalHom i := by
    constructor
    intro c hc
    apply (isUnit_map_iff f c).mp
    rw [← hi]
    exact hc.map δ
  refine Thin.descend_local hw.thin i ((fst_flat R C D).comp (alg_flat ..)) ?_
  have := hw.test x δ (i.comp b) (j.comp (f.comp b)) (j.comp t) (by
    rw [← AlgHom.comp_assoc, hi, ← AlgHom.comp_assoc, hj]
    rfl)
  rwa [map_comp i, map_comp j, map_comp j, ht, sub_add_cancel] at this

theorem sticky (hw : w.Diagonal) : w.Sticky := by
  intro B _ _ _ x p _ T _ _ _ _ g _ h
  have := tf_at (R := R) p
  exact hw.reflect x (alg R B _) g h

end Diagonal

end J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
