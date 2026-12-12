import OAI.Algebra.Graded.KoszulDuality.RelativeHochschild
import OAI.CategoryTheory.BigradedDG.HochschildTrace.Functoriality

/-!
The bar length filtration and normalized chains control the lowest diagonal degrees of the trace.
-/

/-! Length filtration on Hochschild chains. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j : I} {x y z : C} {w v s : Degree}
open OAI.Algebra.BigradedComplex (totalDegree)

variable {F U : DGFunctor C C} {k : ℤ}

def Normalized (d : Chains F) : Prop := SupportedOn d Hochschild.CyclicBasis.Positive

lemma Normalized.zero : Normalized (0 : Chains F) := SupportedOn.zero

lemma Normalized.add {d e : Chains F} (hd : Normalized d) (he : Normalized e) : Normalized (d+e) :=
  SupportedOn.add hd he

lemma Normalized.sub {d e : Chains F} (hd : Normalized d) (he : Normalized e) : Normalized (d-e) :=
  SupportedOn.sub hd he

def normalizedRep : Trace F →ₗ[ℂ] Chains F :=
  extendL (Hochschild.normalize _).m ∘ₗ cycleRep

lemma normalizedRep_degree {n : Trace F} (g : Morita.Homogeneous w n) :
    (traceComplex F).IsHomogeneous w (normalizedRep n) :=
  BasedComplex.Map.at_m (f := Hochschild.normalize _) (cycleRep_at g)

lemma normalizedRep_closed (n : Trace F) : barD (normalizedRep n) = 0 :=
  (Hochschild.normalize _).sends (barD_cycleRep n)

lemma normalizedRep_normalized (n : Trace F) : Normalized (normalizedRep n) :=
  Hochschild.normalize_positive (cycleRep n)

lemma classMap_normalizedRep (n : Trace F) : classMap (normalizedRep n) = n := by
  have e := (Hochschild.normalize _).h_cls (barD_cycleRep n)
  rw [Hochschild.normalize_id, ←classMap_class (barD_cycleRep n), classMap_cycleRep] at e
  rw [classMap_class (normalizedRep_closed _)]
  exact e.symm

lemma Normalized.barD {d : Chains F} (h : Normalized d) : Normalized (barD d) := by
  rw [← Hochschild.normalize_fixed h, HochschildTrace.barD, extendL_apply, (Hochschild.normalize _).closed']
  exact Hochschild.normalize_positive _

lemma exists_normalized_primitive {d : Chains F} (c : barD d = 0)
    (g : (traceComplex F).IsHomogeneous w d) (p : Normalized d) (h : classMap d = 0) :
    ∃ b : Chains F, (traceComplex F).IsHomogeneous (w-homShift) b ∧ Normalized b ∧ barD b = d := by
  rw [classMap_class c] at h
  exact Hochschild.positive_fill g p h

def barLength : traceComplex F → ℤ
  | .w _ p => p.len

def LengthLE (k : ℤ) (d : Chains F) := SupportedOn d (fun t => barLength t ≤ k)

lemma barLength_bound (d : Chains F) : ∃ k, LengthLE k d := by
  induction d using coefficients_ind' with
  | zero => exact ⟨0,SupportedOn.zero⟩
  | ket t c => exact ⟨barLength t,SupportedOn.smul _ (SupportedOn.basisVec le_rfl)⟩
  | add _ _ ih jh =>
    obtain ⟨i, h⟩ := ih
    obtain ⟨j, g⟩ := jh
    exact ⟨max i j, SupportedOn.add (fun t ht => (h t ht).trans (le_max_left ..))
      (fun t ht => (g t ht).trans (le_max_right ..))⟩

namespace LengthLE
variable {d e : Chains F}

lemma zero : LengthLE k (0 : Chains F) := SupportedOn.zero

lemma add (h : LengthLE k d) (g : LengthLE k e) : LengthLE k (d+e) := SupportedOn.add h g

lemma neg (h : LengthLE k d) : LengthLE k (-d) := SupportedOn.neg h

lemma smul (h : LengthLE k d) (c : ℂ) : LengthLE k (c • d) := SupportedOn.smul c h

lemma mono {j} (h : LengthLE j d) (l : j ≤ k) : LengthLE k d := fun t ht => (h t ht).trans l

lemma vanish (h : LengthLE k d) (l : k < 0) : d = 0 := by
  refine SupportedOn.empty fun t ht => ?_
  have := h t ht
  cases t; unfold barLength at this; dsimp at this; omega

end LengthLE

lemma signedWord_barLength {p : Path A i j} (l : p.len ≤ k) (a : Coefficient F i j) :
    LengthLE k (signedWord F p a) := by
  change LengthLE k (HochschildTrace.barWord F p _)
  rw [barWord_def]
  exact SupportedOn.extend fun _ _ => SupportedOn.basisVec l

lemma signedWord_normalized {p : Path A i j} (l : p.Positive) (a : Coefficient F i j) :
    Normalized (signedWord F p a) := by
  change Normalized (HochschildTrace.barWord F p _)
  rw [barWord_def]
  exact SupportedOn.extend fun _ _ => SupportedOn.basisVec l

@[elab_as_elim] lemma chains_barLength {motive : Chains F → Prop}
    (d : Chains F) (h : LengthLE k d)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (piece : ∀ {i j w} (p : Path A i j), p.len ≤ k →
      ∀ (a : Coefficient F i j), Homogeneous w a → motive (signedWord F p a)) : motive d := by
  refine SupportedOn.ind h motive zero add ?_
  intro z l c
  cases z with
  | w t p =>
    rw [barWord_gen F, smul_smul, ←map_smul]
    exact piece _ l _ ((basisHom_homogeneous t).smul _)

@[elab_as_elim] lemma chains_normalized {motive : Chains F → Prop}
    (d : Chains F) (h : Normalized d)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (piece : ∀ {i j w} (p : Path A i j), p.Positive →
      ∀ (a : Coefficient F i j), Homogeneous w a → motive (signedWord F p a)) : motive d := by
  refine SupportedOn.ind h motive zero add ?_
  intro z l c
  cases z with
  | w t p =>
    rw [barWord_gen F, smul_smul, ←map_smul]
    exact piece _ l _ ((basisHom_homogeneous t).smul _)

def vertical : Chains F →ₗ[ℂ] Chains F := liftWord F fun p a => signedWord F p (differential a)

lemma vertical_signedWord (p : Path A i j) (a : Coefficient F i j) :
    vertical (signedWord F p a) = signedWord F p (differential a) :=
  liftWord_signedWord _ _ _ (by simp [IsLinear]) _

lemma barD_look {d : Chains F} (l : LengthLE k d) :
    LengthLE (k-1) (barD d - vertical d) := by
  refine chains_barLength d l ?_ ?_ ?_
  · rw [map_zero, map_zero, sub_self]; exact LengthLE.zero
  · intro _ _ h g
    rw [map_add, map_add, add_sub_add_comm]
    exact h.add g
  · intro i j w p hp a c
    rw [signedWord_barD F _ c, vertical_signedWord, add_sub_cancel_left]
    exact SupportedOn.smul _ (SupportedOn.extend fun f hf => signedWord_barLength
      (by have := BarFace.length p f hf; omega) _)

lemma barD_nil_eq {a : Coefficient F i i} (h : ClosedHom w a) :
    barD (signedWord F .nil a) = 0 := by
  simp [signedWord_barD F _ h.homogeneous, BarFace.nil, h.closed]

section
variable (n : ∀ j, hom (F (C.generator j)) (U (C.generator j)))

def mapCoefficients := liftWord F fun p a => signedWord U p (n _ ◆ a)

lemma mapCoefficients_signedWord (p : Path A i j) (a : Coefficient F i j) :
    mapCoefficients n (signedWord F p a) = signedWord U p (n _ ◆ a) :=
  liftWord_signedWord _ _ _ (by simp [IsLinear]) _

lemma mapCoefficients_barLength {d : Chains F} (h : LengthLE k d) :
    LengthLE k (mapCoefficients n d) := by
  refine chains_barLength d h (by rw [map_zero]; exact LengthLE.zero)
    (fun _ _ l r => by rw [map_add]; exact l.add r) ?_
  intro _ _ _ p l a _
  rw [mapCoefficients_signedWord]; exact signedWord_barLength l _

lemma mapCoefficients_normalized {d : Chains F} (h : Normalized d) :
    Normalized (mapCoefficients n d) := by
  refine chains_normalized d h (by rw [map_zero]; exact Normalized.zero)
    (fun _ _ l r => by rw [map_add]; exact l.add r) ?_
  intro _ _ _ p l a _
  rw [mapCoefficients_signedWord]; exact signedWord_normalized l _

lemma mapCoefficients_degree (cn : ∀ j, Homogeneous w (n j)) {d : Chains F}
    (g : (traceComplex F).IsHomogeneous v d) :
    (traceComplex U).IsHomogeneous (w+v) (mapCoefficients n d) := by
  refine chains_homogeneous _ d g (by rw [map_zero]; exact BasedComplex.IsHomogeneous.zero)
    (fun _ _ l r => by rw [map_add]; exact BasedComplex.IsHomogeneous.add l r) ?_
  rintro _ _ _ p a ca rfl
  rw [mapCoefficients_signedWord, ←add_assoc]
  exact signedWord_degree _ _ ((cn _).comp ca)

end

lemma basisHom_ne (t : BasisIndex x y) : basisHom t ≠ 0 := by
  intro h
  have := coordinates_basisHom t
  rw [h, map_zero] at this
  apply one_ne_zero (α := ℂ)
  rw [←basisVec_self t, ←this]; rfl

lemma lengthLE_spot (s : PreservesConcentration F) {d : Chains F}
    (g : (traceComplex F).IsHomogeneous w d) :
    SupportedOn d (fun t => barLength t = -w.1) := by
  intro u hu
  rw [←g u hu]
  cases u with
  | w t p =>
    have e : (basisIndexWt t).1 = 0 :=
      by_contradiction fun n => basisHom_ne t ((s _) n (basisHom_homogeneous t))
    change (p.len : ℤ) = -(basisIndexWt t + p.degree).1
    simp [Path.degree, e]

lemma PreservesConcentration.lengthLE (s : PreservesConcentration F) {d : Chains F}
    (g : (traceComplex F).IsHomogeneous w d) :
    LengthLE (-w.1) d := fun t h => (lengthLE_spot s g t h).le

lemma PreservesConcentration.eq_zero_of_length_lt (s : PreservesConcentration F) {d : Chains F}
    (g : (traceComplex F).IsHomogeneous w d)
    (l : LengthLE k d) (h : k < -w.1) : d = 0 :=
  SupportedOn.empty fun t ht => (not_lt_of_ge ((lengthLE_spot s g t ht).ge.trans (l t ht))) h

lemma nil_degree {a : Coefficient F i i} (h : Homogeneous w a) :
    (traceComplex F).IsHomogeneous w (signedWord F .nil a) := by
  have := signedWord_degree F .nil h
  change (traceComplex F).IsHomogeneous (w+0) _ at this
  rwa [add_zero] at this

@[elab_as_elim] lemma chains_degreeZero {motive : Chains F → Prop}
    (d : Chains F) (s : PreservesConcentration F) (g : (traceComplex F).IsHomogeneous 0 d)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (nil : ∀ {i} (a : Coefficient F i i), Homogeneous 0 a → motive (signedWord F .nil a)) :
      motive d := by
  refine chains_homogeneous _ d g zero add ?_
  intro i j w p a c e
  cases p with
  | nil =>
    apply nil
    exact c.retag (by simpa using (show w+0 = 0 from e))
  | cons a' p =>
    have n : w.1 ≠ 0 := by
      have := congrArg Prod.fst e
      change w.1 + -((p.len+1 : ℕ) : ℤ) = 0 at this
      omega
    rwa [s _ n c, map_zero]

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! A lower bound package for static coefficients. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j : I} {x y z : C} {w v s : Degree}
open OAI.Algebra.BigradedComplex (totalDegree)

variable {F U : DGFunctor C C} {k : ℤ}

lemma sum_weight (w v : Algebra.Graded.KoszulDuality.Degree) :
    totalDegree (w+v) = totalDegree w + totalDegree v := by
  simp [totalDegree]; omega

lemma neg_weight (w : Algebra.Graded.KoszulDuality.Degree) : totalDegree (-w) = -totalDegree w := by simp [totalDegree]; omega

/-- Vanishing below an integer height (sum of grades). -/
def VanishesBelow (h : ℤ) (F : DGFunctor C C) :=
  ∀ ⦃w⦄, totalDegree w < h → ∀ ⦃m : Trace F⦄, Morita.Homogeneous w m → m = 0

lemma DeformationRetract.vanishesBelow (r : FunctorRetract w F U) {a b : ℤ} (h : VanishesBelow a U)
    (l : b ≤ a + totalDegree w) : VanishesBelow b F := by
  intro v lt m g
  rw [←r.mapTrans_back m, h (by rw [sum_weight, neg_weight]; omega) (mapTrans_gr r.closed_p g),
    map_zero]

structure TraceVanishing (U : DGFunctor C C) : Prop where
  preservesConcentration : PreservesConcentration U
  negative_chains : ∀ {w} {d : Chains U}, (traceComplex U).IsHomogeneous w d → Normalized d → totalDegree w < 0 → d = 0
  vanishes_off_origin : ∀ {w}, totalDegree w = 0 → w ≠ 0 → ∀ {m : Trace U}, Morita.Homogeneous w m → m = 0

namespace TraceVanishing
variable (q : TraceVanishing U)
include q

lemma vanishesBelow : VanishesBelow 0 U := by
  intro w h m g
  rw [←classMap_normalizedRep m, q.negative_chains (normalizedRep_degree g)
      (normalizedRep_normalized m) h, map_zero]

lemma detect {d : Chains U} (c : barD d = 0)
    (g : (traceComplex U).IsHomogeneous w d) (n : Normalized d) (h : totalDegree w = 0)
      (e : classMap d = 0) :
    d = 0 := by
  obtain ⟨r, gr, nr, rfl⟩ := exists_normalized_primitive c g n e
  rw [q.negative_chains gr nr (by simp [totalDegree, homShift]; unfold totalDegree at h; omega), map_zero]

lemma eq_zero_of_vanishing {d : Chains U} (c : barD d = 0)
    (g : (traceComplex U).IsHomogeneous w d) (n : Normalized d) (h : totalDegree w = 0)
      (ne : w ≠ 0) :
    d = 0 := q.detect c g n h (q.vanishes_off_origin h ne (classMap_gr c g))

lemma normalized_eq {d : Chains U} (c : barD d = 0)
    (g : (traceComplex U).IsHomogeneous 0 d) (n : Normalized d) :
    normalizedRep (classMap d) = d :=
  sub_eq_zero.mp (q.detect (by rw [map_sub, normalizedRep_closed, c, sub_self])
    ((normalizedRep_degree (classMap_gr c g)).sub g) ((normalizedRep_normalized _).sub n) rfl
    (by rw [map_sub,classMap_normalizedRep,sub_self]))

end TraceVanishing

lemma mapTransChains_normalized (a : F ⇉ₛ U) {d : Chains F} (h : Normalized d) :
    Normalized (mapTransChains a d) := by
  refine chains_normalized d h (by rw [map_zero]; exact Normalized.zero)
    (fun _ _ l r => by rw [map_add]; exact l.add r) ?_
  intro _ _ _ p hp b _
  rw [mapTransChains_signedWord]; exact signedWord_normalized hp _

lemma mapTrans_pure {a : F ⇉ₛ U} (h : ClosedHom 0 a) {m : Trace F} (g : Morita.Homogeneous w m) :
    Morita.Homogeneous w (mapTrans a m) := by have := mapTrans_gr h g; rwa [zero_add] at this

section
variable (b : DirectSum (asFunctorObj U) (asFunctorObj U) (asFunctorObj F) (intShift 2))
include b

/-- On heights below 2, reduction to the unshifted summand via inclusion. -/
lemma DirectSum.exists_tracePreimage (h : VanishesBelow 0 U) {m : Trace F}
    (g : Morita.Homogeneous w m) (l : totalDegree w < 2) :
    ∃ n : Trace U, Morita.Homogeneous w n ∧ mapTrans b.i n = m := by
  refine ⟨_, mapTrans_pure b.sp g, ?_⟩
  have e := b.mapTrans_span m
  rw [h (by rw [sum_weight, neg_weight]; change -2+_ < 0;omega) (mapTrans_gr b.sq g),
    map_zero, add_zero] at e
  exact e

lemma DirectSum.low_detect (n : Trace U) (e : mapTrans b.i n = 0) : n = 0 := by
  rw [←mapTrans_id n, show idTrans U = _ from b.pi.symm,
    mapTrans_comp b.sp b.inclusion_closed, e, map_zero]

lemma DirectSum.traceVanishing (s : PreservesConcentration F) (q : TraceVanishing U) :
    TraceVanishing F where
  preservesConcentration := s
  negative_chains {w d} g n l := by
    rw [←mapTransChains_id d, show idTrans F = _ from b.span.symm, mapTransChains_add,
        mapTransChains_comp, mapTransChains_comp,
      q.negative_chains (mapTransChains_pure b.deg_p g) (mapTransChains_normalized _ n) l,
      q.negative_chains (mapTransChains_homogeneous b.deg_q g) (mapTransChains_normalized _ n)
        (by rw [sum_weight, neg_weight]; change -2+_ < 0;omega),
      map_zero, map_zero, zero_add]
  vanishes_off_origin {w} h ne _ g := by
    obtain ⟨n, gn, rfl⟩ := b.exists_tracePreimage q.vanishesBelow g (by omega)
    rw [q.vanishes_off_origin h ne gn, map_zero]

end

lemma generator_negative_eq_zero {a : hom (C.generator i) (C.generator j)} (c : Homogeneous w a)
    (h : totalDegree w < 0) : a = 0 := by
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective a
  rw [show u = 0 from SupportedOn.empty fun t ht => by
    rw [← C.degreeIff.mp c t ht] at h
    simp [totalDegree] at h
    exact (not_lt_of_ge (A.nonneg _)) h, map_zero]

lemma scalarEnd_generator {a : hom (C.generator i) (C.generator i)} (c : Homogeneous 0 a) :
    ∃ k : ℂ, a = k • id _ := by
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective a
  refine ⟨u (A.one i), ?_⟩
  rw [←C.map_one, ←map_smul]
  apply congrArg C.homEquiv
  ext t
  by_cases h : A.one i = t
  · subst t; simp
  · simp [h]
    by_contra n
    exact h (A.unique _ (congrArg Prod.snd (C.degreeIff.mp c t n))).symm

lemma traceVanishing_idFunctor (C : BasedCompletion A)
    (h : ∀ {w}, totalDegree w = 0 → w ≠ 0 → ∀ {m : Trace (idFunctor C)}, Morita.Homogeneous w m →
        m = 0) :
    TraceVanishing (idFunctor C) where
  vanishes_off_origin := h
  preservesConcentration := PreservesConcentration.idFunctor C
  negative_chains g n l := by
    refine SupportedOn.empty fun u hu => ?_
    rw [←g u hu] at l
    cases u with
    | w t p =>
      change totalDegree (basisIndexWt t + p.degree) < 0 at l
      rw [sum_weight] at l
      have : 0 ≤ totalDegree p.degree := by
        have := p.len_le_intDegree (n _ hu)
        simp [totalDegree, Path.degree]
        omega
      exact basisHom_ne t (generator_negative_eq_zero (basisHom_homogeneous t) (by omega))

/-- The length-zero class of a settled identity. -/
def idClass (x : C) : Trace (idFunctor C) := traceClass (idFunctor C) (id x)

lemma idClass_gr (s : Concentrated x) : Morita.Homogeneous 0 (idClass x) :=
  traceClass_at s (ClosedHom.id _)

lemma idClass_same {q} (sx : Concentrated x) (sy : Concentrated y)
    (r : ShiftedIso (intShift q) x y) : idClass x = idClass y := by
  rw [idClass, idClass, ←r.right_inv, ←r.left_inv]
  exact traceClass_turn (F := idFunctor C) sy sx r.closed_i r.p

/-- Ground classes are generated by the vertices. -/
@[elab_as_elim] lemma degreeZero_trace_induction {motive : Trace (idFunctor C) → Prop}
    (m : Trace (idFunctor C)) (g : Morita.Homogeneous 0 m)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ (c : ℂ) u, motive u → motive (c • u))
    (vertex : ∀ i, motive (idClass (C.generator i))) : motive m := by
  rw [←classMap_normalizedRep m]
  refine chains_degreeZero _ (PreservesConcentration.idFunctor C) (normalizedRep_degree g)
    (by rwa [map_zero]) ?_ ?_
  · exact fun _ _ l r => by rw [map_add]; exact add _ _ l r
  · intro i a c
    obtain ⟨k, rfl⟩ := scalarEnd_generator c
    rw [map_smul, map_smul, ←traceClass_vertex (F := idFunctor C) (ClosedHom.id _)]
    exact smul _ _ (vertex i)

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
