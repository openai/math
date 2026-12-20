module

public import OAI.AlgebraicGeometry.Foundations.RegularSection
public import OAI.AlgebraicGeometry.IdealSheaf.Sections

/-!
# Effective Cartier divisors

Properties of `IsCartier` needed for blowups. None require Noetherian hypotheses.

* The condition is local and stable under flat pullback.
* A product is Cartier iff both factors are.
* Cartier ideals satisfy the cancellation rule for ideals, e.g. `I * J = I * K ↔ J = K`
  if `I` is Cartier (without needing any global equations).
* The complement of an effective Cartier divisor is affine over the base and
  schematically dense. Its schematic density after pullback is the criterion
  for preserving Cartier.
-/

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.IdealSheaf

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.IdealSheafData

open OAI.RingTheory.FlatIdeal (map_mem_nonZeroDivisors)

variable {X Y : Scheme.{u}} {I J : X.IdealSheafData} {x : X} {y : Y}

/-- An ideal sheaf defines an effective Cartier divisor when locally generated
by a nonzerodivisor. -/
def IsCartier (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ a : Γ(X, U), a ∈ nonZeroDivisors _ ∧ I.ideal U = Ideal.span {a}

/-- Effective Cartier near the point. -/
def IsCartierAt (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ a : Γ(X, U), a ∈ nonZeroDivisors _ ∧ I.ideal U = Ideal.span {a}

theorem isCartier_iff_forall : IsCartier I ↔ ∀ x, IsCartierAt I x := Iff.rfl

theorem IsCartier.isCartierAt (h : IsCartier I) (x : X) : IsCartierAt I x := h x

private theorem refineAffine (O : X.Opens) (hx : x ∈ O) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ O := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, h⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  exact ⟨⟨U, hU⟩, hxU, h⟩

theorem IsCartierAt.comap (f : Y ⟶ X) [Flat f] (h : IsCartierAt I (f y)) :
    IsCartierAt (I.comap f) y := by
  obtain ⟨U, hU, a, ha, e⟩ := h
  obtain ⟨V, hy, hV⟩ := refineAffine (f ⁻¹ᵁ U.1) (x := y) hU
  refine ⟨V, hy, _, map_mem_nonZeroDivisors (f.flat_appLE U.2 V.2 hV) ha, ?_⟩
  rw [ideal_comap I f U V hV, e, Ideal.map_span, Set.image_singleton]

theorem IsCartier.comap (h : IsCartier I) (f : Y ⟶ X) [Flat f] :
    IsCartier (I.comap f) :=
  fun _ ↦ IsCartierAt.comap f (h _)

theorem isCartierAt_comap_of_isOpenImmersion (f : Y ⟶ X) [IsOpenImmersion f] :
    IsCartierAt (I.comap f) y ↔ IsCartierAt I (f y) := by
  refine ⟨?_, IsCartierAt.comap f⟩
  rintro ⟨U, hU, a, ha, e⟩
  have hb : Function.Bijective (f.appIso U.1).inv.hom :=
    ConcreteCategory.bijective_of_isIso _
  refine ⟨⟨_, U.2.image_of_isOpenImmersion f⟩, ⟨_, hU, rfl⟩, _,
    map_mem_nonZeroDivisors (RingHom.Flat.of_bijective hb) ha, ?_⟩
  refine (Ideal.map_comap_of_surjective _ hb.surjective _).symm.trans ?_
  rw [← ideal_comap_of_isOpenImmersion,
    e, Ideal.map_span, Set.image_singleton]

theorem isCartier_iff_of_openCover (𝒰 : X.OpenCover) :
    IsCartier I ↔ ∀ i, IsCartier (I.comap (𝒰.f i)) := by
  refine ⟨fun h i ↦ h.comap _, fun h x ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact (isCartierAt_comap_of_isOpenImmersion _).mp (h i y)

theorem isCartier_top : IsCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU⟩ := exists_mem_affineOpens x
  exact ⟨U, hU, 1, one_mem _, by simp⟩

theorem isCartier_one : IsCartier (1 : X.IdealSheafData) := isCartier_top

section ProdRing
variable {R : Type*} [CommRing R] {A B : Ideal R} {t : R}

-- At a prime choose `a * b` in `A * B` which generates modulo `P * A * B`.
private theorem factor_aux
    (h : A * B = Ideal.span {t}) (ht : t ∈ nonZeroDivisors R) {P : Ideal R} (hP : P ≠ ⊤) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ s ∉ P, a * b = t * s := by
  have h' : ¬ A * B ≤ Ideal.span {t} * P := by
    rw [h, Ideal.span_singleton_le_iff_mem]
    intro htP
    obtain ⟨s, hs, e⟩ := Ideal.mem_span_singleton_mul.mp htP
    have h1 : s = 1 := (mul_cancel_left_mem_nonZeroDivisors ht).mp (by rwa [mul_one])
    exact hP ((Ideal.eq_top_iff_one _).mpr (h1 ▸ hs))
  rw [Ideal.mul_le] at h'
  push Not at h'
  obtain ⟨a, ha, b, hb, hab⟩ := h'
  have : a * b ∈ Ideal.span {t} := h ▸ Ideal.mul_mem_mul ha hb
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.mp this
  exact ⟨a, ha, b, hb, s, fun hs ↦ hab (Ideal.mem_span_singleton_mul.mpr ⟨_, hs, e.symm⟩), e⟩

-- On inverting `s`, that `a` generates `A`.
private theorem factor_left (h : A * B = Ideal.span {t}) (ht : t ∈ nonZeroDivisors R)
    {a b s : R} (ha : a ∈ A) (hb : b ∈ B) (hs : IsUnit s) (e : a * b = t * s) :
    a ∈ nonZeroDivisors R ∧ A = Ideal.span {a} := by
  have hab : a * b ∈ nonZeroDivisors R := e.symm ▸ mul_mem ht hs.mem_nonZeroDivisors
  obtain ⟨ha', hb'⟩ := mul_mem_nonZeroDivisors.mp hab
  refine ⟨ha', le_antisymm ?_ (by rwa [Ideal.span_singleton_le_iff_mem])⟩
  intro x hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
    (show x * b ∈ Ideal.span {t} from h ▸ Ideal.mul_mem_mul hx hb)
  refine Ideal.mem_span_singleton.mpr (hs.dvd_mul_right.mp ⟨y, ?_⟩)
  apply (mul_cancel_right_mem_nonZeroDivisors hb').mp
  rw [mul_right_comm, hy, mul_right_comm t, ← e, mul_right_comm a]

end ProdRing

private theorem flat_res {U V : X.affineOpens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op).hom.Flat := by
  exact Scheme.Hom.flat_appLE (𝟙 X) U.2 V.2 h

theorem IsCartierAt.of_mul_left (h : IsCartierAt (I * J) x) : IsCartierAt I x := by
  obtain ⟨U, hx, t, ht, e⟩ := h
  change I.ideal U * J.ideal U = _ at e
  let P := Ideal.comap (X.presheaf.germ U.1 x hx).hom (IsLocalRing.maximalIdeal _)
  have hP : P ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, b, hb, s, hs, hab⟩ := factor_aux e ht hP
  let V : X.affineOpens := ⟨_, U.2.basicOpen s⟩
  have hxV : x ∈ V.1 := (X.mem_basicOpen s x hx).mpr (Classical.byContradiction hs)
  have hV : V ≤ U := X.basicOpen_le s
  let f : Γ(X, U) →+* Γ(X, V) :=
    (X.presheaf.map (homOfLE (show V.1 ≤ U.1 from hV)).op).hom
  have et : I.ideal V * J.ideal V = Ideal.span {f t} := by
    rw [← I.map_ideal hV, ← J.map_ideal hV, ← Ideal.map_mul, e, Ideal.map_span, Set.image_singleton]
    rfl
  have hs' : IsUnit (f s) := X.toRingedSpace.isUnit_res_basicOpen s
  have ha' : f a ∈ I.ideal V := I.ideal_le_comap_ideal hV ha
  have hb' : f b ∈ J.ideal V := J.ideal_le_comap_ideal hV hb
  exact ⟨V, hxV, f a, factor_left et (map_mem_nonZeroDivisors (flat_res hV) ht)
    ha' hb' hs' (by rw [← map_mul, hab, map_mul])⟩

private theorem refineEq {U V : X.affineOpens} (h : V ≤ U) {a : Γ(X, U)}
    (ha : a ∈ nonZeroDivisors _) (e : I.ideal U = Ideal.span {a}) :
    ∃ b : Γ(X, V), b ∈ nonZeroDivisors _ ∧ I.ideal V = Ideal.span {b} := by
  refine ⟨_, map_mem_nonZeroDivisors (flat_res h) ha, ?_⟩
  rw [← I.map_ideal h, e, Ideal.map_span, Set.image_singleton]
  rfl

theorem IsCartierAt.mul (h : IsCartierAt I x) (h' : IsCartierAt J x) :
    IsCartierAt (I * J) x := by
  obtain ⟨U, hxU, a, ha, e⟩ := h
  obtain ⟨V, hxV, b, hb, e'⟩ := h'
  obtain ⟨W, hxW, hW⟩ := refineAffine (x := x) (U.1 ⊓ V.1) ⟨hxU, hxV⟩
  obtain ⟨a, ha, e⟩ := refineEq (V := W) (hW.trans inf_le_left) ha e
  obtain ⟨b, hb, e'⟩ := refineEq (V := W) (hW.trans inf_le_right) hb e'
  refine ⟨W, hxW, a * b, mul_mem ha hb, ?_⟩
  rw [ideal_mul, Pi.mul_apply, e, e', Ideal.span_singleton_mul_span_singleton]

theorem isCartierAt_mul :
    IsCartierAt (I * J) x ↔ IsCartierAt I x ∧ IsCartierAt J x := by
  refine ⟨fun h ↦ ⟨h.of_mul_left, ?_⟩, fun h ↦ h.1.mul h.2⟩
  rw [mul_comm] at h
  exact h.of_mul_left

theorem isCartier_mul :
    IsCartier (I * J) ↔ IsCartier I ∧ IsCartier J := by
  simp_rw [isCartier_iff_forall, isCartierAt_mul, forall_and]

theorem IsCartier.mul (h : IsCartier I) (h' : IsCartier J) :
    IsCartier (I * J) :=
  isCartier_mul.mpr ⟨h, h'⟩

theorem isCartier_pow {n : ℕ} (hn : n ≠ 0) :
    IsCartier (I ^ n) ↔ IsCartier I := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n; rw [pow_one]
    rw [pow_succ, isCartier_mul, ih hn', and_self]

theorem IsCartier.pow (h : IsCartier I) (n : ℕ) : IsCartier (I ^ n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero]; exact isCartier_one
  exact (isCartier_pow hn).mpr h

theorem isCartier_prod {ι : Type*} (s : Finset ι) (A : ι → X.IdealSheafData) :
    IsCartier (∏ i ∈ s, A i) ↔ ∀ i ∈ s, IsCartier (A i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [isCartier_mul, isCartier_top]

private theorem le_of_local (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ I.ideal U ≤ J.ideal U) :
    I ≤ J := by
  choose U hU hIJ using h
  exact le_of_iSup_eq_top U (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨_, hU x⟩) hIJ

theorem IsCartier.mul_le_mul_iff {K : X.IdealSheafData} (h : IsCartier I) :
    I * J ≤ I * K ↔ J ≤ K := by
  refine ⟨fun hle ↦ le_of_local fun x ↦ ?_, fun hle U ↦ Ideal.mul_mono le_rfl (hle U)⟩
  obtain ⟨U, hx, a, ha, e⟩ := h x
  refine ⟨U, hx, ?_⟩
  have h' : I.ideal U * J.ideal U ≤ I.ideal U * K.ideal U := hle U
  rw [e] at h'
  intro b hb
  obtain ⟨c, hc, ec⟩ := Ideal.mem_span_singleton_mul.mp
    (h' (Ideal.mem_span_singleton_mul.mpr ⟨b, hb, rfl⟩))
  exact (mul_cancel_left_mem_nonZeroDivisors ha).mp ec ▸ hc

theorem IsCartier.mul_eq_mul_iff {K : X.IdealSheafData} (h : IsCartier I) :
    I * J = I * K ↔ J = K := by
  simp only [le_antisymm_iff, h.mul_le_mul_iff]

section Density

theorem basicOpen_of_span {U : X.affineOpens} {a : Γ(X, U)}
    (e : I.ideal U = Ideal.span {a}) :
    I.support.compl ⊓ U.1 = X.basicOpen a := by
  ext x
  change (x ∉ I.support ∧ x ∈ U.1) ↔ x ∈ X.basicOpen a
  by_cases hx : x ∈ U.1
  · rw [mem_support_iff_of_mem hx, e, X.zeroLocus_span, X.zeroLocus_singleton,
      Set.mem_compl_iff, not_not, and_iff_left hx]
    rfl
  · exact ⟨fun h ↦ (hx h.2).elim, fun h ↦ (hx (X.basicOpen_le _ h)).elim⟩

private theorem res_inj_iff_basicOpen {U : X.affineOpens} (a : Γ(X, U)) {V : X.Opens}
    (h : V ≤ U.1) (e : V = X.basicOpen a) :
    Function.Injective (X.presheaf.map (homOfLE h).op) ↔ a ∈ nonZeroDivisors _ := by
  subst V
  have := U.2.isLocalization_basicOpen a
  change Function.Injective (algebraMap Γ(X, U) Γ(X, X.basicOpen a)) ↔ _
  rw [IsLocalization.injective_iff_isRegular (Submonoid.powers a),
    ← isRegular_iff_mem_nonZeroDivisors]
  constructor
  · exact fun h ↦ h ⟨a, Submonoid.mem_powers _⟩
  · rintro ha ⟨_, n, rfl⟩
    exact ha.pow _

private theorem compl_app_inj_iff {U : X.affineOpens} {a : Γ(X, U)}
    (e : I.ideal U = Ideal.span {a}) :
    Function.Injective ((Scheme.Opens.ι I.support.compl).app U.1) ↔ a ∈ nonZeroDivisors _ := by
  rw [Scheme.Opens.ι_app]
  exact res_inj_iff_basicOpen a _ (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact basicOpen_of_span e)

theorem isAffineHom_compl_of_locallyPrincipal (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ a : Γ(X, U), I.ideal U = Ideal.span {a}) :
    IsAffineHom (Scheme.Opens.ι I.support.compl) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨U, hx, a, e⟩ := h x
  refine ⟨U.1, hx, U.2, ?_⟩
  rw [← (Scheme.Opens.ι I.support.compl).isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, basicOpen_of_span e]
  exact U.2.basicOpen a

theorem IsCartier.isAffineHom (h : IsCartier I) : IsAffineHom (Scheme.Opens.ι I.support.compl) := by
  apply isAffineHom_compl_of_locallyPrincipal
  intro x
  obtain ⟨U, hx, a, _, e⟩ := h x
  exact ⟨U, hx, a, e⟩

theorem IsCartier.quasiCompact (h : IsCartier I) : QuasiCompact (Scheme.Opens.ι I.support.compl) := by
  have := h.isAffineHom
  infer_instance

theorem IsCartier.isSchemeTheoreticallyDominant (h : IsCartier I) :
    IsSchemeTheoreticallyDominant (Scheme.Opens.ι I.support.compl) := by
  have := h.quasiCompact
  constructor
  apply bot_unique
  apply le_of_local
  intro x
  obtain ⟨U, hx, a, ha, e⟩ := h x
  refine ⟨U, hx, ?_⟩
  rw [Scheme.Hom.ker_apply, ideal_bot, Pi.bot_apply, le_bot_iff,
    ← RingHom.injective_iff_ker_eq_bot]
  exact (compl_app_inj_iff e).mpr ha

theorem IsCartier.dense (h : IsCartier I) : Dense (I.support.compl : Set X) := by
  have := h.quasiCompact
  have := h.isSchemeTheoreticallyDominant
  refine (Scheme.Opens.ι I.support.compl).denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  exact x.property

theorem isCartier_iff_of_locallyPrincipal (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ a : Γ(X, U), I.ideal U = Ideal.span {a}) :
    IsCartier I ↔ IsSchemeTheoreticallyDominant (Scheme.Opens.ι I.support.compl) := by
  have := isAffineHom_compl_of_locallyPrincipal h
  refine ⟨IsCartier.isSchemeTheoreticallyDominant, fun _ x ↦ ?_⟩
  obtain ⟨U, hx, a, e⟩ := h x
  exact ⟨U, hx, a, (compl_app_inj_iff e).mp (Scheme.Hom.app_injective _ _), e⟩

theorem IsCartier.comap_iff (h : IsCartier I) (f : Y ⟶ X) :
    IsCartier (I.comap f) ↔
    IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I.comap f).support.compl) := by
  apply isCartier_iff_of_locallyPrincipal
  intro y
  obtain ⟨U, hU, a, _, e⟩ := h (f y)
  obtain ⟨V, hy, hV⟩ := refineAffine (f ⁻¹ᵁ U.1) (x := y) hU
  refine ⟨V, hy, f.appLE _ _ hV a, ?_⟩
  rw [ideal_comap I f U V hV, e, Ideal.map_span, Set.image_singleton]

theorem IsCartier.comap_iff_preimage (h : IsCartier I) (f : Y ⟶ X) :
    IsCartier (I.comap f) ↔
    IsSchemeTheoreticallyDominant (Scheme.Opens.ι (f ⁻¹ᵁ I.support.compl)) := by
  rw [h.comap_iff f, support_comap]
  rfl

theorem IsCartier.mem_nonZeroDivisors (h : IsCartier I)
    {U : X.affineOpens} {a : Γ(X, U)} (e : I.ideal U = Ideal.span {a}) :
    a ∈ nonZeroDivisors _ := by
  have := h.quasiCompact
  have := h.isSchemeTheoreticallyDominant
  exact (compl_app_inj_iff e).mp (Scheme.Hom.app_injective _ _)

end Density

/-! ## Principal ideal sheaves -/

/-- A principal ideal sheaf is Cartier exactly when its generator is a
nonzerodivisor in every stalk. -/
lemma isCartier_principal_iff {s : Γ(X, ⊤)} :
    IsCartier (principal s) ↔ Foundations.IsRegularSection s := by
  constructor
  · intro h x
    obtain ⟨U, hx⟩ := exists_mem_affineOpens x
    have hs := h.mem_nonZeroDivisors (ideal_principal s U)
    have ht := (Foundations.mem_nonZeroDivisors_affine U.property).mp hs x hx
    rw [← X.presheaf.germ_res_apply (homOfLE (le_top : U.val ≤ ⊤)) x hx]
    exact ht
  · intro h x
    obtain ⟨U, hx⟩ := exists_mem_affineOpens x
    exact ⟨U, hx, _, h.mem_res U.val, ideal_principal s U⟩

end OAI.AlgebraicGeometry.IdealSheaf
