import OAI.Algebra.ArcAlgebra.HochschildPurity
import OAI.Algebra.ArcAlgebra.MatchingBasis
import OAI.Algebra.ArcAlgebra.RankInduction
import OAI.Algebra.Graded.KoszulDuality.HochschildComparison
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration

/-!
The linear resolution and the rank filtration prove Koszulity and Hochschild purity for balanced
words. The matching category embeds as a full subcategory.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function
open HomologyCategory Graded.KoszulDuality

variable {I : Type} {C : PositiveCategory I} {D : HomologyCategory} {v x y : I} {P : I → D}

/-- `PositiveCategory` coordinates on a family of objects. -/
structure BasisModel (C : PositiveCategory I) (P : I → D) where
  give : ∀ {i j}, Coefficients (C.A i j) →ₗ[ℂ] D.h (P j) (P i)
  bij (i j) : Bijective (give (i := i) (j := j))
  gr {i j} (a : C.A i j) : Morita.Homogeneous (intShift (C.q a)) (give ⌜a⌝)
  comp {i j k} (a : C.A i j) (b : C.A j k) :
    give (C.comp a b) = give ⌜a⌝ ⋇ give ⌜b⌝
  unit (i) : give ⌜C.one i⌝ = D.one (P i)

lemma BasisModel.compose_single_left (p : BasisModel C P) (A : C.A x v)
    (h : Coefficients (C.A v y)) :
    p.give ⌜A⌝ ⋇ p.give h = p.give (Graded.KoszulDuality.extend h (C.comp A)) := by
  induction h using coefficients_ind <;> simp [*, p.comp]

/-- Right orthogonal to negative shifts. -/
def NonnegativeHoms (P : I → D) (W : D) :=
  ∀ {i} {d : BigradedComplex.Degree} {a : D.h (P i) W}, d.1 < 0 → Morita.Homogeneous d a → a = 0

variable {p : BasisModel C P} {X Y Z W : D} {d : BigradedComplex.Degree}

lemma nonnegativeHoms_of_surjective (p : BasisModel C P) (u : D.h (P x) X)
    (gu : Morita.Homogeneous 0 u)
    (sur : ∀ {y} (a : D.h (P y) X), ∃ h, u ⋇ p.give h = a) :
    NonnegativeHoms P X := by
  intro i d a lt ga
  rw [←(D.c ..).coh.cx.mem_component.mp ga]
  obtain ⟨h, rfl⟩ := sur a
  clear ga
  induction h using coefficients_ind with
  | ket b =>
    apply (D.c ..).coh.cx.proj_eq_zero_of_ne _ (D.gr gu (p.gr b))
    intro e
    rw [e] at lt
    simp [intShift] at lt
  | zero => simp
  | add => simp [*]
  | smul => simp [*]

structure MaskedQuotient (p : BasisModel C P) (T : Mask C x) (u : D.h (P x) X) : Prop where
  gr : Morita.Homogeneous 0 u
  sur {j} (a : D.h (P j) X) : ∃ h, u ⋇ p.give h = a
  ker {j} (h : Coefficients (C.A x j)) : u ⋇ p.give h = 0 ↔ VanishesOn T h
  inj {W : D} (w : NonnegativeHoms P W) {d : BigradedComplex.Degree} {a : D.h X W} :
    d.1 ≤ 0 → Morita.Homogeneous d a → a ⋇ u = 0 → a = 0
  extend {W : D} (w : NonnegativeHoms P W) {d : BigradedComplex.Degree} {a : D.h (P x) W} :
    d.1 ≤ 0 → Morita.Homogeneous d a → (∀ {j} (h : Coefficients (C.A x j)), VanishesOn T h → a ⋇ p.give h = 0) →
      ∃ f : D.h X W, Morita.Homogeneous d f ∧ f ⋇ u = a

namespace MaskedQuotient

variable {T B : Mask C x} {U : Mask C v} {A : C.A x v}
variable {b : D.h (P x) Y} {u : D.h (P v) X}

lemma start (full : ∀ y a, T y a) : MaskedQuotient p T (D.one (P x)) := by
  refine ⟨D.gr_one _, ?_, ?_, ?_, ?_⟩
  · intro y a
    obtain ⟨h, rfl⟩ := (p.bij _ _).2 a
    exact ⟨h, D.left _⟩
  · intro y h
    rw [D.left, map_eq_zero_iff _ (p.bij _ _).1]
    exact ⟨by rintro rfl; exact SupportedOn.zero, fun e => Finsupp.ext (fun _ => e.eq (full ..))⟩
  · intro W _ d a _ _
    rw [D.right]
    exact id
  · intro W w d a _ ga _
    exact ⟨_, ga, D.right _⟩

lemma nonnegativeHoms (l : MaskedQuotient p U u) : NonnegativeHoms P X :=
  nonnegativeHoms_of_surjective p u l.gr l.sur

lemma below (l : MaskedQuotient p U u) (w : NonnegativeHoms P W)
    {a : D.h X W} (lt : d.1 < 0) (ga : Morita.Homogeneous d a) : a = 0 :=
  l.inj w lt.le ga (w (by simpa) (D.gr ga l.gr))

lemma basisLift (lock : PivotStep A U T B)
    (s : MaskedQuotient p U u) (r : MaskedQuotient p T b) :
    ∃ f : D.h X Y, Morita.Homogeneous (intShift (C.q A)) f ∧ f ⋇ u = b ⋇ p.give ⌜A⌝ := by
  apply s.extend r.nonnegativeHoms le_rfl (by simpa using D.gr r.gr (p.gr A))
  intro j h dry
  rw [D.assoc, p.compose_single_left, r.ker, lock.vanishesOn_comp_iff]
  exact dry

lemma lift (lock : PivotStep A U T B)
    (s : MaskedQuotient p U u) (r : MaskedQuotient p T b)
    {f : D.h X Y} {g : D.h Y Z} {k : D.h Z X}
    (eq : f ⋇ u = b ⋇ p.give ⌜A⌝)
    (l : ExactTriangle (intShift (C.q A)) 0 (step - intShift (C.q A)) f g k) :
    MaskedQuotient p B (g ⋇ b) := by
  have slide {j} (h : Coefficients (C.A v j)) :
      push f (P j) (u ⋇ p.give h) = b ⋇ p.give (Graded.KoszulDuality.extend h (C.comp A)) := by
    rw [push_app, ←D.assoc, eq, D.assoc, p.compose_single_left]
  have onto (j) : Surjective (push g (P j)) := by
    apply surjective_of_exact (l.postcompose _)
    intro a ha
    obtain ⟨h, rfl⟩ := s.sur a
    rwa [slide, r.ker, lock.vanishesOn_comp_iff, ←s.ker] at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using D.gr l.second_degree r.gr
  · intro j a
    obtain ⟨a', rfl⟩ := onto j a
    obtain ⟨h, rfl⟩ := r.sur a'
    exact ⟨h, D.assoc ..⟩
  · intro j h
    have sub (h' : Coefficients (C.A v j)) :
        VanishesOn T (h - Graded.KoszulDuality.extend h' (C.comp A)) ↔
          push f (P j) (u ⋇ p.give h') = b ⋇ p.give h := by
      rw [←r.ker, map_sub, map_sub, sub_eq_zero, eq_comm, slide]
    rw [D.assoc, ←push_app, (l.postcompose _).fg.exact, lock.pass]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨h', rfl⟩ := s.sur a
      exact ⟨h', (sub h').mpr ha⟩
    · rintro ⟨h', hh⟩
      exact ⟨_, (sub h').mp hh⟩
  · intro W w d a le ga ab
    have ag : pre g W a = 0 := by
      rw [pre_app]
      exact r.inj w le (by simpa using D.gr ga l.second_degree) (by rwa [D.assoc])
    obtain ⟨a', ga', rfl⟩ :=
      (l.precompose W).hf.graded (d := d-(step-intShift (C.q A))) (by simpa) ag
    rw [s.below w _ ga', map_zero]
    simp [step, intShift]; omega
  · intro W w d a le ga ann
    obtain ⟨a', ga', rfl⟩ := r.extend w le ga (fun _ h => ann _ (h.submask lock.sub))
    have z : pre f W a' = 0 := by
      rw [pre_app]
      apply s.inj w _ (D.gr ga' l.first_degree)
      · rw [D.assoc, eq, ←D.assoc]
        exact ann _ lock.cleared_A
      · simpa [intShift] using le
    obtain ⟨a'', ga'', rfl⟩ := (l.precompose W).fg.graded_zero ga' z
    exact ⟨a'', ga'', by rw [pre_app, D.assoc]⟩

end MaskedQuotient

variable {T : Mask C x}

lemma MaskResolution.maskedQuotient {L} (h : MaskResolution C L x T)
    (deep : HasCones D) (p : BasisModel C P) :
    ∃ X, ∃ u : D.h (P x) X, MaskedQuotient p T u ∧
      ∀ r, L = linearShift r → RankExtension r P x u := by
  induction h with
  | base full =>
    exact ⟨_, _, MaskedQuotient.start full, fun _ _ => RankExtension.start⟩
  | node A cost _ _ lock ih ih' =>
    obtain ⟨_, _, s, o⟩ := ih
    obtain ⟨_, _, s', o'⟩ := ih'
    obtain ⟨_, gf, eq⟩ := MaskedQuotient.basisLift lock s s'
    obtain ⟨_, _, _, l⟩ := deep.cone gf
    refine ⟨_, _, MaskedQuotient.lift lock s s' eq l, ?_⟩
    intro r e
    subst L
    exact (o r rfl).splitCycle (o' r rfl) cost.1 l (by rw [cost.2]; rfl)

variable {u : D.h (P x) X}

lemma MaskedQuotient.nonzero (s : MaskedQuotient p T u) (one : T x (C.one x)) : u ≠ 0 := by
  have := s.ker ⌜C.one x⌝
  rw [p.unit, D.right, vanishesOn_basisVec] at this
  exact fun e => this.mp e one

lemma MaskedQuotient.spans (s : MaskedQuotient p T u) (only : ∀ a, T x a → C.q a = 0)
    (v : D.h (P x) X) : ∃ c : ℂ, v = c • u := by
  obtain ⟨h, rfl⟩ := s.sur v
  refine ⟨h (C.one x), ?_⟩
  have d : VanishesOn T (h - h (C.one x) • ⌜C.one x⌝) := by
    intro a ne ha
    obtain rfl := C.unique a (only _ ha)
    simp at ne
  rwa [←s.ker, map_sub, map_smul, p.unit, map_sub, map_smul, D.right, sub_eq_zero] at d

lemma MaskedQuotient.none (s : MaskedQuotient p T u) (only : ∀ a, T y a → C.q a = 0)
    (ne : y ≠ x) : Subsingleton (D.h (P y) X) := by
  have z (v : D.h (P y) X) : v = 0 := by
    obtain ⟨_, rfl⟩ := s.sur v
    exact (s.ker _).mpr (fun a _ ha => ne (C.homologyIso a (only a ha)).symm)
  exact ⟨fun a b => (z a).trans (z b).symm⟩

lemma exists_rankExtensions {r} (H : ∀ x, ∃ T, LinearResolution C r x T)
    (deep : HasCones D) (p : BasisModel C P) :
    Nonempty (RankExtensions r P) := by
  choose T h using H
  choose Q lift s o using fun i => (h i).tree.maskedQuotient deep p
  have only (i j) (le : r j ≤ r i) a (ha : T i j a) : C.q a = 0 :=
    not_not.mp (fun ne => le.not_gt ((h i).rank_lt _ ha ne))
  exact ⟨⟨Q, lift, fun i => o i r rfl, fun i => (s i).gr,
    fun i => (s i).nonzero (h i).unit,
    fun i => (s i).spans (only i i le_rfl),
    fun {_ _} le => (s _).none (only _ _ le)⟩⟩

lemma MaskedQuotient.single (s : MaskedQuotient p (unitMask C x) u) (y) :
    Geometry.ExoticSphere.JetBounds.SimplePairing y x (D.c (P y) X) := by
  refine ⟨s.none (fun _ h => h), ?_⟩
  rintro rfl
  exact ⟨u, s.gr, s.nonzero (C.qone _), s.spans (fun _ h => h)⟩

lemma finiteDiagonal_single {V : Cochain} (h : Geometry.ExoticSphere.JetBounds.SimplePairing y x
      V) :
    FiniteDiagonal V := by
  by_cases he : y = x
  · obtain ⟨_, hu, _, sp⟩ := h.2 he
    exact .ray hu sp
  · exact .nil (h.1 he)

theorem pivotStep_koszul [Finite I] [∀ x y, Finite (C.A x y)]
    {r} (H : ∀ x, ∃ T, LinearResolution C r x T)
    (deep : HasCones D) (detect : Detects P)
    (p : BasisModel C P) (p' : BasisModel (D := D.op) C P) :
    ∃ S : I → D, (∀ i j, Geometry.ExoticSphere.JetBounds.SimplePairing i j (D.c (P i) (S j))) ∧
      ∀ i j, FiniteDiagonal (D.c (S i) (S j)) := by
  obtain ⟨L⟩ := exists_rankExtensions H deep.op p'
  obtain ⟨R⟩ := exists_rankExtensions H deep p
  choose S u s _ using fun i => (linearResolution_unitMask H i).maskedQuotient deep p
  have e (i j) : FiniteDiagonal (D.c (P j) (S i)) := finiteDiagonal_single ((s i).single j)
  exact ⟨S, fun i j => (s j).single i,
    fun i j => diagonalHoms L R deep detect (e i) (e j)⟩

end

end OAI.Algebra.ArcAlgebra

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG
open HomologyCategory Graded.KoszulDuality

variable {I : Type} {C : PositiveCategory I} {A : Morita.IndexedCategory I} {i j : I}

lemma hull_detects (L : Morita.PerfectHull A) : Detects (D := ofDG L.category) L.includeObj := by
  intro X low Y
  have h : Subsingleton (L.category.cohomology X X) := L.generates (L.category.yoneda X) low X
  have z (a : L.category.cohomology X Y) : a = 0 :=
    (Morita.cohomComp_id a).symm.trans (by rw [h.elim (L.category.underlying.one X) 0, map_zero])
  exact ⟨fun a b => (z a).trans (z b).symm⟩

def hull_basisModel (G : HomologyModel C A) (L : Morita.PerfectHull A) :
    BasisModel (D := ofDG L.category) C L.includeObj where
  give := L.inclusion.mapCohomology.toLinearMap.comp (G.r _ _).coordinates
  bij i j := by
    have := (L.fullyFaithful j i).comp (G.r i j).bij
    exact this
  gr {i j} a := by
    have :=
      L.inclusion.mapCohomology.map_degree (((G.r i j).gr ⌜a⌝ _).mpr
          (SupportedOn.basisVec (rfl : intShift (C.q a) = _)))
    exact this
  comp a b := by
    have h := G.mul ⌜a⌝ ⌜b⌝
    rw [extend₂_apply, extend_basisVec, extend_basisVec] at h
    have :=
      (congrArg (fun v => L.inclusion.mapCohomology v) h).trans (L.inclusion.mapCohomology_mul ..)
    exact this
  unit i := by
    have :=
      (congrArg (fun v => L.inclusion.mapCohomology v) (G.one i)).trans
        (L.inclusion.mapCohomology_one _)
    exact this

section Positive
variable (G : HomologyModel C A)

include G
lemma homologyModel_gr {d} {x : A.cohomHom j i} (gx : Morita.Homogeneous d x) (ne : x ≠ 0) :
    ∃ a : C.A i j, intShift (C.q a) = d := by
  obtain ⟨b, rfl⟩ := (G.r _ _).bij.2 x
  rw [(G.r _ _).gr] at gx
  by_contra! h
  exact ne (by rw [SupportedOn.empty (fun a ha => h a (gx a ha)), map_zero])

lemma homologyModel_span {x : A.cohomHom i i} (gx : Morita.Homogeneous 0 x) :
    ∃ c : ℂ, x = c • A.one i := by
  obtain ⟨b, rfl⟩ := (G.r _ _).bij.2 x
  rw [(G.r _ _).gr] at gx
  refine ⟨b (C.one i), ?_⟩
  rw [←G.one, ←map_smul]
  suffices b = (b (C.one i)) • ⌜C.one i⌝ from congrArg _ this
  ext a
  by_cases h : C.one i = a
  · subst a; simp
  · rw [Finsupp.smul_apply, basisVec_ne h, smul_zero]
    by_contra! ne
    exact h (C.unique a (congrArg Prod.snd (gx a ne))).symm

lemma homologyModel_same {x : A.cohomHom j i} (gx : Morita.Homogeneous 0 x) (ne : x ≠ 0) :
    j = i := by
  obtain ⟨a, ha⟩ := homologyModel_gr G gx ne
  exact (C.homologyIso a (congrArg Prod.snd ha)).symm

lemma homologyModel_one (i) : A.one i ≠ 0 := by
  rw [←G.one]
  intro e
  have := DFunLike.congr_fun ((G.r _ _).bij.1 (e.trans (map_zero _).symm)) (C.one i)
  simp at this

lemma homologyModel_fin [Finite (C.A i j)] :
    ∃ n, ∃ f : A.cohomHom j i →ₗ[ℂ] (Fin n → ℂ), Function.Injective f := by
  let r : Coefficients (C.A i j) →ₗ[ℂ] A.cohomHom j i := (G.r i j).coordinates
  have := FiniteDimensional.of_surjective r (G.r i j).bij.2
  let e := (Module.finBasis ℂ (A.cohomHom j i)).equivFun
  exact ⟨_, e.toLinearMap, e.injective⟩

end Positive

variable {n : ℕ} {x y : ArcAlgebra.Word}

def reverseArrows : ArrowCoefficients n x y →ₗ[ℂ] ArrowCoefficients n y x where
  toFun v := ⨍ₘ a ← v, ⌜a.swap⌝
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

lemma reverseArrows_basisVec (a : BasisArrow n x y) : reverseArrows ⌜a⌝ = ⌜a.swap⌝ :=
  extend_basisVec ..

lemma reverseArrows_reverseArrows (v : ArrowCoefficients n x y) :
    reverseArrows (reverseArrows v) = v := by
  induction v using coefficients_ind with
  | ket => rw [reverseArrows_basisVec,reverseArrows_basisVec]; rfl
  | zero => simp
  | add => simp [*]
  | smul => simp [*]

variable [HasMultiplicativeFiltration]

def balancedCategory_flip {D : HomologyCategory} {P : BalancedWord n → D}
    (p : BasisModel (balancedCategory n) P) : BasisModel (D := D.op) (balancedCategory n) P where
  give := p.give.comp reverseArrows
  bij _ _ := (p.bij ..).comp (Function.bijective_iff_has_inverse.mpr
    ⟨reverseArrows, reverseArrows_reverseArrows, reverseArrows_reverseArrows⟩)
  gr a := by
    change Morita.Homogeneous (intShift a.Q) (p.give (reverseArrows ⌜a⌝))
    rw [reverseArrows_basisVec, ←a.swap_Q]
    exact p.gr _
  comp a b := by
    change p.give (reverseArrows (composeBasis a b)) = D.mul (p.give (reverseArrows ⌜b⌝))
      (p.give (reverseArrows ⌜a⌝))
    have h : reverseArrows (composeBasis a b) = composeBasis b.swap a.swap := composeBasis_swap a b
    rw [h, reverseArrows_basisVec, reverseArrows_basisVec]
    exact p.comp ..
  unit i := by
    rw [LinearMap.comp_apply, reverseArrows_basisVec]
    exact p.unit i

attribute [local irreducible] Morita.BundledCategory.perf Morita.BundledCategory.inject
  Morita.BundledCategory.perfMap

variable {K : Morita.IndexedCategory (BalancedWord n)}

lemma balancedCategory_koszul (G : HomologyModel (balancedCategory n) K) (L : Morita.PerfectHull K)
    (deep : HasCones (ofDG L.category)) :
    ∃ S : BalancedWord n → L.category, (∀ i j, Geometry.ExoticSphere.JetBounds.SimplePairing i j
        (L.category.homComplex (L.includeObj i) (S j))) ∧
      ∀ i j, FiniteDiagonal (L.category.homComplex (S i) (S j)) :=
  pivotStep_koszul balancedCategory_linearResolution deep (hull_detects L)
    (hull_basisModel G L) (balancedCategory_flip (hull_basisModel G L))

def PureHH (A : Morita.IndexedCategory I) : Prop :=
  ∀ b : Geometry.ExoticSphere.JetBounds.HochschildModel A, ∀ d (x : Morita.Cohomology b.hochschild),
    Morita.Homogeneous d x → x ≠ 0 → d = 0

lemma balancedCategory_parity (G : HomologyModel (balancedCategory n) K) (i j : BalancedWord n)
    (d) (x : K.cohomHom i j) (gx : Morita.Homogeneous d x) (ne : x ≠ 0) :
    d.1 = 0 ∧ 0 ≤ d.2 ∧ Even (d.2 - ArcAlgebra.sign n i.val - ArcAlgebra.sign n j.val) := by
  obtain ⟨a, rfl⟩ := homologyModel_gr G gx ne
  refine ⟨rfl, arrowDegree_nonneg, Int.even_iff.mpr ?_⟩
  have := a.commonLabel.1.parity
  have := a.commonLabel.2.parity
  change (flips n j.val a.p + flips n i.val a.p - _ - _)%2 = 0
  omega

theorem balancedCategory_hasKoszulDual (G : HomologyModel (balancedCategory n) K) (hh : PureHH K) :
    Nonempty (Geometry.ExoticSphere.JetBounds.KoszulAmbient K) := by
  obtain ⟨S, test, pure⟩ := balancedCategory_koszul G K.bundled.perfHull
    (ofDG_dominates K.bundled.perfPretri)
  exact ⟨⟨inferInstance, fun _ _ => homologyModel_fin G, fun i => ArcAlgebra.sign n i.val,
    balancedCategory_parity G, homologyModel_one G, fun _ _ => homologyModel_span G,
    fun _ _ _ => homologyModel_same G, hh, K.bundled.perfHull, S, test,
    fun i j _ _ => (pure i j).pure⟩⟩

end

end OAI.Algebra.ArcAlgebra

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function OAI.Geometry.Skein.SignedDisk
  Graded.KoszulDuality

variable {n : ℕ}

lemma balancedCategory_pure [HasMultiplicativeFiltration] :
    Graded.KoszulDuality.PureHH (balancedCategory n) := by
  intro g y hy ne
  obtain ⟨a, ha, ga, norm, rfl⟩ := Hochschild.positive_rep hy
  by_contra bad
  exact ne (BasedComplex.cls_zero.mpr (cyclicBasis_clean bad a ga ha norm))

lemma balancedCategory_pureHH [HasMultiplicativeFiltration] :
    ArcAlgebra.PureHH (balancedCategory n).dg := by
  intro b d x gx nx
  obtain ⟨f, h⟩ := (balancedCategory n).homologyModel.hochschild_homologyIso b
  exact balancedCategory_pure d (f x) (f.map_degree gx)
    (fun e => nx (h.1 (e.trans (map_zero _).symm)))

def koszul_balancedCategory [HasMultiplicativeFiltration] (n : ℕ) :
    Geometry.ExoticSphere.JetBounds.KoszulAmbient (balancedCategory n).dg :=
  (balancedCategory_hasKoszulDual (balancedCategory n).homologyModel balancedCategory_pureHH).some

variable {I J : Type} {A : Morita.IndexedCategory I}

def by_incl (K : Morita.BundledCategory) (a : Geometry.ExoticSphere.JetBounds.KoszulAmbient
      K.underlying) (e : I ↪ K)
    (f : Morita.QuasiFunctor A (K.underlying.restrict e) (fun i => i)) (ff : f.FullyFaithful) :
    Geometry.ExoticSphere.JetBounds.CornerEmbedding A where
  ambient := K
  koszul := a
  vertex := e
  inj := e.injective
  embed := f.compose (K.underlying.inclusion e)
  fullyFaithful i j := by
    have h : (fun x : A.cohomHom i j => (f.compose (K.underlying.inclusion e)).mapCohomology x)
        = (fun x => f.mapCohomology x) :=
      funext fun _ => by rw [Morita.QuasiFunctor.compose_h,Morita.IndexedCategory.inclusion_apply]
    exact (congrArg Bijective h).mpr (ff i j)

def positiveCategory_cover (C : PositiveCategory J)
    (a : Geometry.ExoticSphere.JetBounds.KoszulAmbient C.dg) (e : I ↪ J)
    (g : HomologyModel (C.part e) A) : Geometry.ExoticSphere.JetBounds.CornerEmbedding A :=
  by_incl C.dg.bundled a e g.toGradedArrow g.toGraded_ff

def matchingEmbedding (n : ℕ) :
    Geometry.Skein.SignedDisk.PlanarMatching [] (Geometry.ExoticSphere.JetBounds.strip n) ↪
      BalancedWord n :=
  (MatchingBoundary.strip n).equiv.symm.toEmbedding.trans (includeFamily dyckFamily n)

def arcCover (S : Sectors) (n : ℕ) :
    Geometry.ExoticSphere.JetBounds.CornerEmbedding (Geometry.ExoticSphere.JetBounds.arc S n) :=
  letI := hasMultiplicativeFiltration S.formal
  positiveCategory_cover (balancedCategory n) (koszul_balancedCategory n) (matchingEmbedding n)
    ((MatchingBoundary.strip n).onMatches S)

end

end OAI.Algebra.ArcAlgebra
