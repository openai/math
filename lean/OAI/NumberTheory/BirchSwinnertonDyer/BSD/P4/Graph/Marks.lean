module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Exact marks

Condition that the positive part of a complex has cohomology given by
designated marks in degree one. Note that the terms in nonpositive degrees
do *not* enter into the predicate. Typically we keep padding in degree zero
with zero outgoing differential; in particular no truncations are needed.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Graph

noncomputable section

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  {W W' : C} {K L : CochainComplex C ℤ}

structure GoodMarks (K : CochainComplex C ℤ) (m : W ⟶ K.X 1) : Prop where
  dies : m ≫ K.d 1 2 = 0
  mono : Mono m
  exact : (ShortComplex.mk _ _ dies).Exact
  higher : ∀ i, 1 < i → K.ExactAt i

/-- Map given by a marked cycle. -/
def markClass (K : CochainComplex C ℤ) (m : W ⟶ K.X 1)
    (hm : m ≫ K.d 1 2 = 0) : W ⟶ K.homology 1 :=
  K.liftCycles m 2 (by simp) hm ≫ K.homologyπ 1

private lemma cycle_iso {S : ShortComplex C} (hf : S.f = 0)
    (m : W ⟶ S.X₂) (hm : m ≫ S.g = 0) :
    IsIso (S.liftCycles m hm) ↔ (ShortComplex.mk _ _ hm).Exact ∧ Mono m := by
  let α : ShortComplex.mk (0 : W ⟶ W) (0 : W ⟶ W) (by simp) ⟶ S :=
    { τ₁ := 0
      τ₂ := m
      τ₃ := 0 }
  exact (ShortComplex.quasiIso_iff_isIso_liftCycles α rfl rfl hf).symm.trans
    (ShortComplex.quasiIso_iff_of_zeros α rfl rfl hf)

lemma markClass_iso_iff (K : CochainComplex C ℤ) (m : W ⟶ K.X 1)
    (hm : m ≫ K.d 1 2 = 0) (h : K.d 0 1 = 0) :
    IsIso (markClass K m hm) ↔ (ShortComplex.mk _ _ hm).Exact ∧ Mono m := by
  have := K.isIso_homologyπ _ _ (by simp) h
  rw [markClass, isIso_comp_right_iff]
  have f : (K.sc 1).f = 0 := by
    change K.d _ 1 = 0
    rw [show (ComplexShape.up ℤ).prev 1 = 0 from by simp, h]
  suffices ∀ j (hj : (ComplexShape.up ℤ).next 1 = j) (w : m ≫ K.d 1 j = 0),
      IsIso (K.liftCycles m j hj w) ↔ (ShortComplex.mk _ _ w).Exact ∧ Mono m from
    this _ _ hm
  rintro _ rfl w
  exact cycle_iso f _ w

lemma goodMarks_iff (K : CochainComplex C ℤ) (m : W ⟶ K.X 1)
    (hm : m ≫ K.d 1 2 = 0) (h : K.d 0 1 = 0) :
    GoodMarks K m ↔ IsIso (markClass K m hm) ∧ ∀ i, 1 < i → K.ExactAt i := by
  rw [markClass_iso_iff K m hm h]
  exact ⟨fun g => ⟨⟨g.exact, g.mono⟩, g.higher⟩,
    fun g => ⟨hm, g.1.2, g.1.1, g.2⟩⟩

open HomologicalComplex

@[reassoc]
lemma markClass_naturality {m : W ⟶ K.X 1} (hm : m ≫ K.d 1 2 = 0)
    {n : W' ⟶ L.X 1} (hn : n ≫ L.d 1 2 = 0) (f : K ⟶ L) (a : W ⟶ W')
    (w : a ≫ n = m ≫ f.f 1) :
    a ≫ markClass L n hn = markClass K m hm ≫ homologyMap f 1 := by
  unfold markClass
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (L.iCycles 1)]
  simp [w]

/-- Transport under a quasi-isomorphism in positive degrees. -/
lemma goodMarks_transfer {m : W ⟶ K.X 1} (hm : m ≫ K.d 1 2 = 0)
    {n : W' ⟶ L.X 1} (hn : n ≫ L.d 1 2 = 0)
    (hk : K.d 0 1 = 0) (hl : L.d 0 1 = 0)
    (f : K ⟶ L) (a : W ⟶ W') [IsIso a] (w : a ≫ n = m ≫ f.f 1)
    (hf : ∀ i, 0 < i → QuasiIsoAt f i) :
    GoodMarks K m ↔ GoodMarks L n := by
  rw [goodMarks_iff _ _ hm hk, goodMarks_iff _ _ hn hl]
  apply and_congr
  · have := hf 1 (by decide)
    rw [← isIso_comp_left_iff a, markClass_naturality hm hn f a w,
      isIso_comp_right_iff]
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    have := hf i (lt_trans (by decide) hi)
    exact exactAt_iff_of_quasiIsoAt f i

lemma GoodMarks.map {m : W ⟶ K.X 1} (h : GoodMarks K m) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    GoodMarks ((F.mapHomologicalComplex _).obj K) (F.map m) where
  dies := by simpa using! congrArg F.map h.dies
  mono := by have := h.mono; exact inferInstanceAs (Mono (F.map m))
  exact := h.exact.map F
  higher i hi := (h.higher i hi).map F

lemma goodMarks_map_iff {m : W ⟶ K.X 1} (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful] :
    GoodMarks ((F.mapHomologicalComplex _).obj K) (F.map m) ↔ GoodMarks K m := by
  refine ⟨fun h => ?_, fun h => h.map F⟩
  refine { dies := ?_, mono := ?_, exact := ?_, higher := ?_ }
  · apply F.map_injective; rw [F.map_comp, F.map_zero]; exact h.dies
  · exact F.mono_of_mono_map h.mono
  · exact (ShortComplex.exact_map_iff_of_faithful _ F).mp h.exact
  · exact fun i hi => ((K.sc i).exact_map_iff_of_faithful F).mp (h.higher i hi)

lemma goodMarks_ext {m : W ⟶ K.X 1} {n : W' ⟶ L.X 1} (a : W ≅ W')
    (e : ∀ (i : ℤ), 0 < i → (K.X i ≅ L.X i))
    (w : a.hom ≫ n = m ≫ (e 1 (by decide)).hom)
    (h : ∀ i hi,
      (e i hi).hom ≫ L.d i (i+1) = K.d i (i+1) ≫ (e (i+1) (by omega)).hom) :
    GoodMarks K m ↔ GoodMarks L n := by
  have dies : m ≫ K.d 1 2 = 0 ↔ n ≫ L.d 1 2 = 0 := by
    rw [← cancel_mono (e 2 (by decide)).hom, ← cancel_epi a.hom]
    erw [Category.assoc, ← h 1 (by decide), ← Category.assoc, ← w,
      Category.assoc, zero_comp, comp_zero]
    rfl
  by_cases hm : m ≫ K.d 1 2 = 0
  · have hn := dies.mp hm
    have low := ShortComplex.exact_and_mono_f_iff_of_iso
      (S₁ := ShortComplex.mk _ _ hm) (S₂ := ShortComplex.mk _ _ hn)
      (ShortComplex.isoMk a (e 1 (by decide)) (e 2 (by decide)) w (h 1 _))
    have high (i : ℤ) (hi : 1 < i) : K.ExactAt i ↔ L.ExactAt i := by
      obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      rw [K.exactAt_iff' j _ (j+1+1) (by simp) (by simp),
        L.exactAt_iff' j _ (j+1+1) (by simp) (by simp)]
      exact ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
        (e j (by omega)) (e (j+1) (by omega)) (e (j+1+1) (by omega))
        (h j _) (h (j+1) _))
    constructor
    · intro u
      have q := low.mp ⟨u.exact,u.mono⟩
      exact ⟨hn, q.2, q.1, fun i hi => (high i hi).mp (u.higher i hi)⟩
    · intro u
      have q := low.mpr ⟨u.exact,u.mono⟩
      exact ⟨hm, q.2, q.1, fun i hi => (high i hi).mpr (u.higher i hi)⟩
  · exact iff_of_false (fun u => hm u.dies) (fun u => hm (dies.mpr u.dies))

lemma goodMarks_iso {m : W ⟶ K.X 1} {n : W' ⟶ L.X 1}
    (a : W ≅ W') (e : K ≅ L) (w : a.hom ≫ n = m ≫ e.hom.f 1) :
    GoodMarks K m ↔ GoodMarks L n :=
  goodMarks_ext a (fun i _ => asIso (e.hom.f i)) w (fun _ _ => e.hom.comm _ _)

/-- In nonnegative degrees, marks taken to be the first differential. -/
lemma acyclic_iff_goodMarks (K : CochainComplex C ℤ)
    (neg : ∀ i, i < 0 → IsZero (K.X i)) :
    K.Acyclic ↔ GoodMarks K (K.d 0 1) := by
  have e := K.exactAt_iff' 0 1 2 (by simp) (by simp)
  have b : K.ExactAt 0 ↔ Mono (K.d 0 1) := by
    rw [K.exactAt_iff' (-1) _ 1 (by simp) (by simp)]
    exact ShortComplex.exact_iff_mono _ ((neg _ (by decide)).eq_of_src _ _)
  rw [acyclic_iff]
  constructor
  · intro h
    exact ⟨K.d_comp_d _ _ _, b.mp (h 0), e.mp (h 1), fun i _ => h i⟩
  · intro h i
    rcases show i < 0 ∨ i = 0 ∨ i = 1 ∨ 1 < i from by omega with h'|rfl|rfl|h'
    · exact .of_isZero (neg i h')
    · exact b.mpr h.mono
    · exact e.mpr h.exact
    · exact h.higher i h'

end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
