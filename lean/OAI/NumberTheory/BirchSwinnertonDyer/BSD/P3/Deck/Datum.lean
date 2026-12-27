module
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Deck exactness

Package the finite action, normalizing Frobenius, downstairs inclusion,
and a property (good presentation as invariants) in a way preserved by
exact functors. Test on elements (module case) or via Yoneda.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory Limits
open CategoryTheory.Category Preadditive

universe v u v' u'
variable {J : Type} [Group J]
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {A B : C}

/-- Deck descent data on `A` over `B`. -/
structure Datum (J : Type) [Group J] (A B : C) where
  ρ : J → (A ⟶ A)
  φ : A ⟶ A
  i : B ⟶ A
  one : ρ 1 = 𝟙 A
  mul j k : ρ (j*k) = ρ k ≫ ρ j
  normal j : ∃ k, φ ≫ ρ j = ρ k ≫ φ

namespace Datum

variable (d : Datum J A B)

def map (F : C ⥤ D) : Datum J (F.obj A) (F.obj B) where
  ρ j := F.map (d.ρ j)
  φ := F.map d.φ
  i := F.map d.i
  one := by rw [one, F.map_id]
  mul j k := by rw [mul, F.map_comp]
  normal j := by
    obtain ⟨k, h⟩ := d.normal j
    exact ⟨k, by rw [← F.map_comp, h, F.map_comp]⟩

/-- Invariance on generalized elements. -/
def Fixed {T : C} (f : T ⟶ A) : Prop := ∀ j, f ≫ d.ρ j = f

lemma fixed_φ {T : C} {f : T ⟶ A} (hf : d.Fixed f) : d.Fixed (f ≫ d.φ) := by
  intro j
  obtain ⟨k,h⟩ := d.normal j
  rw [assoc, h, ← assoc, hf]

variable [Abelian C] [Abelian D] [Fintype J]

/-- Coinduction coordinates given by a cut on one sheet. -/
structure IsCut (t : A ⟶ A) : Prop where
  trace : (∑ j, d.ρ j⁻¹ ≫ t ≫ d.ρ j) = 𝟙 A
  off (j : J) (h : j ≠ 1) : t ≫ d.ρ j ≫ t = 0

/-- A choice of the intermediate stage of descent: J-invariants. -/
structure Stage where
  t : A ⟶ A
  cut : d.IsCut t
  X : C
  ι : X ⟶ A
  p : A ⟶ X
  mono : Mono ι
  fixed : d.Fixed ι
  fac : p ≫ ι = ∑ j, t ≫ d.ρ j

attribute [instance] Stage.mono
abbrev term {X A : CochainComplex C ℤ} (a : Datum J X A) (i : ℤ) : Datum J (X.X i) (A.X i) :=
  a.map (HomologicalComplex.eval _ _ i)

def norm : A ⟶ A := ∑ j, d.ρ j

lemma fixed_norm : d.Fixed d.norm := by
  intro j
  simp only [norm, sum_comp, ← d.mul]
  exact Equiv.sum_comp (Equiv.mulLeft j) d.ρ

def stage (t : A ⟶ A) (ht : d.IsCut t) : d.Stage where
  t := t
  cut := ht
  X := image d.norm
  ι := image.ι _
  p := t ≫ factorThruImage d.norm
  mono := inferInstance
  fixed j := by
    rw [← cancel_epi (factorThruImage d.norm), image.fac_assoc, image.fac, d.fixed_norm]
  fac := by rw [assoc, image.fac, norm, comp_sum]

namespace Stage

variable {d} (s : d.Stage)

lemma lift {T : C} {f : T ⟶ A} (hf : d.Fixed f) : (f ≫ s.p) ≫ s.ι = f := by
  have e := congrArg (f ≫ ·) s.cut.trace
  simp only [comp_sum, ← assoc, hf _, comp_id] at e
  rw [assoc, s.fac, comp_sum]
  simpa only [assoc] using e

def base : B ⟶ s.X := d.i ≫ s.p
def diff : s.X ⟶ s.X := (s.ι ≫ d.φ) ≫ s.p - 𝟙 s.X

lemma base_ι (h : d.Fixed d.i) : s.base ≫ s.ι = d.i := s.lift h

lemma diff_ι : s.diff ≫ s.ι = s.ι ≫ d.φ - s.ι := by
  rw [diff, sub_comp, s.lift (d.fixed_φ s.fixed), id_comp]

lemma base_diff (h : d.Fixed d.i) (hφ : d.i ≫ d.φ = d.i) : s.base ≫ s.diff = 0 := by
  rw [← cancel_mono s.ι, assoc, diff_ι, comp_sub, ← assoc, base_ι s h, hφ, sub_self, zero_comp]

def map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] : (d.map F).Stage where
  t := F.map s.t
  cut := by
    constructor
    · have h := congrArg F.map s.cut.trace
      simp only [F.map_sum, F.map_comp, F.map_id] at h
      exact h
    · intro j hj
      have h := congrArg F.map (s.cut.off j hj)
      simp only [F.map_comp, F.map_zero] at h
      exact h
  X := F.obj s.X
  ι := F.map s.ι
  p := F.map s.p
  mono := inferInstance
  fixed j := (F.map_comp ..).symm.trans (congrArg F.map (s.fixed j))
  fac := by
    simp only [← F.map_comp, s.fac, F.map_sum]
    simp only [F.map_comp]; rfl

end Stage

/-- Coinduced term, with Frobenius difference short exact sequence on J-invariants. -/
def Good : Prop := d.Fixed d.i ∧ ∃ s : d.Stage, IsSES s.base s.diff

lemma Good.map {d : Datum J A B} (h : d.Good)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (d.map F).Good := by
  obtain ⟨hf,s,hs⟩ := h
  refine ⟨fun j ↦ (F.map_comp ..).symm.trans (congrArg F.map (hf j)), s.map F, ?_⟩
  have e := hs.map F
  rw [Stage.base, Stage.diff, F.map_sub, F.map_id] at e
  simp only [F.map_comp] at e
  exact e

lemma exactPair_of_lift {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0)
    (hl : ∀ {T : C} (y : T ⟶ Y), y ≫ g = 0 → ∃ x, x ≫ f = y) : ExactPair f g := by
  refine ⟨h, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  change kernel.ι g ≫ cokernel.π f = 0
  obtain ⟨x,hx⟩ := hl _ (kernel.condition g)
  rw [← hx, assoc, cokernel.condition, comp_zero]

lemma good_hom (t : A ⟶ A) (ht : d.IsCut t)
    (hi : d.Fixed d.i) (hφ : d.i ≫ d.φ = d.i) (mono : Mono d.i)
    (solve : ∀ {T : C} (f : T ⟶ A), d.Fixed f →
      ∃ g, d.Fixed g ∧ g ≫ d.φ - g = f)
    (factor : ∀ {T : C} (f : T ⟶ A), d.Fixed f → f ≫ d.φ = f → ∃ g, g ≫ d.i = f) :
    d.Good := by
  let s := d.stage t ht
  refine ⟨hi, s, exactPair_of_lift (s.base_diff hi hφ) ?_, ?_, ?_⟩
  · intro T y hy
    obtain ⟨x,hx⟩ := factor (y ≫ s.ι) (fun j ↦ by rw [assoc, s.fixed]) (by
      rw [← sub_eq_zero, assoc, ← comp_sub, ← s.diff_ι, ← assoc, hy, zero_comp])
    exact ⟨x, by rw [← cancel_mono s.ι, assoc, s.base_ι hi, hx]⟩
  · have : Mono (s.base ≫ s.ι) := (s.base_ι hi).symm ▸ mono
    exact mono_of_mono _ s.ι
  · obtain ⟨g,hg,e⟩ := solve s.ι s.fixed
    have h : (g ≫ s.p) ≫ s.diff = 𝟙 _ := by
      rw [← cancel_mono s.ι, assoc, s.diff_ι, comp_sub, ← assoc, s.lift hg, e, id_comp]
    have : Epi ((g ≫ s.p) ≫ s.diff) := by rw [h]; infer_instance
    exact epi_of_epi (g ≫ s.p) _

lemma good_zero (ha : IsZero A) (hb : IsZero B) : d.Good :=
  d.good_hom 0 ⟨ha.eq_of_src .., fun _ _ ↦ ha.eq_of_src ..⟩
    (fun _ ↦ ha.eq_of_tgt ..) (ha.eq_of_tgt ..) ⟨fun _ _ _ ↦ hb.eq_of_tgt ..⟩
    (fun f h ↦ ⟨f,h,ha.eq_of_tgt ..⟩)
    (fun _ _ _ ↦ ⟨0,ha.eq_of_tgt ..⟩)

section
variable {S : Type*} [Ring S] {M N : ModuleCat.{u} S} (d : Datum J M N)

def Invariant (x : M) : Prop := ∀ j, d.ρ j x = x

omit [Group J] in
lemma sum_apply (f : J → (N ⟶ M)) (x : N) :
    (∑ j, f j).hom x = ∑ j, f j x := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

lemma good_mod (t : M ⟶ M) (ht : d.IsCut t)
    (hi : d.Fixed d.i) (hφ : d.i ≫ d.φ = d.i) (mono : Function.Injective d.i)
    (solve : ∀ f, d.Invariant f → ∃ g, d.Invariant g ∧ d.φ g - g = f)
    (factor : ∀ f, d.Invariant f → d.φ f = f → ∃ g, d.i g = f) : d.Good := by
  let s := d.stage t ht
  have invs (x) : d.Invariant (s.ι x) := fun j ↦ by rw [← ModuleCat.comp_apply, s.fixed]
  have inj := (ModuleCat.mono_iff_injective s.ι).mp inferInstance
  have base (x) : s.ι (s.base x) = d.i x := by rw [← ModuleCat.comp_apply, s.base_ι hi]
  have diff (x) : s.ι (s.diff x) = d.φ (s.ι x) - s.ι x := by
    rw [← ModuleCat.comp_apply, s.diff_ι]; rfl
  refine ⟨hi, s, .of_module ?_ ?_ ?_⟩
  · intro x y h
    apply mono
    rw [← base, ← base, h]
  · intro x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := factor _ (invs x) (by rw [← sub_eq_zero, ← diff, h, map_zero])
      exact ⟨y, inj ((base y).trans hy)⟩
    · rintro ⟨y, rfl⟩
      rw [← ModuleCat.comp_apply, s.base_diff hi hφ]
      rfl
  · intro x
    obtain ⟨g,hg,e⟩ := solve _ (invs x)
    have h : s.ι (s.p g) = g := by
      rw [← ModuleCat.comp_apply, s.fac]
      calc
        _ = (∑ j, d.ρ j⁻¹ ≫ s.t ≫ d.ρ j).hom g := by
          change (∑ j, s.t ≫ d.ρ j).hom g = _
          simp only [sum_apply, ModuleCat.comp_apply, hg _]
        _ = _ := by rw [s.cut.trace]; rfl
    exact ⟨s.p g, inj (by rw [diff, h, e])⟩

end

end Datum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
