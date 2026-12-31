module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.Combinatorics.Langlands.AsymTest

/-!
# Interface: translation and sections

Paper 1, `transfer:kernel`, kernel-dependent statements of parts (1)
and (2).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

namespace KernelSource

open Combinatorics.Langlands

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
section

variable {R : Arith} {P : PrimePlaces R}

/-- Sections intersected with a prior kernel cylinder. -/
def prior (k : KernelSource R G) (s : Sample P G) (w : ℝ) (A : R.Bundle) (X : A.Cut)
    (M : Profile G) : Sb (A.gen ⊗ₒ (k.T w).gen) :=
  k.sections s w A X ⊓ (tLeft A.gen).sub (k.ker w M)

/-- Test data. Sections satisfy `AsymTest.Section` by definition. -/
def asymTest (k : KernelSource R G) (s : Sample P G) (w : ℝ) (A : R.Bundle) (X : A.Cut) :
    AsymTest (Profile G) (TimeGroup G) (Sb (A.gen ⊗ₒ (k.T w).gen)) where
  thin := Profile.thin G
  weight f := k.mult * f.mass
  test := k.test s w A X

variable [Arith.Coherent R]

/-- Basic kernel laws. Section ranks here in ordinary units. -/
structure SectionLaws (k : KernelSource R G) (s : Sample P G) : Prop where
  core_ker {w : ℝ} (hw : 0 ≤ w) (f : Profile G) : s.Core (k.T w) (k.ker w f)
  act_ker {w : ℝ} (hw : 0 ≤ w) (f : Profile G) (z : TimeGroup G) :
    s.act (k.T w) z (k.ker w f) = k.ker w (f.right z)
  d_act {A : R.Bundle} {X : A.Cut} (h : s.Core A X) (z : TimeGroup G) :
    A.d (s.act A z X) = (↑(scale z) : EReal) * A.d X
  capacity_act {A : R.Bundle} {X : A.Cut} (h : s.Core A X) (z : TimeGroup G) (v : ℝ) :
    A.degree.capacity (s.act A z X) (scale z * v) = scale z * A.degree.capacity X v
  le_sections {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (h : s.Core A X)
      {U : Sb (A.gen ⊗ₒ (k.T w).gen)} :
    U ≤ k.sections s w A X ↔ k.IsSection s w A X U
  clear_sections {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (h : s.Core A X) :
    (A.tensor (k.T w)).Clear (k.sections s w A X)
  rk_sections {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (h : s.Core A X) :
    rk (k.sections s w A X) = k.mult * A.degree.capacity X w
  rk_prior {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (h : s.Core A X) (M : Profile G) :
    rk (k.prior s w A X M) = k.mult * A.degree.capacity X (w - M.mass)
  sections_clear {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} (hA : A.Neutral) {X : A.Cut}
      (h : A.Clear X) :
    k.sections s w A X = (tRight (k.T w).gen).sub X
  sections_inf {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X Y : A.Cut}
      (hX : s.Core A X) (hY : s.Core A Y) :
    k.sections s w A (X ⊓ Y) = k.sections s w A X ⊓ k.sections s w A Y
  sections_sInf {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} (hA : A.Neutral) {S : Set A.Cut}
      (h : ∀ X ∈ S, s.Core A X) :
    k.sections s w A (sInf S) = ⨅ X ∈ S, k.sections s w A X
  sections_pull {w : ℝ} (hw : 0 ≤ w) {A B : R.Bundle} {Y : B.Cut}
      (h : s.Core B Y) (hA : A.Neutral) {f : Mor A.gen B.gen} (hf : A.Integral B f) :
    k.sections s w A (f.pull Y) = (f ▷ₐ (k.T w).gen).pull (k.sections s w B Y)
  sections_tLeft {w : ℝ} (hw : 0 ≤ w) {A B : R.Bundle} {Y : B.Cut}
      (h : s.Core B Y) (hA : A.Neutral) :
    k.sections s w (A.tensor B) ((tLeft A.gen).sub Y) =
      (tAssoc _ _ _).hom.pull ((tLeft A.gen).sub (k.sections s w B Y))
  /-- Approximation by tests of arbitrarily small thickness with bounded total mass
  (bound depending on requested precision). -/
  approx {w : ℝ} (hw : 0 ≤ w) {A : R.Bundle} {X : A.Cut} (h : s.Core A X) :
    (k.asymTest s w A X).Approx (k.sections s w A X)

namespace SectionLaws

variable {k : KernelSource R G} {s : Sample P G} (h : k.SectionLaws s)
variable {w : ℝ} {A : R.Bundle} {X Y : A.Cut}

include h

lemma isSection (hw : 0 ≤ w) (hX : s.Core A X) :
    k.IsSection s w A X (k.sections s w A X) :=
  (h.le_sections hw hX).mp le_rfl

lemma sections_mono (hw : 0 ≤ w) (hX : s.Core A X) (hY : s.Core A Y) (hle : X ≤ Y) :
    k.sections s w A X ≤ k.sections s w A Y := by
  rw [← inf_eq_left, ← h.sections_inf hw hX hY, inf_eq_left.mpr hle]

lemma sections_iInf (hw : 0 ≤ w) (hA : A.Neutral)
    {ι : Sort*} {X : ι → A.Cut} (hX : ∀ i, s.Core A (X i)) :
    k.sections s w A (⨅ i, X i) = ⨅ i, k.sections s w A (X i) := by
  rw [iInf, h.sections_sInf hw hA (by rintro _ ⟨i, rfl⟩; exact hX i)]
  exact le_antisymm (le_iInf fun i => iInf₂_le _ (Set.mem_range_self i))
    (le_iInf₂ fun _ ⟨i, hi⟩ => hi ▸ iInf_le _ i)

lemma sections_top (hw : 0 ≤ w) (hA : A.Neutral) : k.sections s w A ⊤ = ⊤ := by
  simpa using h.sections_sInf hw hA (S := ∅) (by simp)

end SectionLaws
end

/-! ## Transporting sections by a map carrying tests -/

variable {R R' : Arith} [Arith.Coherent R] [Arith.Coherent R'] {P : PrimePlaces R} {P' : PrimePlaces R'}
variable {k : KernelSource R G} {s : Sample P G} {v : ℝ} {A : R.Bundle} {X : A.Cut}
variable {k' : KernelSource R' G} {s' : Sample P' G} {v' : ℝ} {A' : R'.Bundle} {X' : A'.Cut}
variable {U : Sb (A.gen ⊗ₒ (k.T v).gen)} {U' : Sb (A'.gen ⊗ₒ (k'.T v').gen)}

lemma IsSection.map (hu : k.IsSection s v A X U) (hk : 0 < k.mult) (hk' : 0 < k'.mult)
    (F : Sb (A.gen ⊗ₒ (k.T v).gen) → Sb (A'.gen ⊗ₒ (k'.T v').gen))
    (c : ℝ) (hc : 0 < c) (hg : ∀ a b, gap (F a) (F b) ≤ c * gap a b)
    (ht : ∀ᶠ f in Profile.thin G, ∀ z,
      F (k.test s v A X f z) ≤ k'.test s' v' A' X' f z) :
    k'.IsSection s' v' A' X' (F U) := by
  change (k.asymTest ..).Section U at hu
  change (k'.asymTest ..).Section _
  refine hu.map F hc hg le_rfl (div_pos hk hk') ?_ ht
  intro p
  simp only [asymTest, ← mul_assoc, div_mul_cancel₀ _ hk'.ne', le_refl]

/-- Section transport criterion at the level of individual sections and certificates. -/
lemma map_eq_of_sections (hu : k.IsSection s v A X U)
    (hu' : k'.IsSection s' v' A' X' U')
    (ha : (k.asymTest s v A X).Approx U)
    (ha' : (k'.asymTest s' v' A' X').Approx U')
    (hk : 0 < k.mult) (hk' : 0 < k'.mult)
    (F : Sb (A.gen ⊗ₒ (k.T v).gen) → Sb (A'.gen ⊗ₒ (k'.T v').gen))
    (hi : ∀ a b, F (a ⊓ b) = F a ⊓ F b) (h1 : F ⊤ = ⊤)
    (c : ℝ) (hc : 0 < c) (hg : ∀ a b, gap (F a) (F b) ≤ c * gap a b)
    (ht : ∀ᶠ f in Profile.thin G, ∀ z,
      F (k.test s v A X f z) = k'.test s' v' A' X' f z) :
    F U = U' := by
  apply le_antisymm
  · apply AsymTest.Section.le _ ha'
    exact hu.map hk hk' F c hc hg (ht.mono fun _ h z => (h z).le)
  · change (k'.asymTest ..).Section U' at hu'
    refine hu'.le (ha.map F hi h1 hc hg le_rfl (div_pos hk' hk) ?_ ht)
    intro p
    simp only [asymTest, ← mul_assoc, div_mul_cancel₀ _ hk.ne', le_refl]

/-- General transport of sections. -/
lemma SectionLaws.map_sections (h : k.SectionLaws s) (h' : k'.SectionLaws s')
    (hk : 0 < k.mult) (hk' : 0 < k'.mult)
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (hx : s.Core A X) (hx' : s'.Core A' X')
    (F : Sb (A.gen ⊗ₒ (k.T v).gen) → Sb (A'.gen ⊗ₒ (k'.T v').gen))
    (hi : ∀ a b, F (a ⊓ b) = F a ⊓ F b) (h1 : F ⊤ = ⊤)
    (c : ℝ) (hc : 0 < c) (hg : ∀ a b, gap (F a) (F b) ≤ c * gap a b)
    (ht : ∀ᶠ f in Profile.thin G, ∀ z,
      F (k.test s v A X f z) = k'.test s' v' A' X' f z) :
    F (k.sections s v A X) = k'.sections s' v' A' X' :=
  map_eq_of_sections (h.isSection hv hx) (h'.isSection hv' hx')
    (h.approx hv hx) (h'.approx hv' hx') hk hk' F hi h1 c hc hg ht

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
