module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product

/-!
# Diagram chases for Selmer comparison

* The conclusion `Identifies e g`: the given inclusion e is a kernel of g;
  `iso` unique iso onto the kernel.
* Intermediate `Covers α g`: the image of α contains the kernel of g.
* `local_covers`: cover the kernel of local change by local Galois classes,
  using connecting maps in coefficients.
* `place_covers`: cover all local kernels simultaneously.
* `global_covers`: cover the kernel upstairs in global cohomology,
  using the compact exact sequence.
* `selmer`: from global cover deduce evaluation on wired Selmer
  identifies with the kernel.

Everything in a general abelian category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}

/-- Inclusion `e` identifies its source with the kernel of `g`. -/
structure Identifies (e : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  mono : Mono e
  exact : ExactPair e g

namespace Identifies
variable {e : X ⟶ Y} {g : Y ⟶ Z}
variable (h : Identifies e g)

include h

/-- Isomorphism onto the kernel. -/
def iso : X ≅ kernel g :=
  haveI := h.mono
  { hom := kernel.lift g e h.exact.zero
    inv := h.exact.lift _ (kernel.condition g)
    hom_inv_id := by
      rw [← cancel_mono e, Category.assoc, h.exact.lift_f, kernel.lift_ι, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (kernel.ι g), Category.assoc, kernel.lift_ι,
        h.exact.lift_f, Category.id_comp] }

@[reassoc] lemma iso_hom_ι : h.iso.hom ≫ kernel.ι g = e :=
  kernel.lift_ι _ _ _

@[reassoc] lemma iso_inv_e : h.iso.inv ≫ e = kernel.ι g := by
  rw [← cancel_epi h.iso.hom, h.iso.hom_inv_id_assoc, h.iso_hom_ι]

lemma subobject :
    kernelSubobject g = (haveI := h.mono; Subobject.mk e) :=
  haveI := h.mono
  (Subobject.mk_eq_mk_of_comm _ _ h.iso h.iso_hom_ι).symm

/-- Independence of the kernel from `g`, given a fixed `e`. -/
lemma independent {Z' : C} {g' : Y ⟶ Z'} (h' : Identifies e g') :
    kernelSubobject g = kernelSubobject g' :=
  h.subobject.trans h'.subobject.symm

/-- Naturality: the kernel maps into the kernel, with the induced
map corresponding to `s`. -/
lemma natural {X' Y' Z' : C} {e' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h' : Identifies e' g') {s : X ⟶ X'} {t : Y ⟶ Y'}
    (w : s ≫ e' = e ≫ t) :
    ∃ k : kernel g ⟶ kernel g',
      k ≫ kernel.ι g' = kernel.ι g ≫ t ∧
      h.iso.hom ≫ k = s ≫ h'.iso.hom := by
  refine ⟨h.iso.inv ≫ s ≫ h'.iso.hom, ?_, h.iso.hom_inv_id_assoc _⟩
  rw [Category.assoc, Category.assoc, h'.iso_hom_ι, w, h.iso_inv_e_assoc]

lemma of_iso {X' : C} (i : X' ≅ X) :
    Identifies (i.hom ≫ e) g :=
  haveI := h.mono
  ⟨inferInstance, (exactPair_epi_comp_iff _).mpr h.exact⟩

end Identifies

/-- Image contains kernel. -/
def Covers (α : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ y, ap g y = 0 → ∃ x, ap α x = y

lemma covers {α : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair α g) :
    Covers α g :=
  (exact_mk_iff _ _ _).mp h.exact

/-- Compare boundaries (for coefficient SES) landing in arithmetic and
section cohomology. Every element of the kernel of change `g` comes
from arithmetic, using surjectivity of comparison in degree 0. -/
lemma local_covers {Q R : C} {α : X ⟶ Y} {β : Q ⟶ R}
    {d : Q ⟶ X} {d' : R ⟶ Y} {g : Y ⟶ Z}
    (hex : ExactPair d' g) (epi : Epi β) (comm : β ≫ d' = d ≫ α) :
    Covers α g := by
  intro y hy
  obtain ⟨r, rfl⟩ := covers hex y hy
  obtain ⟨q, rfl⟩ := surjective_ap β r
  exact ⟨_, by rw [← ap_comp β, comm, ap_comp]⟩

lemma Covers.pre_iso {α : X ⟶ Y} {g : Y ⟶ Z} (h : Covers α g)
    {Y' : C} (t : Y' ⟶ Y) [Mono t] {a : X ⟶ Y'} (w : a ≫ t = α) :
    Covers a (t ≫ g) := by
  intro y hy
  rw [ap_comp] at hy
  obtain ⟨x, hx⟩ := h _ hy
  exact ⟨x, injective_ap t (by rw [← ap_comp, w, hx])⟩

/-- Cover all local kernels with an element at the places-product node,
using a resolution of the identity by the component summands. The product
needn't itself be definitional (typically homology of the product). -/
lemma place_covers {ι : Type} [Fintype ι] {A B T : ι → C}
    {a : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ T i}
    {l : ∀ i, A i ⟶ X} {j : ∀ i, B i ⟶ Y}
    {p : ∀ i, Y ⟶ B i} {α : X ⟶ Y}
    (hc : ∀ i, Covers (a i) (g i))
    (tot : ∑ i, p i ≫ j i = 𝟙 Y)
    (comm : ∀ i, a i ≫ j i = l i ≫ α) :
    Covers α (Pi.lift fun i => p i ≫ g i) := by
  intro y hy
  have ker (i : ι) : ap (g i) (ap (p i) y) = 0 := by
    rw [← ap_comp, ← Pi.lift_comp_π (fun i => p i ≫ g i) i, ap_comp, hy, map_zero]
  choose x hx using fun i => hc i _ (ker i)
  refine ⟨∑ i, ap (l i) (x i), ?_⟩
  calc
    _ = ∑ i, ap (p i ≫ j i) y := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        by rw [← ap_comp, ← comm, ap_comp, hx, ap_comp]
    _ = y := by rw [← ap_sum, tot, ap_id]

/-- The compact localization sequence:

```
 A  --> B  --> L  --> D
 |      |      |      |
 v      v      v      v
 A' --> B' --> L' --> D'
epi           cover  mono
```

Every section class in B' whose Laurent expansion is killed by `g`
is itself covered. -/
lemma global_covers
    {A B L D A' B' L' D' : C}
    {α : A ⟶ A'} {β : B ⟶ B'} {γ : L ⟶ L'} {δ : D ⟶ D'}
    {f : A ⟶ B} {r : B ⟶ L} {d : L ⟶ D}
    {f' : A' ⟶ B'} {r' : B' ⟶ L'} {d' : L' ⟶ D'}
    {g : L' ⟶ Z}
    (top : ExactPair r d) (bot : ExactPair f' r') (bot_zero : r' ≫ d' = 0)
    (epi : Epi α) (hc : Covers γ g) (mono : Mono δ)
    (wf : α ≫ f' = f ≫ β) (wr : β ≫ r' = r ≫ γ) (wd : γ ≫ d' = d ≫ δ) :
    Covers β (r' ≫ g) := by
  intro y hy
  rw [ap_comp] at hy
  obtain ⟨l, hl⟩ := hc _ hy
  have h : ap d l = 0 := by
    apply injective_ap δ
    rw [← ap_comp, ← wd, ap_comp, hl, ← ap_comp, bot_zero, ap_zero, map_zero]
  obtain ⟨b, rfl⟩ := covers top l h
  have ker : ap r' (y - ap β b) = 0 := by
    rw [map_sub, ← ap_comp, wr, ap_comp, hl, sub_self]
  obtain ⟨a', ha'⟩ := covers bot _ ker
  obtain ⟨a, rfl⟩ := surjective_ap α a'
  exact ⟨ap f a + b, by rw [map_add, ← ap_comp, ← wf, ap_comp, ha', sub_add_cancel]⟩

lemma Covers.identifies {S : C} {α : X ⟶ Y} {g : Y ⟶ Z}
    (h : Covers α g) (mono : Mono α) {i : S ⟶ X}
    (he : Identifies i (α ≫ g)) :
    Identifies (i ≫ α) g := by
  have := he.mono
  have z : (i ≫ α) ≫ g = 0 := by rw [Category.assoc, he.exact.zero]
  refine ⟨inferInstance, z, (exact_mk_iff ..).mpr fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := h y hy
  rw [← ap_comp] at hy
  obtain ⟨s, rfl⟩ := covers he.exact x hy
  exact ⟨s, by rw [ap_comp]⟩

/-- The diagram with ordinary and section kernels, after wiring by `W`. -/
lemma selmer {D : Type*} [Category* D] [Abelian D]
    (W : D ⥤ C) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {ι : Type} [Finite ι] {T : ι → C} {L : ι → D}
    {S H : D} {i : S ⟶ H} [Mono i] {t : ∀ w, H ⟶ L w}
    {g : Y ⟶ ∏ᶜ T} {α : W.obj H ⟶ Y} {β : ∀ w, W.obj (L w) ⟶ T w}
    (he : ExactPair i (Pi.lift t))
    (m : Mono α) (mb : ∀ w, Mono (β w))
    (comm : ∀ w, α ≫ g ≫ Pi.π T w = W.map (t w) ≫ β w)
    (hc : Covers α g) :
    Identifies (W.map i ≫ α) g := by
  apply hc.identifies m
  refine ⟨inferInstance, ?_⟩
  have square : α ≫ g = W.map (Pi.lift t) ≫ piComparison W L ≫ Limits.Pi.map β := by
    refine Pi.hom_ext _ _ fun w => ?_
    rw [Category.assoc, comm, Category.assoc, Category.assoc, Pi.map_π,
      piComparison_comp_π_assoc, ← Category.assoc, ← W.map_comp, Pi.lift_comp_π]
  rw [square]
  exact (exactPair_comp_mono_iff _).mpr (he.map W)

/-- Supplies the identity resolution for place_covers, e.g. with F homology. -/
lemma total_pi_map {D : Type*} [Category* D] [Abelian D]
    (F : D ⥤ C) [F.Additive]
    {ι : Type} [Fintype ι] [DecidableEq ι] (L : ι → D) :
    ∑ i, F.map (Pi.π L i) ≫ F.map (Pi.ι L i) = 𝟙 (F.obj (∏ᶜ L)) := by
  simp only [← F.map_comp, ← F.map_sum, total_pi, F.map_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
