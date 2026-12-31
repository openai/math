module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.Submodule
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Finiteness: ascent, descent, charts
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands

section
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {f : M →ₛₗ[σ] N} {p : Submodule R M}

lemma spanMap_fg (hp : p.FG) : (spanMap f p).FG := by
  obtain ⟨s, rfl⟩ := hp
  have : spanMap f (Submodule.span R (s : Set M)) = Submodule.span S (f '' (s : Set M)) := by
    apply eq_of_forall_ge_iff
    intro p
    rw [spanMap_le, Submodule.span_le, Submodule.span_le, Set.image_subset_iff]
    rfl
  rw [this]
  exact Submodule.fg_span (s.finite_toSet.image _)

lemma IsBC.finite_ascent (hf : IsBC f) (h : Module.Finite R M) :
    Module.Finite S N :=
  ⟨hf.spanMap_top ▸ spanMap_fg h.fg_top⟩

lemma exists_fg_of_spanMap_fg (h : (spanMap f p).FG) :
    ∃ q : Submodule R M, q.FG ∧ q ≤ p ∧ spanMap f p ≤ spanMap f q := by
  obtain ⟨s, hs, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (f '' (p : Set M))).mp h
  choose a ha ea using fun x : s => hs x.2
  refine ⟨Submodule.span R (Set.range a), Submodule.fg_span (Set.finite_range _),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr ha), eq.le.trans (Submodule.span_le.mpr ?_)⟩
  intro x hx
  rw [show x = f (a ⟨x, hx⟩) from (ea ⟨x, hx⟩).symm]
  exact mem_spanMap (Submodule.subset_span (Set.mem_range_self _))
end

namespace AG

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

namespace FlatCover

variable (d : FlatCover A)
variable {M : Type} [AddCommGroup M] [Module A M]
variable {N : d.I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (d.B i) (N i)]
variable {f : ∀ i, M →ₛₗ[((d.f i).hom : A →+* d.B i)] N i}
variable {p : Submodule A M} (hf : ∀ i, IsBC (f i))
include hf

lemma mem_submodule {x : M} (h : ∀ i, f i x ∈ spanMap (f i) p) : x ∈ p := by
  refine mem_of_near fun a => ?_
  obtain ⟨i, b, rfl⟩ := d.cover a
  exact (hf i).nearMem (d.flat i) b (h i)

lemma fg (h : ∀ i, (spanMap (f i) p).FG) : p.FG := by
  choose J hJ hle hi using fun i => exists_fg_of_spanMap_fg (h i)
  have e : iSup J = p := le_antisymm (iSup_le hle) fun _ hx =>
    d.mem_submodule hf fun i => ((hi i).trans (spanMap_mono (le_iSup J i))) (mem_spanMap hx)
  rw [← e]
  exact Submodule.fg_iSup _ hJ

lemma finite_desc (h : ∀ i, Module.Finite (d.B i) (N i)) : Module.Finite A M :=
  ⟨d.fg hf fun i => (hf i).spanMap_top.symm ▸ (h i).fg_top⟩

end FlatCover


open Space

namespace QC

lemma finite_of_fLocal (M : QC X) (x : X A)
    (h : FLocal A fun {B} φ => Module.Finite B (M.obj (X.map φ x))) :
    Module.Finite A (M.obj x) := by
  obtain ⟨d, hd⟩ := h
  exact d.finite_desc (fun i => M.isBC (d.f i) (x := x) rfl) fun i => by
    exact hd i (𝟙 _)

lemma isFinite_of_chart [IsScheme X] {M : QC X}
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → Module.Finite A (M.obj x)) : M.IsFinite := by
  intro A x
  refine M.finite_of_fLocal x ((zar_factors_chart x).fpqc.mono ?_)
  rintro B φ ⟨C, y, hy, ψ, e⟩
  exact (M.isBC ψ e).finite_ascent (h y hy)

end QC

lemma FpqcJoint.isFinite {ι : Type*} {U : ι → Space k} {f : ∀ i, U i ⟶ X}
    (h : FpqcJoint f) {M : QC X} (hf : ∀ i, ((QC.pull (f i)).obj M).IsFinite) :
    M.IsFinite := by
  intro A x
  refine M.finite_of_fLocal x ((h x).mono ?_)
  rintro B φ ⟨i, y, e⟩
  rw [← e]
  exact hf i y

end AG
end OAI.NumberTheory.Langlands
