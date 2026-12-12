module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousCoordinates
public import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Homogeneous equations for closed supports

For a projective embedding over a field, `cuts_iff` says that `Cuts`
requires homogeneity and equality of the specified support with the
pullback of the ambient zero locus. `Defines.sol_iff` characterizes
the field points of the embedded variety. Every closed subscheme admits
a finite family of defining equations in the embedding.

The finite generation argument adapts `presentations` from the
period relations formalization.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

open CategoryTheory.Limits

variable (e : ProjectiveEmbedding π)

abbrev ambient : Scheme.{0} := Sp K ⨯ PSpace e.ι

abbrev inclusion : X ⟶ e.ambient := prod.lift π e.j

attribute [local instance] ProjectiveEmbedding.closed

lemma finite_index : Finite e.ι := Finite.of_equiv _ e.index

attribute [local instance] finite_index

abbrev Homogeneous (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  ∀ p ∈ B, ∃ d, p.IsHomogeneous d

/-- Ideal sheaf of the equations in the ambient projective space. -/
@[expose] def zeroIdeal (B : List (MvPolynomial (Fin e.n) K)) (h : e.Homogeneous B) :
    e.ambient.IdealSheafData :=
  PSpace.zeroIdeal (fun p : {p // p ∈ B} => MvPolynomial.rename e.index p.1) fun p => by
    obtain ⟨d, hd⟩ := h p.1 p.2
    exact ⟨d, hd.rename_isHomogeneous⟩

/-- Equations in projective space for our variety (at least on support). -/
@[expose] def Defines (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  ∃ h : e.Homogeneous B, ((e.zeroIdeal B h).support : Set e.ambient) = Set.range e.inclusion

variable {e} {B : List (MvPolynomial (Fin e.n) K)}

section

variable {F : Type} [Field F] {u : Fin e.n → F}

lemma mem_support_iff (h : e.Homogeneous B) (y : e.ambient.pt F)
    (hr : PSpace.Rep ((prod.snd : e.ambient ⟶ _).pt y) (u ∘ e.index.symm)) :
    y.support ∈ (e.zeroIdeal B h).support ↔
    ∀ p ∈ B, p.eval₂ ((prod.fst : e.ambient ⟶ _).pt y).toRingHom u = 0 := by
  have key := (e.zeroIdeal B h).subschemeι.range_pt_support (K := F)
  rw [Scheme.IdealSheafData.range_subschemeι] at key
  change y ∈ Scheme.pt.support ⁻¹' ((e.zeroIdeal B h).support : Set e.ambient) ↔ _
  rw [← key, zeroIdeal, hr.mem_range_zeroIdeal_iff]
  simp [MvPolynomial.eval₂_rename, Function.comp_assoc]

lemma mem_preimage_support_iff (h : e.Homogeneous B) {x : X.pt F} (hr : e.Rep x u) :
    e.inclusion x.support ∈ (e.zeroIdeal B h).support ↔
      ∀ p ∈ B, p.eval₂ (π.pt x).toRingHom u = 0 := by
  rw [← Scheme.pt.support_pt]
  have hs : (prod.snd : e.ambient ⟶ _).pt (e.inclusion.pt x) = e.j.pt x := by
    rw [← Scheme.pt.pt_comp, inclusion, prod.lift_snd]
  rw [mem_support_iff (u := u) h _ (hs.symm ▸ hr), ← Scheme.pt.pt_comp,
    inclusion, prod.lift_fst]

theorem Defines.sol_iff (hB : e.Defines B) (b : (Sp K).pt F) (u : Fin e.n → F)
    (hu : ∃ i, u i ≠ 0) :
    (∀ p ∈ B, p.eval₂ b.toRingHom u = 0) ↔
      ∃ x : X.pt F, π.pt x = b ∧ e.Rep x u := by
  obtain ⟨h, hs⟩ := hB
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := hu
    have unimod : PSpace.Unimod (u ∘ e.index.symm) :=
      PSpace.unimod_of_isUnit (i := e.index i) (by simpa using isUnit_iff_ne_zero.mpr hi)
    obtain ⟨z, hz⟩ := unimod.exists_pt
    let y : e.ambient.pt F := ⟨prod.lift b.hom z.hom⟩
    have hy₁ : (prod.fst : e.ambient ⟶ _).pt y = b :=
      Scheme.pt.ext (prod.lift_fst ..)
    have hy₂ : (prod.snd : e.ambient ⟶ _).pt y = z :=
      Scheme.pt.ext (prod.lift_snd ..)
    have him : y ∈ Set.range e.inclusion.pt := by
      rw [Scheme.Hom.range_pt_support, ← hs]
      exact (mem_support_iff h y (hy₂.symm ▸ hz)).mpr (by rwa [hy₁])
    obtain ⟨x, hx⟩ := him
    rw [← hx, ← Scheme.pt.pt_comp, inclusion, prod.lift_fst] at hy₁
    rw [← hx, ← Scheme.pt.pt_comp, inclusion, prod.lift_snd] at hy₂
    exact ⟨x, hy₁, by rwa [Rep, hy₂]⟩
  · rintro ⟨x, rfl, hr⟩
    apply (mem_preimage_support_iff h hr).mp
    change _ ∈ ((e.zeroIdeal B h).support : Set e.ambient)
    rw [hs]
    exact Set.mem_range_self _

end

theorem cuts_iff {D : Set X} :
    e.Cuts D B ↔ ∃ h, D = e.inclusion ⁻¹' ((e.zeroIdeal B h).support : Set e.ambient) := by
  constructor
  · intro h
    refine ⟨h.1, Set.ext fun x => ?_⟩
    obtain ⟨u, hr⟩ := e.exists_rep (X.ptRes x)
    simpa using (h.2 _ u hr).trans (mem_preimage_support_iff h.1 hr).symm
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ _ hr => mem_preimage_support_iff h hr⟩

/-- Finite scheme-theoretic equations for arbitrary closed subschemes
in this ambient space. -/
theorem exists_equations (e : ProjectiveEmbedding π)
    {Y : Scheme.{0}} (f : Y ⟶ e.ambient) [IsClosedImmersion f] :
    ∃ B h, e.zeroIdeal B h = f.ker := by
  obtain ⟨s, hs, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset
      (R := MvPolynomial e.ι K) (PSpace.polys f)).mp (IsNoetherian.noetherian _)
  let B := s.toList.map (fun p => MvPolynomial.rename e.index.symm p)
  have back (p : MvPolynomial e.ι K) :
      MvPolynomial.rename e.index (MvPolynomial.rename e.index.symm p) = p := by
    simp [MvPolynomial.rename_rename]
  have h : e.Homogeneous B := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨d, hd⟩ := (hs (Finset.mem_toList.mp hp)).1
    exact ⟨d, hd.rename_isHomogeneous⟩
  refine ⟨B, h, le_antisymm ?_ ?_⟩
  · rw [zeroIdeal, PSpace.zeroIdeal_le_ker_iff]
    rintro ⟨q, hq⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    simpa only [back] using (hs (Finset.mem_toList.mp hp)).2
  · -- Show the zero scheme satisfies all homogeneous equations.
    let I := e.zeroIdeal B h
    let g := I.subschemeι
    have hker : Ideal.span (PSpace.polys f) ≤ RingHom.ker (g.rawMap.comp PSpace.poly) := by
      rw [show Ideal.span _ = Ideal.span (s : Set _) from hspan, Ideal.span_le]
      intro p hp
      have hq : MvPolynomial.rename e.index.symm p ∈ B :=
        List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
      have hg : e.zeroIdeal B h ≤ g.ker := I.ker_subschemeι.ge
      rw [zeroIdeal, PSpace.zeroIdeal_le_ker_iff] at hg
      change g.rawMap (PSpace.poly p) = 0
      simpa only [back] using hg ⟨_, hq⟩
    obtain ⟨a, ha⟩ := (PSpace.lift_iff f g).mpr fun p hp => hker (Ideal.subset_span hp)
    refine le_trans (b := g.ker) ?_ I.ker_subschemeι.le
    rw [← ha]
    exact Scheme.Hom.le_ker_comp _ _

theorem exists_defines (e : ProjectiveEmbedding π) : ∃ B, e.Defines B := by
  obtain ⟨B, h, he⟩ := e.exists_equations e.inclusion
  exact ⟨B, h, by rw [he, Scheme.Hom.support_ker,
    e.inclusion.isClosedEmbedding.isClosed_range.closure_eq]⟩

theorem exists_cuts (e : ProjectiveEmbedding π) {D : Set X} (hD : IsClosed D) :
    ∃ B, e.Cuts D B := by
  let Z : TopologicalSpace.Closeds e.ambient := ⟨e.inclusion '' D, e.inclusion.isClosedMap _ hD⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  obtain ⟨B, h, he⟩ := e.exists_equations I.subschemeι
  refine ⟨B, cuts_iff.mpr ⟨h, ?_⟩⟩
  rw [he, Scheme.IdealSheafData.ker_subschemeι]
  unfold I
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (Set.preimage_image_eq D e.inclusion.isClosedEmbedding.injective).symm

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
