module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Dim
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Blowup over a regular point

We identify the exceptional fiber and its normal bundle.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {I : X.IdealSheafData} {f : Y ⟶ X}

/-- The graph of the map into projective space embeds the blowup. -/
theorem graph {ι : Type} (h : I.IsBlowup f)
    {L : Y.Line} {e : Y.Raw} (re : L.Reg e)
    (he : ∀ y, (I.comap f).stalk y = Ideal.span {e y})
    {H : X.Line} {s : ι → X.Raw}
    (rs : ∀ i, H.Reg (s i))
    (hs : ∀ x, I.stalk x = Ideal.span (Set.range fun i => s i x)) :
    ∃ g : Y ⟶ PSpace ι, IsClosedImmersion (prod.lift f g) ∧
      (g.lineMap (PSpace.O1 ι)).Isomorphic (f.lineMap H / L) := by
  obtain ⟨g,hg,-⟩ := h.exists_incidence rs hs
  refine ⟨g, h.isClosedImmersion_incidence rs hs hg, hg.lineMap_isomorphic re ?_ ?_ ?_⟩
  · exact fun y => (h.isCartier.principal y).of_le_span (he y).le
  · intro i
    simpa using (rs i).pull f
  · exact fun y => (stalk_comap_span hs f y).symm.trans (he y)

theorem graph_local {ι : Type} [Finite ι] (h : I.IsBlowup f)
    {L : Y.Line} {e : Y.Raw} (re : L.Reg e)
    (he : ∀ y, (I.comap f).stalk y = Ideal.span {e y})
    {x : X} (fg : FGAt x I.stalk) {t : ι → X.Os x}
    (ht : I.stalk x = Ideal.span (Set.range t)) :
    ∃ (U : X.Opens) (_ : x ∈ U) (g : (f ⁻¹ᵁ U).toScheme ⟶ PSpace ι),
      IsClosedImmersion (prod.lift (f ∣_ U) g) ∧
      (g.lineMap (PSpace.O1 ι)).Isomorphic ((f ⁻¹ᵁ U).ι.lineMap L⁻¹) := by
  obtain ⟨z,U,xU,-,hz⟩ := exists_cutsOn t fg ht
  have hz' := hz.comap U.ι
  refine ⟨U,xU,?_⟩
  simp only [map_inv]
  rw [← one_div, ← map_one (f ∣_ U).lineMap]
  refine (h.restrict U).graph (re.pull _) ?_ ?_ (fun x => hz'.cuts x x.2)
  · intro y
    rw [← comap_comp, morphismRestrict_ι, comap_comp, stalk_comap,
      he, Ideal.map_span, Set.image_singleton]
    rfl
  · exact fun i x => (hz'.reg i x x.2).line

theorem graph_fiber {ι : Type} [Finite ι] (h : I.IsBlowup f)
    {L : Y.Line} {e : Y.Raw} (re : L.Reg e)
    (he : ∀ y, (I.comap f).stalk y = Ideal.span {e y})
    {Z : Scheme.{0}} (b : Z ⟶ X) [IsClosedImmersion b] [Subsingleton Z]
    {z : Z} (fg : FGAt (b z) I.stalk) {t : ι → X.Os (b z)}
    (ht : I.stalk (b z) = Ideal.span (Set.range t))
    {E : Scheme.{0}} {i : E ⟶ Y} {p : E ⟶ Z}
    (sq : IsPullback i p f b) :
    ∃ g : E ⟶ Z ⨯ PSpace ι, IsClosedImmersion g ∧ g ≫ prod.fst = p ∧
      (g.lineMap (PSpace.relO1 Z ι)).Isomorphic (i.lineMap L⁻¹) := by
  obtain ⟨U, bzU, g, _, lg⟩ := h.graph_local re he fg ht
  let u := IsOpenImmersion.lift U.ι b (by
    rw [Opens.range_ι]
    rintro _ ⟨z',rfl⟩
    rwa [Subsingleton.elim z' z])
  have uu : u ≫ U.ι = b := IsOpenImmersion.lift_fac ..
  obtain ⟨j, jY, jU⟩ := (isPullback_morphismRestrict f U).flip.exists_lift i (p ≫ u)
    (by rw [sq.w, Category.assoc, uu])
  refine ⟨prod.lift p (j ≫ g), ?_, prod.lift_fst .., ?_⟩
  · have ci := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
    have := @IsClosedImmersion.of_comp _ _ _ j _ (jY.symm ▸ ci) inferInstance
    have : Mono u := mono_of_mono_fac uu
    have : IsClosedImmersion (prod.lift p (j ≫ g) ≫ prod.map u (𝟙 _)) := by
      have e : prod.lift p (j ≫ g) ≫ prod.map u (𝟙 _) = j ≫ prod.lift (f ∣_ U) g := by
        ext <;> simp [jU]
      rw [e]
      infer_instance
    exact IsClosedImmersion.of_comp _ (prod.map u (𝟙 _))
  · rw [PSpace.prod_lift_lineMap_relO1, ← jY, Hom.comp_lineMap, Hom.comp_lineMap]
    exact lg.pull j

/-- Exceptional over a smooth rational point, as a relatively polarized scheme.
Assume the blowup is surjective (true away from the degenerate case of blowing
up a point on a zero-dimensional component). -/
theorem exceptional {k : Type} [Field k] (s : X ⟶ Sp k) [Smooth s]
    {b : Sp k ⟶ X} [IsClosedImmersion b] (hb : b ≫ s = 𝟙 _)
    (h : b.ker.IsBlowup f) [Surjective f]
    {L : Y.Line} {e : Y.Raw} (re : L.Reg e)
    (he : ∀ y, (b.ker.comap f).stalk y = Ideal.span {e y})
    {E : Scheme.{0}} {i : E ⟶ Y} {p : E ⟶ Sp k}
    (sq : IsPullback i p f b) (z : Sp k) :
    ∃ (ι : Type) (_ : Finite ι), Nat.card ι = s.rdim (b z) ∧
    ∃ g : E ⟶ Sp k ⨯ PSpace ι, IsIso g ∧ g ≫ prod.fst = p ∧
      (g.lineMap (PSpace.relO1 (Sp k) ι)).Isomorphic (i.lineMap L⁻¹) := by
  have hi : s.SmoothIdeal b.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨by rw [hb]; infer_instance, fun _ => s.smoothAt _⟩
  obtain ⟨ι, _, t, ht, ht'⟩ := hi.coord (b z)
    (b.support_ker.ge (subset_closure ⟨z,rfl⟩))
  have d := ht.rdim_closed ht'
  rw [hb, Hom.rdim_of_etale (𝟙 _), zero_add] at d
  obtain ⟨g,_,hg,lg⟩ := h.graph_fiber re he b (hi.fg.fgAt _) ht' sq
  refine ⟨ι, ‹_›, d.symm, g, ?_, hg, lg⟩
  have ci := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have ker := ker_of_closed_pullback sq
  have sur := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  obtain ⟨w,-⟩ := p.surjective z
  have smooth := h.exceptional_smooth hi i ker
  have rdim (x : E) : (i ≫ f ≫ s).rdim x + 1 = Nat.card ι := by
    rw [h.exceptional_rdim hi i ker, ← Hom.comp_apply, sq.w, Hom.comp_apply,
      Subsingleton.elim (p x) z, d]
  have : Flat g := g.flat_of_smooth_lqf (i ≫ f ≫ s) prod.fst fun x => by
    rw [PSpace.rdim_fst, ← rdim x, Nat.add_sub_cancel]
  have : Nonempty E := ⟨w⟩
  have : Nonempty ι := (Nat.card_pos_iff.mp (by rw [← rdim w]; omega)).1
  have := g.isDominant_of_flat
  exact Flat.isIso_of_surjective_of_mono g

theorem isDominant (h : I.IsBlowup f) (d : Dense (I.support.compl : Set X)) :
    IsDominant f := by
  let U : X.Opens := I.support.compl
  have : IsDominant U.ι :=
    (isDominant_iff _).mpr (by rwa [DenseRange, Opens.range_ι])
  have := h.isIso_restrict U fun _ h => h
  have : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ U).ι _

theorem irreducibleSpace [PreirreducibleSpace X] (h : I.IsBlowup f)
    (ne : (I.support.compl : Set X).Nonempty) :
    IrreducibleSpace Y := by
  let U : X.Opens := I.support.compl
  have := U.ι.isOpenEmbedding.preirreducibleSpace
  have : IrreducibleSpace U.toScheme := ⟨ne.to_subtype⟩
  have : IsDominant (f ⁻¹ᵁ U).ι := (isDominant_iff _).mpr (by
    rw [DenseRange, Opens.range_ι]
    have hd := h.isCartier.dense_compl
    rwa [support_comap] at hd)
  have := h.isIso_restrict U fun _ h => h
  let g := inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have hi := ((IrreducibleSpace.isIrreducible_univ _).image g g.continuous.continuousOn).closure
  rw [Set.image_univ, g.denseRange.closure_range] at hi
  exact (irreducibleSpace_def _).mpr hi

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
