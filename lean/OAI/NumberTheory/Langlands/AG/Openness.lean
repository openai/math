module

public import OAI.NumberTheory.Langlands.AG.Shade
public import OAI.NumberTheory.Langlands.AG.Palette
public import OAI.NumberTheory.Langlands.AG.Branch.Defs
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Openness tests on colors and palettes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space _root_.CategoryTheory
variable {k : Type} [CommRing k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

/-- A subfunctor defined by avoiding a closed range, tested on the nose
after all extensions. -/
lemma OpenImm.of_avoid (f : Z ⟶ X) [Mono f] {W : Space k} {g : W ⟶ X}
    (hg : IsClosedMap (ptMap g)) {U : Set W.Pt} (ho : IsOpen U)
    (ht : ∀ {A} (x : X A), (∃ z, f.app z = x) ↔
      ∀ {B} (φ : A ⟶ B) (w : W B), g.app w = X.map φ x → ∀ p, point w p ∈ U) :
    OpenImm f := by
  refine .of_open _ (hg _ ho.isClosed_compl).isOpen_compl ?_
  intro A x
  rw [ht]
  constructor
  · rintro h p ⟨t, bad, eq⟩
    apply bad
    obtain ⟨z, hz, -⟩ := (pb.isPullback g (ofPoint x)).exists_pt t ((ptSpec A).symm p) (by simpa)
    rw [← hz]
    clear hz
    induction z with | point B w p =>
    exact h _ _ w.2 p
  · intro h B φ w e p
    by_contra bad
    exact h (primeMap φ p) ⟨_, bad, by rw [ptMap_point, e, point_map]⟩

namespace colors

lemma diagonal_open (h : FiniteMap f) (α : Type) :
    OpenImm (Space.diagonal (proj f α)) := by
  let π := proj f α
  let b := pb.fst π π ≫ π
  have l : pb.fst π π ≫ π = b := rfl
  have r : pb.snd π π ≫ π = b := (pb.condition ..).symm
  have ho : IsOpen {z | shade l z = shade r z} :=
    ((lc_shade l).prodMk (lc_shade r)) {c | c.1 = c.2}
  have : Mono (Space.diagonal (proj f α)) := (Space.mono_iff_injective _).mpr (fun _ => diagonal_injective _)
  refine .of_avoid _ (h.universallyClosed.pb_snd b).isClosedMap ho ?_
  intro A x
  constructor
  · rintro ⟨z, rfl⟩ B φ ⟨⟨w, y⟩, e⟩ he p
    change y = _ at he
    subst y
    rfl
  · intro hy
    rcases x with ⟨⟨x, y⟩, e⟩
    suffices x = y by subst y; exact ⟨x, rfl⟩
    apply read_injective
    refine Coloring.ext e ?_
    intro B φ z he he' p
    let pair : pb π π A := ⟨(x, y), e⟩
    have ez : f.app z = b.app ((pb π π).map φ pair) := by
      rw [b.naturality]; exact he.symm
    exact (color_shade l pair φ z he ez p).trans ((hy φ ⟨(_, _), ez⟩ rfl p).trans
      (color_shade r pair φ z he' ez p).symm)

end colors


lemma OpenImm.range_iff_residue (h : OpenImm f) (x : X A) (p : PrimeSpectrum A) :
    point x p ∈ Set.range (ptMap f) ↔ ∃ z, f.app z = X.map (toResidue p) x := by
  rw [← point_toResidue]
  constructor
  · intro e
    refine h.exists_lift_point _ ?_
    intro q
    rwa [Subsingleton.elim q ⊥]
  · rintro ⟨z, e⟩
    exact ⟨point z ⊥, by rw [ptMap_point, e]⟩

lemma Branch.range_diag (h : Branch f) (z z' : Z A) (e) (p : PrimeSpectrum A) :
    point (X := pb f f) ⟨(z, z'), e⟩ p ∈ Set.range (ptMap (Space.diagonal f)) ↔
      Z.map (toResidue p) z = Z.map (toResidue p) z' := by
  erw [h.diagonal.range_iff_residue]
  constructor
  · rintro ⟨w, ew⟩
    exact (congrArg (pb.fst ..).app ew.symm).trans (congrArg (pb.snd ..).app ew)
  · intro e
    exact ⟨_, Subtype.ext (Prod.ext rfl e)⟩

namespace colors

lemma color_ink (x : colors f α A) (φ : A ⟶ B) (z : Z B) (e e') (p) :
    (read x).color φ z e p =
      ink ((colors f α).map φ x) z e' p := by
  unfold ink
  simp only [read_map]
  exact congrFun (Coloring.congr rfl (Category.comp_id φ).symm rfl) _

end colors

open colors

lemma palette.open_inclusion (h : Branch f) (α : Type) :
    OpenImm (palette.inclusion f α) := by
  let π := colors.proj f (Option α)
  let b := pb.fst f f ≫ f
  let a := pb.fst b π
  let c := pb.snd b π
  let l : pb b π ⟶ pb f π := pb.lift (a ≫ pb.fst ..) c (pb.condition ..)
  let r : pb b π ⟶ pb f π := pb.lift (a ≫ pb.snd ..) c (by
    rw [Category.assoc, ← pb.condition f]; exact pb.condition ..)
  have w : 𝟙 _ ≫ π = π := Category.id_comp π
  let D := Set.range (ptMap (Space.diagonal f))
  have ho : IsOpen {t | shade w (ptMap l t) ≠ none → shade w (ptMap r t) ≠ none →
      ptMap a t ∈ D} := by
    simp only [imp_iff_not_or, ne_eq, not_not]
    exact (((lc_shade w) {none}).preimage (continuous_ptMap l)).union <|
      (((lc_shade w) {none}).preimage (continuous_ptMap r)).union <|
        h.diagonal.isOpen.preimage (continuous_ptMap a)
  have : Mono (palette.inclusion f α) :=
    (Space.mono_iff_injective _).mpr (fun _ _ _ => Subtype.ext)
  have hu := h.finiteMap.universallyClosed
  refine .of_avoid _ (((hu.pb_fst f).comp hu).pb_snd π).isClosedMap ho ?_
  intro A x
  constructor
  · rintro ⟨x, rfl⟩ B φ ⟨⟨⟨⟨z, z'⟩, e⟩, y⟩, e₀⟩ ey p h₁ h₂
    let q := (palette f α).map φ x
    change y = _ at ey
    subst y
    apply (h.range_diag z z' e p).mpr
    exact (palette.single q) (𝟙 B) p z z'
      ((X.map_id _).trans e₀.symm)
      ((X.map_id _).trans (e₀.symm.trans e)) h₁ h₂
  · intro hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    intro B φ p z z' e e' h₁ h₂
    have u := e.symm.trans e'
    have v : f.app z = π.app ((colors f (Option α)).map φ x) := e.symm.trans (π.naturality ..).symm
    rw [color_ink _ _ _ _ v] at h₁
    rw [color_ink _ _ _ _ (u.symm.trans v)] at h₂
    exact (h.range_diag z z' u p).mp (hx φ ⟨(⟨(z, z'), u⟩, _), v⟩ rfl p h₁ h₂)


lemma palette.diagonal_open (h : Branch f) (α : Type) :
    OpenImm (Space.diagonal (palette.proj f α)) :=
  (colors.diagonal_open h.finiteMap (Option α)).base <|
    diag_sq (show palette.inclusion f α ≫ colors.proj .. = palette.proj f α ≫ 𝟙 _ from rfl)
      (fun e _ => Subtype.ext e)


lemma colors.open_empty (h : FiniteMap f) (cf : Colorable f) (α : Type) [IsEmpty α] :
    OpenImm (colors.proj f α) := by
  have : Mono (colors.proj f α) :=
    (Space.mono_iff_injective _).mpr (fun _ _ _ e =>
      colors.read_injective (Coloring.ext e (fun _ _ _ _ _ _ => Subsingleton.elim ..)))
  refine .of_avoid _ h.universallyClosed.isClosedMap isOpen_empty ?_
  intro A x
  constructor
  · rintro ⟨z, rfl⟩ B φ w e p
    exact isEmptyElim ((read z).color φ w e.symm p)
  · intro hx
    have : IsEmpty (pb f (ofPoint x)).Pt := by
      constructor
      intro q
      induction q with | point A z p => exact hx _ _ z.2 p
    obtain ⟨a, ha, -⟩ := exists_shade cf (isEmptyElim : (pb f (ofPoint x)).Pt → α)
      ((IsLocallyConstant.iff_eventually_eq _).mpr (fun q => isEmptyElim q))
    exact ⟨_, (heart ha (𝟙 _)).trans (X.map_id _)⟩

end OAI.NumberTheory.Langlands.AG
