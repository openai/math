module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype

/-!
# Open covers and gluing

Adapted from `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Subtype`, section Glue.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Limits

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W]

private theorem overlap {i : X → Z} {j : Y → Z} {f : X → W} {g : Y → W}
    (hi : OpenImm i) (hj : OpenImm j) (hf : Morph f) (hg : Morph g)
    (h : ∀ x y, i x = j y → f x = g y) :
    pullback.fst hi.morph.arrow.hom hj.morph.arrow.hom ≫ hf.arrow.hom =
      pullback.snd hi.morph.arrow.hom hj.morph.arrow.hom ≫ hg.arrow.hom := by
  have := hj.prop
  let A : SchFT ℂ := ⟨_, pullback.fst hi.morph.arrow.hom hj.morph.arrow.hom ≫ (model X).π⟩
  let a : A ⟶ model X := ⟨pullback.fst .., rfl⟩
  let b : A ⟶ model Y := ⟨pullback.snd .., by
    rw [← hj.morph.arrow.over, ← pullback.condition_assoc, hi.morph.arrow.over]⟩
  have : _root_.AlgebraicGeometry.IsReduced A.X :=
    isReduced_of_isOpenImmersion (pullback.fst hi.morph.arrow.hom hj.morph.arrow.hom)
  have e : a ≫ hi.morph.arrow = b ≫ hj.morph.arrow := SFT.Hom.ext pullback.condition
  suffices a ≫ hf.arrow = b ≫ hg.arrow from congrArg SFT.Hom.hom this
  apply SFT.Hom.ext_ratPt
  intro z
  obtain ⟨x,hx⟩ := (points X).surjective (a.pt z)
  obtain ⟨y,hy⟩ := (points Y).surjective (b.pt z)
  rw [SFT.pt_comp, SFT.pt_comp, ← hx, ← hy, hf.arrow_points, hg.arrow_points]
  refine congrArg (points W) (h x y ((points Z).injective ?_))
  rw [← hi.morph.arrow_points, ← hj.morph.arrow_points, hx, hy, ← SFT.pt_comp, e, SFT.pt_comp]

universe u
variable {ι : Type u} {U : ι → Type} [∀ i, Var (U i)]
  {v : ∀ i, U i → X} (hv : ∀ i, OpenImm (v i))
  (h : ∀ x, ∃ i, x ∈ range (v i))

include h in
lemma exists_of_cover (x : (model X).X) : ∃ i y, (hv i).morph.arrow.hom y = x := by
  have := fun i => (hv i).prop
  suffices x ∈ ⋃ i, range (hv i).morph.arrow.hom from mem_iUnion.mp this
  refine (preimage_supp_subset_iff .univ
    (constr_open (isOpen_iUnion (fun i => (hv i).morph.arrow.hom.isOpenEmbedding.isOpen_range)))).mp
    (fun x _ => ?_) (mem_univ x)
  obtain ⟨i,y,rfl⟩ := h x
  exact mem_iUnion.mpr ⟨i,supp y,(hv i).morph.hom_supp y⟩

include hv h in
def openCover : (model X).X.OpenCover :=
  have := fun i => (hv i).prop
  .mkOfCovers ι _ (fun i => (hv i).morph.arrow.hom) (exists_of_cover hv h)

include hv h in
theorem Morph.of_cover {f : X → Y} (hf : ∀ i, Morph (fun x => f (v i x))) : Morph f := by
  let V := openCover hv h
  let F : (model X).X ⟶ (model Y).X := V.glueMorphisms (fun (i : ι) => (hf i).arrow.hom)
    (fun (i j : ι) => overlap (hv i) (hv j) (hf i) (hf j) (fun _ _ e => congrArg f e))
  have eq (i) : (hv i).morph.arrow.hom ≫ F = (hf i).arrow.hom := V.ι_glueMorphisms _ _ i
  let F' : model X ⟶ model Y := ⟨F, V.hom_ext _ _ (by
    intro i
    change ι at i
    change (hv i).morph.arrow.hom ≫ _ = (hv i).morph.arrow.hom ≫ _
    rw [← Category.assoc, eq, (hf i).arrow.over, (hv i).morph.arrow.over])⟩
  refine .mk F' (fun x => ?_)
  obtain ⟨i,x,rfl⟩ := h x
  have e : (hv i).morph.arrow ≫ F' = (hf i).arrow := SFT.Hom.ext (eq i)
  rw [← (hv i).morph.arrow_points, ← SFT.pt_comp, e, (hf i).arrow_points]

theorem Morph.of_iUnion (s : ι → Set X) [∀ i, Fact (ZLC (s i))] (hs : ∀ i, ZO (s i))
    (hc : ∀ x, ∃ i, x ∈ s i) {f : X → Y}
    (hf : ∀ i, Morph (fun x : s i => f x)) : Morph f :=
  .of_cover (fun i => (hs i).openImm_val) (by simp_rw [Subtype.range_val]; exact hc) hf

end OAI.AlgebraicGeometry.ZilberPink.AG
