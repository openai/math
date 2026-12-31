module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! # Lift at arbitrary alg closed field -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Charted
open Space

variable {k l : Type} [Field k] [Field l] (σ : k →+* l) {X Y : Space k}


private lemma surj_bc {f : X ⟶ Y} (hf : Function.Surjective (ptMap f)) :
    Function.Surjective (ptMap (f.baseChange σ)) := by
  intro v
  cases v with | point A y p =>
  obtain ⟨t,e⟩ := hf (point (X:=Y) (A:=restrictAlg σ A) y p)
  cases t with | point B x q =>
  erw [ptMap_point, point_eq_iff] at e
  obtain ⟨D,φ,ψ,r,-,hp,e⟩ := e
  obtain ⟨C,j,u,rfl⟩ := restrictAlg_factor σ ψ
  let z : X.baseChange σ C := X.map (φ ≫ u.inv) x
  let q' : PrimeSpectrum C := (primeMap u.hom r : PrimeSpectrum (restrictAlg σ C))
  refine ⟨point z q',?_⟩
  have hp' : p = primeMap j q' := hp.symm.trans (primeMap_comp ..)
  have eq : (f.baseChange σ).app z = (Y.baseChange σ).map j y := by
    change f.app (X.map _ x) = Y.map (restrictMap σ j) y
    erw [f.naturality,Y.map_comp,e,← Y.map_comp]
    rw [Category.assoc, u.hom_inv_id,Category.comp_id]
  rw [ptMap_point,eq,point_map,← hp']

variable [IsAlgClosed l]

private lemma rat_bc (h : PerfectQP X) {s : Set (X.baseChange σ).Pt}
    (hs : IsLocallyClosed s) (hn : s.Nonempty) : ∃ x, ratPt x ∈ s := by
  obtain ⟨p,hp,_,_,Z,_,⟨e⟩⟩ := h
  let f := (e.hom ≫ perfection.proj p Z).baseChange σ
  have : CharP l p := CharP.of_ringHom_of_ne_zero σ p hp.out.ne_zero
  have g : PerfectEquiv p f := fun A hA =>
    let T := (PerfectEquiv.of_isIso p e.hom).comp (.proj p Z)
    @T (restrictAlg σ A) hA
  have a := g.isHomeomorph
  have hl : FiniteType (toPt (Z.baseChange σ)) := (QP.finiteType Z).baseChange σ
  obtain ⟨z,w,hw,ew⟩ := hl.locallyFiniteType.exists_ratPt
    (hs.image a.isInducing (by rw [a.surjective.range_eq]; exact isOpen_univ.isLocallyClosed))
    (hn.image _)
  obtain ⟨x,rfl⟩ := (g (.of l l)).surjective z
  obtain rfl := a.injective (ew.trans (ptMap_ratPt _ x).symm)
  exact ⟨x,hw⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma lift_bc (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y}
    (hf : Function.Surjective (ptMap f)) (y : Y.baseChange σ (.of l l)) :
    ∃ x, (f.baseChange σ).app x = y := by
  have hi : Immersion (ofPoint y) :=
    Diag.cancel Immersion (Immersion.of_isIso (ptIso l).inv)
      (show Immersion (Space.diagonal (toPt (Y.baseChange σ))) from hy.diagonal.baseChange σ)
  have him : ∀ {X Y : Space l} {i : X ⟶ Y},
      Immersion i → IsLocallyClosed (Set.range (ptMap i)) := by
    rintro U V i ⟨_, j, k, hj, hk, rfl⟩
    rw [ptMap_comp', Set.range_comp]
    exact hj.pt.isClosed_range.isLocallyClosed.image hk.pt.isInducing hk.isOpen.isLocallyClosed
  obtain ⟨U,u,hu,hp⟩ := hx.atlas
  have h := surj_bc σ (f := u ≫ f) (by rw [ptMap_comp']; exact hf.comp hp)

  have : Nonempty (Spec (.of l l)).Pt := ⟨ratPt (𝟙 _)⟩
  let v := (u ≫ f).baseChange σ
  obtain ⟨w,hw⟩ := rat_bc σ hu.domain ((him hi).preimage (continuous_ptMap v))
    ((Set.range_nonempty _).preimage h)
  refine ⟨(u.baseChange σ).app w,?_⟩
  obtain ⟨g,hg⟩ := hi.exists_lift (by
      intro A z
      rw [mem_red]
      exact FLocal.of_forall (fun φ => ⟨_, inferInstance, 𝟙 _, fun _ => trivial, z ≫ φ, rfl⟩))
    (ofPoint (v.app w)) (by
      rw [range_ptMap_ofPoint]
      rintro _ ⟨p,rfl⟩
      rw [Subsingleton.elim p ⊥]
      exact hw)
  have ex := congrArg (·.app (𝟙 _)) hg.symm
  have ef : g.app (𝟙 _) = 𝟙 _ := (fromBase_unique _).symm
  rw [ofPoint_id, comp_app,ef,ofPoint_id] at ex
  exact ex

public lemma geo_reach (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Function.Surjective (ptMap f))
    [Algebra k l] : Function.Surjective (f.app (A := CommAlgCat.of k l)) := by
  let σ := algebraMap k l
  have e : restrictAlg σ (.of l l) = CommAlgCat.of k l := by
    unfold restrictAlg
    dsimp
    congr
    funext r x; exact (Algebra.smul_def r (x : l)).symm
  rw [← e]
  exact lift_bc σ hx hy hf

end OAI.NumberTheory.Langlands.AG.Charted
