module

public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.MiniEtale
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! Finiteness on rational fibres. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory TopologicalSpace Set

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Dot under a rational point. -/
abbrev spot (x : X (baseAlg k)) : pt k ⟶ X := (ptIso _).hom ≫ ofPoint x

lemma spot_comp (x : X (baseAlg k)) (f : X ⟶ Y) : spot x ≫ f = spot (f.app x) :=
  hom_ext fun _ _ => f.naturality ..

lemma beneath (x : X (baseAlg k)) :
    bpt ((ptIso _).hom ≫ ofPoint x) = ratPt x := by
  rw [bpt_comp]
  have : bpt (ptIso k).hom = ratPt (𝟙 (baseAlg k)) := by
    change ratPt ((ptIso k).hom.app ()) = _
    exact congrArg _ ((fromBase_unique _).symm.trans (fromBase_unique _))
  erw [this,ptMap_ratPt,ofPoint_id]

lemma spot_bpt (x : X (baseAlg k)) : bpt (spot x) = ratPt x := beneath x

abbrev Rf (f : X ⟶ Y) (y : Y (baseAlg k)) := {x // f.app x = y}

def RatFin (f : X ⟶ Y) := ∀ y, Finite (Rf f y)

namespace RatFin

open Langlands

variable {f : X ⟶ Y} {g : Y ⟶ Z}

def compEquiv (f : X ⟶ Y) (g : Y ⟶ Z) (z : Z (baseAlg k)) :
    Rf (f ≫ g) z ≃ Σ y : Rf g z, Rf f y where
  toFun x := ⟨⟨f.app x,x.prop⟩,⟨x,rfl⟩⟩
  invFun s := ⟨s.2, by rw [comp_app,s.2.prop]; exact s.1.prop⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y,h⟩,x,e⟩; dsimp at e; subst y; rfl

lemma comp (hf : RatFin f) (hg : RatFin g) : RatFin (f ≫ g) := by
  intro z
  have : ∀ y, Finite (Rf f y) := hf
  have := hg z
  exact Finite.of_injective _ (compEquiv f g z).injective

lemma of_comp (h : RatFin (f ≫ g)) : RatFin f := by
  intro y
  have := h (g.app y)
  exact Finite.of_injective (fun x => (⟨x,congrArg g.app x.prop⟩ : Rf (f ≫ g) (g.app y)))
    (fun _ _ h => Subtype.ext (congrArg (fun u : Rf (f ≫ g) (g.app y) => u.val) h))

section
variable {W : Space k} {a : W ⟶ X} {p : W ⟶ Z} {b : Z ⟶ Y}

def baseEquiv (s : IsPullback a p f b) (z : Z (baseAlg k)) :
    Rf p z ≃ Rf f (b.app z) :=
  Equiv.ofBijective (fun w => ⟨a.app w, by rw [← comp_app,s.w,comp_app,w.prop]⟩) (by
    constructor
    · exact fun w v h => Subtype.ext (s.app_ext (congrArg Subtype.val h) (w.prop.trans v.prop.symm))
    · intro x
      obtain ⟨w,h,e⟩ := s.exists_app x z x.prop
      exact ⟨⟨w,e⟩,Subtype.ext h⟩)

lemma base (hf : RatFin f) (s : IsPullback a p f b) : RatFin p := by
  intro z
  have := hf (b.app z)
  exact Finite.of_injective _ (baseEquiv s z).injective

end

variable [ChartDimAPI k]

set_option backward.isDefEq.respectTransparency.types false in
lemma of_isoAt (hx : Charted X) (hi : ∀ x, IsolatedAt f (spot x)) : RatFin f := by
  intro y
  have := hx.noetherian
  let s := range (fun x : Rf f y => ratPt x.val)
  have : DiscreteTopology s := by
    refine discreteTopology_iff_isOpen_singleton.mpr ?_
    rintro ⟨-, x, rfl⟩
    obtain ⟨u,hu,hx,h⟩ := hi x
    rw [spot_bpt] at hx h
    convert hu.preimage continuous_subtype_val using 1
    ext ⟨-,x',rfl⟩
    simp only [mem_singleton_iff,Subtype.mk.injEq,mem_preimage]
    exact ⟨fun e => e.symm ▸ hx, fun hx' => h _ hx' (by rw [ptMap_ratPt,ptMap_ratPt,x.prop,x'.prop])⟩
  have : Finite s := finite_of_compact_of_discrete
  exact Finite.of_injective (fun x => (⟨ratPt x,mem_range_self x⟩ : s))
    fun _ _ h => Subtype.ext (hx.ratPt_injective (congrArg Subtype.val h))
lemma of_etale (hx : Charted X) (hy : Charted Y) (hf : Etale f) : RatFin f := by
  intro y
  have := hx.noetherian
  have := hx.quasiSober
  have := hx.t0
  have := hy.t0
  obtain ⟨C,fin,cl,irr,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    ((hy.isClosed_ratPt y).preimage (continuous_ptMap f))
  let s := ptMap f ⁻¹' {ratPt y}
  have hs : s.Finite := by
    rw [show s = _ from e]
    refine fin.sUnion (fun t h => ?_)
    have i := (irr _ h).isGenericPoint_genericPoint (cl _ h)
    have a := i.mem
    have b : ptMap f _ = ratPt y := e.symm ▸ (show _ ∈ ⋃₀ C from ⟨t,h,a⟩)
    have c := hy.isClosed_ratPt y
    rw [← isMax_iff_closed,← dimCl_eq_zero,← b,hx.dimCl_etale hy hf,dimCl_eq_zero,isMax_iff_closed] at c
    rw [← i.def,c.closure_eq]
    exact finite_singleton _
  have := hs.fintype
  exact Finite.of_injective (fun x => (⟨ratPt x, (ptMap_ratPt _ _).trans (congrArg _ x.prop)⟩ : s))
    fun _ _ h => Subtype.ext (hx.ratPt_injective (congrArg Subtype.val h))

variable [IsAlgClosed k]

lemma of_mini (hx : Charted X) (hy : Charted Y) (hf : MiniEtale f) : RatFin f := by
  obtain ⟨U,u,hu,s⟩ := hx.atlas
  intro y
  have := of_etale hu.charted hy (hf hu).etale y
  refine Finite.of_surjective (fun w : Rf (u ≫ f) y => ⟨_,w.prop⟩) ?_
  rintro ⟨x,e⟩
  obtain ⟨w,rfl⟩ := hu.charted.exists_ratPt_lift hx (s (ratPt x))
  exact ⟨⟨w,e⟩,rfl⟩

lemma fiber (h : RatFin f) (hx : Charted X) (hy : Charted Y) (y) :
    ptMap f ⁻¹' {ratPt y} = range (fun x : Rf f y => ratPt x.val) := by
  have := h y
  refine Subset.antisymm ?_ (range_subset_iff.mpr fun x =>
    (ptMap_ratPt _ _).trans (congrArg _ x.prop))
  have c : IsClosed (range fun x : Rf f y => ratPt x.val) := by
    rw [range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => hx.isClosed_ratPt _
  intro x h
  by_contra hz
  obtain ⟨a,e,d⟩ := hx.exists_ratPt
    ((((hy.isClosed_ratPt y).preimage (continuous_ptMap f)).isLocallyClosed).inter
      c.isOpen_compl.isLocallyClosed) ⟨_,h,hz⟩
  exact d ⟨⟨a,hy.ratPt_injective ((ptMap_ratPt _ _).symm.trans e)⟩,rfl⟩

lemma isolated (h : RatFin f) (hx : Charted X) (hy : Charted Y) (x) :
    IsolatedAt f (spot x) := by
  have := h (f.app x)
  unfold IsolatedAt
  rw [spot_bpt,ptMap_ratPt]
  have c : IsClosed (⋃ a : Rf f (f.app x), ⋃ (_ : a.val ≠ x), {ratPt a}) :=
    isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => hx.isClosed_ratPt _
  refine ⟨_, c.isOpen_compl, fun m => ?_, ?_⟩
  · obtain ⟨_,ne,e⟩ := mem_iUnion₂.mp m
    exact ne (hx.ratPt_injective e).symm
  intro z m e
  obtain ⟨a,rfl⟩ := (h.fiber hx hy _).le (show z ∈ _ from e)
  apply congrArg
  exact not_ne_iff.mp fun ne => m (mem_iUnion₂.mpr ⟨a,ne,rfl⟩)

end RatFin
end OAI.NumberTheory.Langlands.AG
