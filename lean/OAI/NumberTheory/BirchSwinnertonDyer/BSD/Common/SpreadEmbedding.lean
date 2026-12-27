module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadModelImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

/-!
# Spreading out dimension and abelian models
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


open Filter

lemma spreadable_isClosedImmersion : Spreadable @IsClosedImmersion := by
  rw [IsClosedImmersion.eq_proper_inf_monomorphisms]
  exact spreadable_isProper.inf spreadable_mono

namespace Sch

variable (X : Sch R) (n : ℕ)

/-- Smooth dimension `n` locus. -/
def dimensionOpen : X.scheme.left.Opens :=
  ⨆ (c : X.AffChart) (v : Fin n → c.S) (_ : Etale (c.toAffine v).scheme.left), c.opens

variable [Smooth X.scheme.hom]

lemma dimensionOpen_support [IsLocalRing S] {a : R →+* S} (x : X.pt a) :
    X.support x ∈ X.dimensionOpen n ↔ Module.finrank S (X.Tangent x) = n := by
  simp only [dimensionOpen, TopologicalSpace.Opens.mem_iSup, ← AffChart.contains_iff]
  constructor
  · rintro ⟨c,v,h,hc⟩
    rw [c.finrank_tangent hc v h]; simp
  · intro e
    obtain ⟨c,m,v,hc,h⟩ := X.exists_etale_chart x
    have : m = n := by rw [← e, c.finrank_tangent hc v h]; simp
    subst m
    exact ⟨c,v,h,hc⟩

lemma dimensionOpen_bc_iff (a : R →+* S) :
    X.bcProj a ⁻¹ᵁ ⊤ ≤ X.bcProj a ⁻¹ᵁ X.dimensionOpen n ↔
      SmoothOfRelativeDimension n (X.bc a).scheme.hom := by
  constructor
  · intro h
    have : Smooth (X.bc a).scheme.hom :=
      MorphismProperty.of_isPullback (X.isPullback_bc a) inferInstance
    refine smooth_dim_of_finrank_tangent ?_
    intro K _ b x
    have := h (show (X.bc a).support x ∈ _ from True.intro)
    rw [Scheme.Hom.mem_preimage, support_bc, dimensionOpen_support] at this
    exact this
  · intro h p _
    obtain ⟨K,_,b,x,rfl⟩ := exists_support_field p
    rw [Scheme.Hom.mem_preimage, support_bc, dimensionOpen_support]
    exact (X.bc a).finrank_tangent n x


omit [Smooth X.scheme.hom] in
lemma bc_smoothDim (h : SmoothOfRelativeDimension n X.scheme.hom) (a : R →+* S) :
    SmoothOfRelativeDimension n (X.bc a).scheme.hom := by
  have : Smooth (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc a) (SmoothOfRelativeDimension.smooth n _)
  refine smooth_dim_of_finrank_tangent ?_
  intro K _ b x
  exact X.finrank_tangent n x

end Sch

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

namespace RingNet.Base

variable {D : RingNet I S} {a : R →+* S} (b : D.Base a) {X Y : Sch R}

lemma eventually_dimension_aux [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom]
    (n : ℕ) (h : SmoothOfRelativeDimension n (X.bc a).scheme.hom) :
    ∀ᶠ i in atTop, SmoothOfRelativeDimension n (X.bc (b.of i)).scheme.hom := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  exact (b.eventually_le_open _ _ isCompact_univ
    ((X.dimensionOpen_bc_iff n a).mpr h)).mono fun _ hi => (X.dimensionOpen_bc_iff _ _).mp hi

lemma eventually_tail {i} {p : I → Prop}
    (h : ∀ᶠ j : Tail i in atTop, p j.val) : ∀ᶠ j in atTop, p j := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨j.val, fun k hjk => hj ⟨k,j.le.trans hjk⟩ hjk⟩

lemma eventually_dimension (hX : X.FP)
    (n : ℕ) (h : SmoothOfRelativeDimension n (X.bc a).scheme.hom) :
    ∀ᶠ i in atTop, SmoothOfRelativeDimension n (X.bc (b.of i)).scheme.hom := by
  obtain ⟨i,hi⟩ := (spreadable_smooth.obj b hX (SmoothOfRelativeDimension.smooth n _)).exists
  have := (hX.bc (b.of i)).qc
  apply eventually_tail (i := i)
  refine ((D.tailBase i).eventually_dimension_aux (X := X.bc (b.of i)) n ?_).mono ?_
  · change SmoothOfRelativeDimension n (X.bc ((D.ι i).comp (b.of i))).scheme.hom
    rwa [b.ι_of]
  · intro j hj
    rw [← b.map_of j.le]
    exact hj

end RingNet.Base

lemma Sch.NatHom.bcMap_prop_iff {a : R →+* S} {a' : R →+* T}
    {X Y : Sch R} (u : X.bc a ⟶ Y.bc a)
    (P : MorphismProperty Scheme) (i : S →+* T) (h : i.comp a = a') :
    P (u.bcMap i h).scheme.left ↔ P (u.bc i).scheme.left := by
  subst a'
  exact Iff.rfl

namespace Spreadable

variable {D : RingNet I S} {a : R →+* S} {X Y : Sch R}

lemma eventually_hom {P : MorphismProperty Scheme} (h : Spreadable P) (b : D.Base a)
    (hX : X.FP) (hY : Y.FP) (u : X.bc a ⟶ Y.bc a) (hu : P u.scheme.left) :
    ∀ᶠ i in atTop, ∃ v : X.bc (b.of i) ⟶ Y.bc (b.of i),
      P v.scheme.left ∧ v.bcMap _ (b.ι_of i) = u := by
  have := hX.qc
  have := hX.qs
  have := hY.lfp
  obtain ⟨i,v,rfl⟩ := b.exists_hom u
  apply RingNet.Base.eventually_tail (i := i)
  exact (h.holds (D.tailBase i) (hX.bc _) (hY.bc _) v
    ((v.bcMap_prop_iff P _ _).mp hu)).mono fun j hj =>
    ⟨_, (v.bcMap_prop_iff P _ _).mpr hj, b.bcMap_toLimit j.le v⟩

end Spreadable

variable {K : Type} [Field K]

namespace GS

/-- Abelian scheme of relative dimension `n`. -/
structure AbDim (G : GS R) (n : ℕ) : Prop where
  smoothDim : SmoothOfRelativeDimension n G.scheme.hom
  proper : IsProper G.scheme.hom
  connected : G.GeomConnected

lemma abDim (G : GS K) [G.IsAV] : G.AbDim G.dim :=
  ⟨G.smooth_dim,inferInstance,inferInstance⟩

namespace AbDim

variable {G H : GS R} {n : ℕ}

lemma isSmooth (h : G.AbDim n) : G.IsSmooth :=
  have := h.smoothDim
  ⟨_, SmoothOfRelativeDimension.smooth n G.scheme.hom⟩

lemma fp (h : G.AbDim n) : G.space.FP := by
  have : IsProper G.space.scheme.hom := h.proper
  have := h.smoothDim
  have : Smooth G.space.scheme.hom := SmoothOfRelativeDimension.smooth n G.scheme.hom
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma bc (h : G.AbDim n) (a : R →+* S) : (G.bc a).AbDim n := by
  have := h.connected
  refine ⟨?_,?_,inferInstance⟩
  · exact G.space.bc_smoothDim n h.smoothDim a
  · exact MorphismProperty.of_isPullback (P := @IsProper) (G.space.isPullback_bc a) h.proper

lemma of_iso (h : H.AbDim n) (e : G ≅ H) : G.AbDim n := by
  have := h.connected
  have := (isIso_scheme_iff e.hom).mpr inferInstance
  refine ⟨?_,?_,GeomConnected.of_iso e⟩
  · rw [← Over.w e.hom.scheme]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n) _ _).mpr
      h.smoothDim
  · rw [← Over.w e.hom.scheme]
    have := h.proper
    infer_instance

lemma isAV {G : GS K} (h : G.AbDim n) : G.IsAV :=
  have := h.proper
  have := h.isSmooth
  have := h.connected
  G.isAV_of_proper

lemma dim {G : GS K} (h : G.AbDim n) : G.dim = n :=
  have : SmoothOfRelativeDimension n G.space.scheme.hom := h.smoothDim
  have : Nonempty G.space.scheme.left := ⟨G.space.support (0 : G.pts K)⟩
  G.space.dim_eq n

end AbDim
end GS

namespace RingNet

variable [CharZero K]

lemma Base.eventually_abDim {D : RingNet I K} {a : R →+* K} (b : D.Base a)
    {G : GS R} (fp : G.space.FP) {n : ℕ} (h : (G.bc a).AbDim n) :
    ∀ᶠ i in atTop, (G.bc (b.of i)).AbDim n := by
  have := h.isSmooth
  have := h.connected
  filter_upwards [b.eventually_dimension fp n h.smoothDim, b.smooth_model fp]
    with i hd hi
  exact ⟨hd, hi.2.2.2 h.proper, hi.2.1⟩

lemma eventually_abDim (D : RingNet I K) (G : GS K) [G.IsAV] :
    ∀ᶠ i in atTop, ∃ H : GS (D.obj i), H.AbDim G.dim ∧ Nonempty (H.bc (D.ι i) ≅ G) := by
  obtain ⟨i,H,fp,⟨e⟩⟩ := D.descend_group G G.abDim.fp
  apply Base.eventually_tail (i := i)
  refine ((D.tailBase i).eventually_abDim fp (G.abDim.of_iso e)).mono fun j hj =>
    ⟨H.bc (D.map j.le),hj,?_⟩
  change Nonempty (H.bc ((D.ι _).comp (D.map j.le)) ≅ G)
  rw [D.ι_map]
  exact ⟨e⟩

end RingNet
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
