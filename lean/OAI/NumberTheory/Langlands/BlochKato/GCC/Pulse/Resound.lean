module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Propose
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-! # Tensoriality of the proposal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Semi

variable {p : ℕ} [Fact p.Prime] [PeriodRings] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  (D : Wall ι W)
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

variable [GeoAPI] (k : KF W e) (z : (QpBar p)ˣ)
  {X Y : FRep (QpBar p) (AbsGal F)}

theorem propose_eq (hx : Eligible X) (x : X) :
    across ι X (propose D k z X x) =
      (D.see e (slot ι X hx) k).val (across ι X (heat ι z X x)) := by
  rw [propose, dite_eq_left (original_map.mpr hx)]
  exact (across ι X).apply_symm_apply _

variable [GeoWeightPurity]

theorem propose_pure (hx : Eligible X) {w : ℤ} (hw : X.HasWeight ι w) (x : X) :
    across ι X (propose D k z X x) =
      (ι z.val ^ w) • (D.see e (slot ι X hx) k).val (across ι X x) := by
  have hs : heat ι z X x = (z.val ^ w) • x :=
    heat_thermal hx X w hw (.id _) x
  rw [propose_eq D k z hx,hs, map_smulₛₗ, map_smul, map_zpow₀]
  rfl

theorem propose_one :
    propose D k z 1 = 1 := by
  let X : FRep (QpBar p) (AbsGal F) := 1
  have h : Eligible X := eligible_one
  refine LinearMap.ext fun x => (across ι X).injective ?_
  rw [propose_pure D k z h hasWeight_one, D.see_artin _ _ (openKer_one.map _),
      zpow_zero, one_smul]
  exact X.ρ_toMap _ _ _

theorem propose_restrict {U : FRep (QpBar p) (AbsGal ℚ)} (hu : Eligible U) :
    propose D k z (U.galRes e) = propose D (home (k : W)) z U := by
  have hx := hu.galRes e
  refine LinearMap.ext fun x => (across ι _).injective ?_
  rw [propose_eq D k z hx, heat_restrict hu e hx]
  show _ = across ι U _
  rw [propose_eq D _ z hu, D.see_self]
  exact D.respect e (slot ι _ hx) (slot ι U hu) (.id _) k _

variable [IndGeomAPI]

theorem propose_natural (hx : Eligible X) (hy : Eligible Y) (f : X.Hom Y) (x : X) :
    propose D k z Y (f x) = f (propose D k z X x) := by
  have hm x : across ι Y (f x) = f.map ι.toRingHom (across ι X x) :=
    (f.map_toMap ..).symm
  apply (across ι Y).injective
  rw [hm, propose_eq D k z hx, propose_eq D k z hy,
    heat_natural hx hy, hm]
  exact (D.natural (s := slot ι X hx) (t := slot ι Y hy) e _ k _).symm

open scoped TensorProduct
open Factory

omit [GeoWeightPurity] in
private theorem lift [LAG.CompactAPI] (h : Restored D) :
    ∃ r : level ι e, ∀ s : Slot ι F, (D.see e s k).val = (render e s).ρ r := by
  obtain ⟨H,_,_,_,M,i,_,f,hi,_⟩ := h
  have hp : i k ∈ KF H e := by
    rw [mem_KF,Wall.gal_eq (fun s => hi s k)]
    exact (mem_KF ..).mp k.property
  let l : KF H e := ⟨i k,hp⟩
  obtain ⟨u,hu⟩ := exists_tour f
  refine ⟨u.west e l, fun s => ?_⟩
  have he : M.see e s l = D.see e s k := Wall.see_eq (fun t => hi t k) s
  rw [← he]
  exact hu.see e s l

omit [GeoWeightPurity] in
private theorem see_tensor [LAG.CompactAPI] (h : Restored D)
    (a b c : Slot ι F) (f : c.val.Equiv (a.val.tensor b.val)) (v : c.val) :
    f ((D.see e c k).val v) =
      TensorProduct.map (D.see e a k).val (D.see e b k).val (f v) := by
  obtain ⟨r,hr⟩ := lift D k h
  rw [hr,hr,hr]
  refine dense_hom (east_dense ι e) (render_algebraic e c)
    ((render_algebraic e a).tensor (render_algebraic e b))
    f.toLinearEquiv.toLinearMap (fun σ x => ?_) r v
  rw [render_east, FRep.ρ_tensor, render_east, render_east]
  exact f.comm σ x

omit [GeoWeightPurity] [GeoAPI] [IndGeomAPI] [PeriodRings] [NumberField F] in
private theorem ferry :
    ∃ f : ((X.tensor Y).map ι.toRingHom).Equiv
          ((X.map ι.toRingHom).tensor (Y.map ι.toRingHom)),
    ∀ x y, f (across ι (X.tensor Y) (x ⊗ₜ y)) =
      across ι X x ⊗ₜ[ℂ] across ι Y y := by
  let := ι.toRingHom.toAlgebra
  refine ⟨baseChangeTensorEquiv ℂ X Y, fun x y => ?_⟩
  change TensorProduct.AlgebraTensorModule.distribBaseChange (QpBar p) ℂ X Y
    ((1 : ℂ) ⊗ₜ (x ⊗ₜ y)) = _
  simp
  rfl

theorem propose_tensor [LAG.CompactAPI] (h : Restored D)
    (hx : Eligible X) (hy : Eligible Y) (x : X) (y : Y) :
    propose D k z (X.tensor Y) (x ⊗ₜ y) =
      propose D k z X x ⊗ₜ[QpBar p] propose D k z Y y := by
  have ht := hx.tensor hy
  let a := slot ι X hx
  let b := slot ι Y hy
  let c := slot ι _ ht
  obtain ⟨f,hf⟩ := ferry (X := X) (Y := Y) (ι := ι)
  apply (across ι (X.tensor Y)).injective
  apply (show Function.Injective f from f.injective)
  rw [hf, propose_eq D k z ht, propose_eq D k z hx, propose_eq D k z hy,
    heat_tensor hx hy ht, see_tensor D k h a b c f, hf,
    TensorProduct.map_tmul]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
