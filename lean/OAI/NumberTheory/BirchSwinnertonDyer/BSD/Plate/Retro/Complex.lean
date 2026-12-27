module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Algebraize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Interpolation
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
# Riemann existence over `ℂ`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate.Retro
open Sch _root_.Topology Topology

variable {T : Type} [TopologicalSpace T] {Z : Sch ℂ}
local notation "σ" => RingHom.id ℂ

open Polynomial

private lemma sepFiber {U : Type} [TopologicalSpace U] {p : T → U} (hp : IsFiniteCover p)
    (f : T → ℂ) (x : U) :
    (fiberPoly p f x).Separable ↔ Set.InjOn f (p ⁻¹' {x}) := by
  let := (hp.finite x).fintype
  rw [fiberPoly,finprod_eq_prod_of_fintype,separable_prod_X_sub_C_iff]
  exact Set.injOn_iff_injective.symm

private lemma rootFiber {U : Type} [TopologicalSpace U] {p : T → U} (hp : IsFiniteCover p)
    (f : T → ℂ) (x : U) (z : ℂ) :
    (fiberPoly p f x).eval z = 0 ↔ ∃ t, p t = x ∧ z = f t := by
  let := (hp.finite x).fintype
  rw [fiberPoly,finprod_eq_prod_of_fintype,eval_prod,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma model_root {p : T → Z.pt σ} (hp : IsFiniteCover p)
    {R : Type} [CommRing R] (a : ℂ →+* R) (i : spec a ⟶ Z)
    (P : R[X]) (hm : P.Monic) (hs : P.Separable) (f : T → ℂ) (hf : Continuous f)
    (he : ∀ x : (spec a).pt σ, P.map x.1 = fiberPoly p f (i.app σ x)) :
    HasModel p i := by
  have := isSeparated_spec_hom a
  let q := (rootProj a P).app σ
  let c := rootCoord a P σ
  have hu := rootProj_cover a P hm hs
  let w := i.app σ
  have sq := TopPB.obj hp.continuous (i.continuous_app σ)
  let g := TopPB.fst p w
  let r := TopPB.snd p w
  have ex (x) (z) :
      (∃ y, q y = x ∧ c y = z) ↔ ∃ t, p t = w x ∧ z = f t := by
    rw [root_exists,he,rootFiber hp]
  have inj (x : (spec a).pt σ) : Set.InjOn f (p ⁻¹' {i.app σ x}) := by
    rw [← sepFiber hp, ← he]
    exact hs.map
  choose l he hc using fun y : TopPB.Obj p w => (ex (r y) (f (g y))).mpr ⟨_,y.2,rfl⟩
  have cl : Continuous l :=
    root_continuous a P _ _
      (sq.continuous_snd.congr fun y => (he y).symm)
      ((hf.comp sq.continuous_fst).congr fun y => (hc y).symm)
  have hl : IsHomeomorph l := by
    have lh := IsLocalHomeomorph.of_comp (show IsLocalHomeomorph (q ∘ l) from
      (show q ∘ l = r from funext he).symm ▸
        (hp.pull sq).isCoveringMap.isLocalHomeomorph)
      (hu.top _).isCoveringMap.isLocalHomeomorph cl
    refine ⟨cl,lh.isOpenMap,?_,?_⟩
    · intro y z e
      have er : r y = r z := by rw [← he,e,he]
      have hz : p (g z) = w (r y) := by rw [er]; exact z.2
      refine sq.ext (inj (r y) y.2 hz ?_) er
      change f (g y) = f (g z)
      rw [← hc,e,hc]
    · intro y
      obtain ⟨t,ht,h⟩ := (ex _ _).mp ⟨y,rfl,rfl⟩
      let x : TopPB.Obj p w := ⟨(t,q y),ht⟩
      exact ⟨x,root_ext _ _ _ (he x) ((hc x).trans h.symm)⟩
  let e := hl.homeomorph
  have pb : TopPB e.symm q r id :=
    .of_isHomeomorph sq.continuous_snd e.symm.isHomeomorph
      (Homeomorph.refl _).isHomeomorph fun y =>
        (he _).symm.trans (congrArg q (e.apply_symm_apply y))
  exact ⟨_,_,hu,_,pb.paste_horiz sq⟩

private lemma model_base {ι : Type} [Fintype ι] (d : MvPolynomial ι ℂ)
    {p : T → (base d).pt σ} (hp : IsFiniteCover p) :
    HasModel p (𝟙 _) := by
  have := smooth_base d
  have := isSeparated_spec_hom (baseMap d)
  have := qc_spec (baseMap d)
  refine HasModel.global hp.continuous (fun x => ?_)
  obtain ⟨f,P,hf,inj,hm,e⟩ := interpolate d hp x
  obtain ⟨s,ne,hs⟩ := spread_separable x.1 P
    (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero)
    (by rw [e, sepFiber hp]; exact inj)
  let a := baseMap d
  let j := algebraMap (Localization.Away d) (Localization.Away s)
  let i := locProj a s
  refine ⟨_,i,inferInstance,(range_locProj ..).mpr (isUnit_iff_ne_zero.mpr ne),
    model_root hp (j.comp a) i (P.map j) (hm.map _)
      (hs j (IsLocalization.Away.algebraMap_isUnit s)) f hf (fun y => ?_)⟩
  rw [Polynomial.map_map]
  exact e (i.app σ y)

theorem model_complex [Smooth Z.scheme.hom] [IsSeparated Z.scheme.hom]
    [QuasiCompact Z.scheme.hom] {p : T → Z.pt σ} (hp : IsFiniteCover p) :
    HasModel p (𝟙 _) := by
  refine HasModel.global hp.continuous (fun x => ?_)
  obtain ⟨n,d,hd,h⟩ := project x
  obtain ⟨c,j,hx,hj⟩ := h d dvd_rfl hd
  refine ⟨_,c.hom,inferInstance,⟨_,c.app_liftPt hx⟩,?_⟩
  have := smooth_base d
  have := isSeparated_spec_hom (baseMap d)
  have := isSeparated_spec_hom c.a
  have := (spec c.a).t2Space_pt σ
  have sq := TopPB.obj hp.continuous (c.hom.continuous_app σ)
  let q := TopPB.snd p (c.hom.app σ)
  have hq := hp.pull sq
  have := hq.t2Space_ET
  obtain ⟨A,u,hu,e,he⟩ := (model_base d ((hj.top σ).compose hq)).realize
  have := hu.finite
  have := hu.etale
  have : IsSeparated A.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : Smooth A.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  obtain ⟨v,hv,ev⟩ := hj.full σ u (q ∘ e) (hq.continuous.comp e.continuous) (congrFun he)
  have sq' : TopPB e (v.app σ) q id :=
    .of_isHomeomorph hq.continuous e.isHomeomorph (Homeomorph.refl _).isHomeomorph
      (congrFun ev.symm)
  exact ⟨A,v,.of_comp (hv.symm ▸ hu) hj,_,sq'.paste_horiz sq⟩

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
