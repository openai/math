module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.ConnectedComponents.Core
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.RatComp
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Lang
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.FieldTheory.Finite.Basic

/-!
# Component counts

Use Lang to count rational components.
-/

noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Components

variable {B : Scheme.{0}} {k : Type} [Field k] {v : Sp k ⟶ B} {N : AGp B} {G : AGp (Sp k)}

local notation "Ω" => AlgebraicClosure k
local notation "ι" => algebraMap k Ω
local notation "s" => Sp.pt ι
local notation "r" => Sp.pt (RingHom.id _)

variable {H : AGp (Sp (AlgebraicClosure k))} (c : AGp.Cart v G N) (a : AGp.Cart (Sp.map (algebraMap k (AlgebraicClosure k))) H G)

private lemma bs : (Sp.map ι).pt r = s := by simp [Sp.map_pt]

private abbrev y (x : G.pt s) : H.ratPt := (a.pt bs).symm x

private def cl (x : G.pt s) := AGp.ratComp (y a x)

private lemma cl_surj : Function.Surjective (cl a) :=
  H.surj_ratComp.comp (a.pt bs).symm.surjective

variable (D : G.Core)

private lemma cl_zero (x : G.pt s) :
    cl a x = cl a 0 ↔ x ∈ (D.i.pt s).range := by
  constructor
  · intro h
    have hh := congrArg a.alg.hom.continuous.connectedComponentsMap h
    change ConnectedComponents.mk (a.alg.hom (y a x).val.support) =
      ConnectedComponents.mk (a.alg.hom (y a 0).val.support) at hh
    simp only [← Scheme.pt.support_pt, ← a.pt_val bs, y, AddEquiv.apply_symm_apply] at hh
    suffices hx : ∀ z : G.pt s, z ∈ (D.i.pt s).range ↔
        ConnectedComponents.mk z.val.support =
        ConnectedComponents.mk (G.zeroHom.hom (Classical.choice inferInstance)) by
      rw [hx,hh, ← hx]
      exact AddSubgroup.zero_mem _
    intro z
    rw [D.i.ac_mem_range,D.range,ConnectedComponents.coe_eq_coe']
    unfold SFT.neutral
    simp only [Set.mem_ofPred_eq]
    rw [show _ ⁻¹' {_} = Set.univ from Set.eq_univ_of_forall (fun _ => Subsingleton.elim ..),
      connectedComponentIn_univ, Subsingleton.elim (G.alg.π _) _]
  · have := D.good.geo
    let b := D.C.cart (Sp.map ι)
    have : ConnectedSpace (D.C.baseChange (Sp.map ι)).alg.X :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ b.alg.pb
    let f := b.liftMap a D.i
    rintro ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := (b.pt bs).surjective z
    unfold cl y
    rw [← b.pt_liftMap a, AddEquiv.symm_apply_apply, map_zero, ← map_zero (f.pt r)]
    unfold AGp.ratComp
    rw [← AGp.alg_val, ← AGp.alg_val, Scheme.pt.support_pt, Scheme.pt.support_pt]
    exact congrArg f.alg.hom.continuous.connectedComponentsMap
      (show AGp.ratComp p = AGp.ratComp 0 from Subsingleton.elim ..)

private lemma cl_eq (x z : G.pt s) :
    cl a x = cl a z ↔ x - z ∈ (D.i.pt s).range := by
  rw [← cl_zero a D]
  unfold cl y
  rw [← AGp.sub_connSub_iff, map_sub, map_zero]
  rfl

public lemma geom_bounded :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : G.pt s, n • x ∈ (D.i.pt s).range := by
  let J := G.baseChange (Sp.map ι)
  have := J.finite_connQuot
  refine ⟨J.connSub.index, Nat.card_pos.ne', fun x => ?_⟩
  rw [← cl_zero (G.cart (Sp.map ι))]
  unfold cl y
  rw [map_nsmul,map_zero]
  exact J.connSub.nsmul_index_mem _

local notation "X" => geom N.alg.π v
private abbrev iso : H.alg.X ≅ X := (a.comp c).alg.pb.isoPullback
private abbrev px (x : G.pt s) : (X).pt Ω := (iso c a).hom.pt (y a x).val
private def comp (x : G.pt s) := ConnectedComponents.mk (px c a x).support

private lemma px_fst (x : G.pt s) :
    (pullback.fst N.alg.π (geomPt v)).pt (px c a x) = (c.pt rfl x).val := by
  rw [px, iso, ← Scheme.pt.pt_comp, IsPullback.isoPullback_hom_fst,
    AGp.Cart.comp_alg]
  change (_ ≫ c.alg.hom).pt _ = _
  rw [Scheme.pt.pt_comp, ← a.pt_val bs, y, AddEquiv.apply_symm_apply, c.pt_val]

private lemma px_snd (x : G.pt s) :
    (pullback.snd N.alg.π (geomPt v)).pt (px c a x) = r := by
  rw [px, iso, ← Scheme.pt.pt_comp, IsPullback.isoPullback_hom_snd]
  exact (y a x).property

private lemma cc_bij : Function.Bijective
    (iso c a).hom.continuous.connectedComponentsMap := by
  let e := (iso c a).hom.homeomorph
  refine e.isQuotientMap.isCoinducing.connectedComponentsMap_bijective (fun y => ?_)
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [show ⇑e ⁻¹' {e x} = {x} by ext; simp]
  exact isConnected_singleton

private lemma comp_surj : Function.Surjective (comp c a) :=
  (cc_bij c a).surjective.comp (cl_surj a)

private lemma comp_eq (x z : G.pt s) :
    comp c a x = comp c a z ↔ x - z ∈ (D.i.pt s).range := by
  rw [← cl_eq a D, ← (cc_bij c a).injective.eq_iff]
  rfl

private abbrev ring (σ : Gal(Ω/k)) := σ.toRingEquiv.toRingHom

private lemma fix (σ : Gal(Ω/k)) : (s).map (ring σ) = s := by
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext σ.commutes)

private lemma motion (x : G.pt s) (σ : Gal(Ω/k)) :
    (aut _ _ σ.symm).continuous.connectedComponentsMap (comp c a x) =
      comp c a (G.map _ (fix σ) x) := by
  suffices e : px c a (G.map _ (fix σ) x) =
      (aut _ _ σ.symm).pt ((px c a x).map (ring σ)) by
    rw [comp,comp,e,Scheme.pt.support_pt (aut ..),Scheme.pt.support_map]; rfl
  apply (IsPullback.of_hasPullback ..).pt_ext
  · have h : (v.pt s).map (ring σ) = v.pt s := by rw [← Scheme.pt.pt_map,fix]
    rw [px_fst, c.pt_map rfl rfl _ _ h, ← Scheme.pt.pt_comp, aut,
      pullback.map, pullback.lift_fst, Category.comp_id, Scheme.pt.pt_map, px_fst]
    rfl
  · rw [px_snd, ← Scheme.pt.pt_comp, aut, pullback.map, pullback.lift_snd,
      Scheme.pt.pt_comp,Scheme.pt.pt_map,px_snd]
    simp [Sp.map_pt]
    exact congrArg _ (RingHom.ext (fun z => (σ.apply_symm_apply z).symm))

private lemma br : (Sp.pt (RingHom.id k)).map ι = s := by simp

private lemma fix_rat (σ : Gal(Ω/k)) (x : G.ratPt) :
    G.map _ (fix σ) (G.map _ br x) = G.map _ br x := by
  rw [AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (RingHom.ext σ.commutes)) _

private def compRat (x : G.ratPt) : Rat N.alg.π v :=
  ⟨comp c a (G.map _ br x), fun σ y h => by
    rw [show σ = σ.symm.symm from rfl, ← Continuous.connectedComponentsMap_mk
      (aut ..).continuous, h, motion, fix_rat]⟩

variable [Finite k]

private lemma desc (F : Gal(Ω/k)) (hf : ∀ z, ring F z = z ^ Nat.card k)
    (x : G.pt s) (h : G.map _ (fix F) x = x) :
    ∃ y, G.map _ br y = x := by
  have sub : Set.range x.val.eval ⊆ Set.range ι := by
    rintro _ ⟨z,rfl⟩
    apply (Arith.Local.pow_card_eq_iff ..).mp
    rw [← hf, ← Scheme.pt.eval_map, ← G.val_map _ (fix F), h]
  obtain ⟨y,hy⟩ := (Scheme.pt.exists_map_field_iff ..).mpr sub
  have base : G.alg.π.pt y = r := Scheme.pt.map_field_injective ι (by
    beta_reduce; rw [← Scheme.pt.pt_map,hy,x.property,br])
  exact ⟨G.mkPt y base, AGp.pt.ext hy⟩

private lemma exists_fr : ∃ F : Gal(Ω/k), ∀ z, ring F z = z ^ Nat.card k := by
  let := Fintype.ofFinite k
  exact ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k Ω, by
    intro z; rw [Nat.card_eq_fintype_card]; rfl⟩

include D in
private lemma rat_surj : Function.Surjective (compRat c a) := by
  rintro ⟨cc,hcc⟩
  obtain ⟨x,rfl⟩ := comp_surj c a cc
  obtain ⟨F,hf⟩ := exists_fr (k := k)
  have e : comp c a (G.map _ (fix F) x) = comp c a x := by
    rw [← motion]
    exact hcc F.symm _ rfl
  obtain ⟨y,hy⟩ := (comp_eq c a D ..).mp e
  obtain ⟨z,rfl⟩ := D.good.lang_surjective _ _ hf (fix F) y
  rw [map_sub,D.i.naturality] at hy
  obtain ⟨w,hw⟩ := desc F hf (D.i.pt s z + x) (by
    rw [map_add]
    exact (sub_eq_sub_iff_add_eq_add.mp hy).trans (add_comm ..) |>.symm)
  refine ⟨w,Subtype.ext ((comp_eq c a D ..).mpr ?_)⟩
  rw [hw,add_sub_cancel_right]
  exact ⟨_,rfl⟩

private lemma rat_eq (x z : G.ratPt) :
    compRat c a x = compRat c a z ↔ x - z ∈ (D.i.pt r).range := by
  unfold compRat Rat
  rw [Subtype.mk.injEq,comp_eq c a D, ← map_sub]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨F,hf⟩ := exists_fr (k := k)
    obtain ⟨w,rfl⟩ := desc F hf y (AGp.pt_injective D.i s (by rw [D.i.naturality,hy,fix_rat]))
    rw [D.i.naturality] at hy
    exact ⟨w, AGp.pt.ext (Scheme.pt.map_field_injective ι (congrArg AGp.pt.val hy))⟩
  · rintro ⟨w,hw⟩
    exact ⟨D.C.map _ br w, by rw [D.i.naturality,hw]⟩

include c in
public theorem card :
    Nat.card G.ratPt = Nat.card (Rat N.alg.π v) * Nat.card D.C.ratPt := by
  let a := G.cart (Sp.map ι)
  let P := (D.i.pt r).range
  rw [P.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (AddMonoidHom.ofInjective (AGp.pt_injective D.i r)).toEquiv]
  suffices Nat.card (G.ratPt ⧸ P) = Nat.card (Rat N.alg.π v) by rw [this]
  obtain ⟨f,hf⟩ := (QuotientAddGroup.mk'_surjective P).hasRightInverse
  refine Nat.card_eq_of_bijective (compRat c a ∘ f) ⟨?_,?_⟩
  · intro x z h
    rw [← hf x, ← hf z]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ((rat_eq c a D ..).mp h)
  · intro z
    obtain ⟨x,rfl⟩ := rat_surj c a D z
    exact ⟨↑x,(rat_eq c a D ..).mpr (QuotientAddGroup.eq_iff_sub_mem.mp (hf ↑x))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Components

namespace OAI.NumberTheory.Transcendence.AGp
variable {k : Type} [Field k] {G : AGp (Sp k)}

public lemma core_nonempty [Smooth G.alg.π] : Nonempty G.Core :=
  exists_core ⟨Set.univ, Set.finite_univ, fun _ _ => isClosed_discrete _, by simp⟩

public lemma core_id (h : G.Good) : ∃ D : G.Core, D.C = G := by
  have := h.geo
  refine ⟨⟨G,𝟙 G,by rw [id_alg,SFT.id_hom]; infer_instance, ?_,h⟩,rfl⟩
  refine Set.Subset.antisymm (SFT.range_neutral _ _ _ (comm_alg_zeroHom (𝟙 G))) ?_
  rw [id_alg,SFT.id_hom]
  exact fun x _ => ⟨x,rfl⟩

end OAI.NumberTheory.Transcendence.AGp
