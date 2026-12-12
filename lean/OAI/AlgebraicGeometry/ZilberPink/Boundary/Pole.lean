module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Puncture
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic

/-!
# Pole order for homogeneous functions

A regular scaling map on a variety lets us bound growth of any continuous
homogeneous function, under two hypotheses:

* cocompactness up to scaling
* enough positive-weight continuous homogeneous functions

md end. No need action identities on the scaling map.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

open _root_.AlgebraicGeometry Topology

open CategoryTheory in
lemma dvd_pow_basicOpen {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (s t : Γ(X, ⊤)) (h : X.basicOpen s ≤ X.basicOpen t) :
    ∃ n : ℕ, t ∣ s ^ n := by
  have := isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ s
  apply (IsLocalization.Away.algebraMap_isUnit_iff (S := Γ(X, X.basicOpen s)) s).mp
  change IsUnit (X.presheaf.map (homOfLE h ≫ homOfLE (X.basicOpen_le t)).op t)
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact IsUnit.map (X.presheaf.map (homOfLE h).op).hom
    (X.toRingedSpace.isUnit_res_basicOpen t)

lemma dvd_pow_of_nonvanishing {X : Type} [Var X] {b s : X → ℂ}
    (hb : Morph b) (hs : Morph s) (h : ∀ x, b x ≠ 0 → s x ≠ 0) :
    ∃ (n : ℕ) (f : X → ℂ), Morph f ∧ ∀ x, b x ^ n = s x * f x := by
  have hle := (preimage_supp_subset_iff
    (constr_open ((model X).X.basicOpen hb.section).isOpen)
    (constr_open ((model X).X.basicOpen hs.section).isOpen)).mp (fun x => by
      simpa only [mem_preimage, SetLike.mem_coe, supp_mem_basicOpen, Morph.valΓ_section] using h x)
  obtain ⟨n,f,e⟩ := dvd_pow_basicOpen _ _ hle
  exact ⟨n,_,morph_valΓ f,fun x => by rw [← hb.valΓ_section, ← map_pow, e, map_mul, hs.valΓ_section]⟩

structure Coning (Z : Type) [Var Z] where
  act : Z × Puncture → Z
  morph : Morph act
  nonvanishing (z : Z) : ∃ (f : Z → ℂ) (d : ℕ), 0 < d ∧ f z ≠ 0 ∧ Continuous f ∧
    ∀ w t, f (act (w,t)) = t.val ^ d * f w
  cover : ∃ K : Set Z, IsCompact K ∧ ∀ z, ∃ w ∈ K, ∃ t, z = act (w,t)

namespace Coning

variable {Z X P : Type} [Var Z] [Var X] [Var P]
variable (C : Coning Z)

def Weighted (f : Z → ℂ) : Prop :=
  ∃ d : ℕ, ∀ w t, f (C.act (w,t)) = t.val ^ d * f w

private lemma relation {i : X → P} {j : X → Z} (hi : Imm i) (hj : Morph j) :
    ∃ V : Set (P × Z × ℂ), ZC V ∧
      (∀ x w t, j x = C.act (w,t) → (i x, w, t.val⁻¹) ∈ V) ∧
      ∀ x z s, (i x, z, s) ∈ V → s ≠ 0 := by
  let R := (fun p : X × Z × Puncture => (p.1,p.2.1,p.2.2.val⁻¹)) ''
    {p | j p.1 = C.act p.2}
  have hR : ZK R := by
    have := C.morph
    exact (zc_eq (by fun_prop) (by fun_prop)).zk.image
      (Morph.prodMk (by fun_prop) (Morph.prodMk (by fun_prop)
        (Morph.inv (by fun_prop) (fun p => p.2.2.prop))))
  refine ⟨zcl (Prod.map i id '' R), zc_zcl,
    fun x w t h => subset_zcl ⟨_,⟨(x,w,t),h,rfl⟩,rfl⟩,?_⟩
  rintro x z _ h rfl
  have hv : (x,z,(0:ℂ)) ∈ closure R := by
    rw [(hi.isEmbedding.prodMap IsEmbedding.id).isInducing.closure_eq_preimage_closure_image]
    exact (hR.image (hi.morph.prodMap Morph.id)).closure_eq.ge h
  obtain ⟨f,d,hd,hne,hf,hw⟩ := C.nonvanishing z
  have eq : closure R ⊆ {p | f p.2.1 = p.2.2 ^ d * f (j p.1)} := by
    have := hj.continuous
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro _ ⟨⟨x,w,t⟩,h,rfl⟩
    change j x = C.act (w,t) at h
    change f w = t.val⁻¹ ^ d * f (j x)
    rw [h,hw,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero d (show t.val ≠ 0 from t.prop))]
  exact hne (by simpa only [mem_ofPred,zero_pow hd.ne',zero_mul] using eq hv)
/-- Growth bound on every compactum, after multiplying by a power of a function. -/
lemma pole {i : X → P} {j : X → Z} (hi : Imm i) (hj : Morph j)
    {b : P → ℂ} (hb : Morph b) (hz : ∀ p, b p ≠ 0 → p ∈ range i)
    {f : Z → ℂ} (hf : Continuous f) (hw : C.Weighted f) :
    ∃ N : ℕ, ∀ L : Set P, IsCompact L → ∃ B, ∀ x, i x ∈ L →
      ‖b (i x) ^ N * f (j x)‖ ≤ B := by
  obtain ⟨V,hV,hrel,havoid⟩ := C.relation hi hj
  let : Fact (ZLC V) := ⟨hV.zlc⟩
  obtain ⟨n,H,hH,e⟩ := dvd_pow_of_nonvanishing
    (b := fun v : V => b v.val.1) (s := fun v : V => v.val.2.2)
    (by fun_prop) (by fun_prop) (by
      rintro ⟨⟨p,z,s⟩, hv⟩ h
      obtain ⟨x,rfl⟩ := hz p h
      exact havoid x z s hv)
  obtain ⟨K,hK,cover⟩ := C.cover
  obtain ⟨d,hd⟩ := hw
  refine ⟨n*d, fun L hL => ?_⟩
  have := hb.continuous
  have := hH.continuous
  have hT := hL.prod (hK.prod (isCompact_closedBall (0 : ℂ) 1))
  obtain ⟨A,hA⟩ := hT.exists_bound_of_continuousOn
    (f := fun p => (b p.1 ^ n * p.2.2) ^ d * f p.2.1) (by fun_prop)
  obtain ⟨B,hB⟩ := (hV.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hT
    ).exists_bound_of_continuousOn (f := fun v => H v ^ d * f v.val.2.1) (by fun_prop)
  refine ⟨max A B, fun x hx => ?_⟩
  obtain ⟨w,hw,t,r⟩ := cover (j x)
  rw [pow_mul,r,hd,← mul_assoc,← mul_pow]
  rcases le_total ‖t.val‖ 1 with ht|ht
  · exact le_max_of_le_left (hA (i x,w,t.val) ⟨hx,hw,by simpa using ht⟩)
  · let v : V := ⟨_,hrel x w t r⟩
    have h : b (i x) ^ n = t.val⁻¹ * H v := e v
    rw [h,mul_comm t.val⁻¹,mul_assoc,inv_mul_cancel₀ (show t.val ≠ 0 from t.prop),mul_one]
    exact le_max_of_le_right (hB v ⟨hx,hw,show t.val⁻¹ ∈ _ from
      Metric.mem_closedBall.mpr (by simpa using inv_le_one_of_one_le₀ ht)⟩)

end Coning

end OAI.AlgebraicGeometry.ZilberPink.AG
