import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.Manifold.RadialOrientation
import OAI.Geometry.Skein.FramedFamily.OrientedIsomorphisms

/-!
Compactly supported classes of the oriented plane transform under coordinate exchange and open
embeddings.
-/

/-! A positive embedding of the plane acts by identity in compact-support cohomology. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open scoped _root_.Manifold ContDiff unitInterval

variable {n : ℕ}

private lemma supportedOver_interval
    {H : ℝ × ℂ → ℂ}
    (h : ∀ z, z.1 ∈ I → _root_.Filter.map (Skein.FramedFamily.over H) (𝓝 z) =
        𝓝 (Skein.FramedFamily.over H z))
    (hi : ∀ (t : I), Injective (fun w => H (t.val, w))) :
    IsOpenEmbedding (fun z : I × ℂ => (z.1, H (z.1.val, z.2))) := by
  let j : I × ℂ → ℝ × ℂ := Prod.map Subtype.val id
  have ej : IsEmbedding j := IsEmbedding.subtypeVal.prodMap .id
  have ra : (Skein.FramedFamily.over H) ⁻¹' range j = range j := by
    have e : range j = Prod.fst ⁻¹' (I : Set ℝ) := by
      ext ⟨t, z⟩
      constructor
      · rintro ⟨⟨u, v⟩, q⟩
        have : u.val = t := congrArg Prod.fst q
        subst t
        exact u.property
      · exact fun ht => ⟨(⟨t, ht⟩, z), rfl⟩
    rw [e]
    rfl
  let g (z : I × ℂ) := (z.1, H (z.1.val, z.2))
  have sq : j ∘ g = Skein.FramedFamily.over H ∘ j := rfl
  have k (z) : map g (𝓝 z) = 𝓝 (g z) := by
    apply map_injective ej.injective
    rw [map_map, sq, ← map_map, ej.isInducing.nhds_eq_comap z, map_comap]
    conv_rhs => rw [ej.isInducing.nhds_eq_comap, map_comap]
    conv_lhs => rw [← ra, map_inf_principal_preimage, h (j z) z.1.property]
    rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr (fun z => (k z).le))
    ?_ (isOpenMap_iff_nhds_le.mpr fun z => (k z).ge)
  rintro ⟨t, w⟩ ⟨s, v⟩ e
  have : t = s := congrArg Prod.fst e
  subst s
  exact Prod.ext rfl (hi t (congrArg Prod.snd e))

private lemma push_snd_mono
    {p : ℝ → ℝ} (ep : IsOpenEmbedding p) (mp : StrictMono p)
    (z : Hc (ℝ × ℝ) n) :
    push (IsOpenEmbedding.id.prodMap ep) n z = z := by
  let e := Homeomorph.prodComm ℝ ℝ
  apply (homeomorphEquiv e n).injective
  rw [tr_eq_push, ← push_comp,
      push_comp_eq e.isOpenEmbedding (ep.prodMap .id) rfl,
      mono_push_prod ep mp]
  rfl

private lemma compress {U : Set ℂ} (hU : U ∈ 𝓝 0) (n : ℕ) :
    ∃ (c : ℂ → ℂ) (ec : IsOpenEmbedding c),
      (∀ z, c z ∈ U) ∧ (∀ x, push ec n x = x) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hv : e.symm ⁻¹' U ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    e.symm.continuous.tendsto _ hU
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp hv
  let p (t : ℝ) := ε * (bandHomeomorph t).val
  have mp : StrictMono p :=
    fun _ _ h => mul_lt_mul_of_pos_left (bandOrderIso.strictMono h) he
  have ep := monoR_open (continuous_const.mul
    (continuous_subtype_val.comp bandHomeomorph.continuous)) mp
  change IsOpenEmbedding p at ep
  have tiny (t : ℝ) : dist (p t) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by simpa [p] using mul_lt_mul_of_pos_left (bandHomeomorph t).property.1 he,
      by simpa [p] using mul_lt_mul_of_pos_left (bandHomeomorph t).property.2 he⟩
  refine ⟨_, e.symm.isOpenEmbedding.comp ((ep.prodMap ep).comp e.isOpenEmbedding),
    fun z => sub (show Prod.map p p (e z) ∈ _ from max_lt (tiny _) (tiny _)), ?_⟩
  intro x
  rw [push_comp ((ep.prodMap ep).comp e.isOpenEmbedding) e.symm.isOpenEmbedding,
      push_comp e.isOpenEmbedding (ep.prodMap ep),
      push_comp_eq (ep.prodMap .id) (IsOpenEmbedding.id.prodMap ep) rfl,
      push_snd_mono ep mp, mono_push_prod ep mp, ← push_comp]
  exact compress.push_comp_id e x
where
  push_comp_id (e : ℂ ≃ₜ ℝ × ℝ) (x) :
      push (e.symm.isOpenEmbedding.comp e.isOpenEmbedding) n x = x := by
    rw [push_congr (hf' := .id) (funext fun _ => e.symm_apply_apply _), push_id]

private abbrev HReg (H : ℝ × ℂ → ℂ) (p : ℝ × ℂ) :=
  Skein.FramedFamily.LocalDiffeoAt (Manifold.Orientation.realLine.prod smoothPlane)
    (Manifold.Orientation.realLine.prod smoothPlane) (Skein.FramedFamily.over H) p

private lemma push_through_germs {f g : ℂ → ℂ}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    {H : ℝ × ℂ → ℂ}
    (reg : ∀ t ∈ (I : Set ℝ), HReg H (t, 0))
    (h0 : ∀ w, H (0, w) = f w) (h1 : ∀ w, H (1, w) = g w)
    (z : Hc ℂ n) :
    push hf n z = push hg n z := by
  let good : Set (ℝ × ℂ × ℂ) :=
    {p | HReg H (p.1,p.2.1) ∧ (H (p.1,p.2.1) = H (p.1,p.2.2) → p.2.1 = p.2.2)}
  have hs : I ×ˢ ({(0, 0)} : Set (ℂ × ℂ)) ⊆ interior good := by
    rintro ⟨t, v⟩ ⟨ht, rfl⟩
    obtain ⟨U, hU, iu⟩ := Skein.FramedFamily.LocalDiffeoAt.inj (reg t ht)
    apply mem_interior_iff_mem_nhds.mpr
    have k1 : Tendsto (fun p : ℝ × ℂ × ℂ => (p.1, p.2.1))
        (𝓝 (t, 0, 0)) (𝓝 (t, 0)) :=
      (continuous_fst.prodMk continuous_snd.fst).tendsto _
    have k2 : Tendsto (fun p : ℝ × ℂ × ℂ => (p.1, p.2.2))
        (𝓝 (t, 0, 0)) (𝓝 (t, 0)) :=
      (continuous_fst.prodMk continuous_snd.snd).tendsto _
    filter_upwards [k1.eventually (Skein.FramedFamily.LocalDiffeoAt.near (reg t ht)), k1 hU, k2 hU]
      with p hp hp1 hp2
    exact ⟨hp, fun eq => congrArg Prod.snd (iu hp1 hp2 (Prod.ext rfl eq))⟩
  obtain ⟨_, v, _, ov, inc, inc', all⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.mp
    (show v ∈ 𝓝 0 ×ˢ 𝓝 0 from by rw [← nhds_prod_eq]; exact ov.mem_nhds (inc' rfl))
  obtain ⟨c, ec, rc, pc⟩ := compress (inter_mem hA hB) n
  have nice {t : ℝ} (ht : t ∈ (I : Set ℝ)) (x y : ℂ) : (t, c x, c y) ∈ good :=
    interior_subset (all ⟨inc ht, h ⟨(rc x).1, (rc y).2⟩⟩)
  let K := H ∘ Prod.map id c
  have hK : IsOpenEmbedding (fun p : I × ℂ => (p.1, K (p.1.val, p.2))) := by
    apply supportedOver_interval
    · intro p hp
      rw [show Skein.FramedFamily.over K = Skein.FramedFamily.over H ∘ Prod.map id c from rfl,
          ← map_map, (IsOpenEmbedding.id.prodMap ec).map_nhds_eq]
      exact Skein.FramedFamily.LocalDiffeoAt.map (nice hp p.2 p.2).1
    · intro t x y eq
      exact ec.injective ((nice t.property x y).2 eq)
  rw [← pc z, ← push_comp, ← push_comp, push_homotopy (hq := hg.comp ec) hK]
  · exact funext fun _ => h0 _
  · exact funext fun _ => h1 _

private lemma mul_open {a : ℂ} (ha : a ≠ 0) : IsOpenEmbedding (a * ·) :=
  (Homeomorph.mulLeft₀ a ha).isOpenEmbedding

private lemma mul_push {a : ℂ} (ha : a ≠ 0) (x : Hc ℂ n) :
    push (mul_open ha) n x = x := by
  have pc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp) _
  obtain ⟨p, hp⟩ := pc.joinedIn a ha 1 (by simp)
  have nz (t) : p t ≠ 0 := hp _
  let e : I × ℂ ≃ₜ I × ℂ := {
    toFun z := (z.1, p z.1 * z.2)
    invFun z := (z.1, (p z.1)⁻¹ * z.2)
    left_inv z := Prod.ext rfl (inv_mul_cancel_left₀ (nz _) _)
    right_inv z := Prod.ext rfl (mul_inv_cancel_left₀ (nz _) _)
    continuous_toFun := by fun_prop
    continuous_invFun := continuous_fst.prodMk
      (((p.continuous.comp continuous_fst).inv₀ (fun z => nz z.1)).mul continuous_snd)
  }
  rw [push_homotopy (hq := .id) (H := fun z => p z.1 * z.2)
        e.isOpenEmbedding, push_id]
  · funext z; simp
  · funext z; simp

private abbrev cc := Complex.basisOneI.orientation

private lemma warm {f : ℂ → ℂ} (hf : Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f) :
    Skein.FramedFamily.OrientedIso cc cc (fderiv ℝ f 0) := by
  rw [← mfderiv_eq_fderiv]
  exact ⟨AtlasOrientation.derivativeEquiv (hf.pointwise 0).regular, rfl, (hf.pointwise 0).preserves⟩

private lemma warm_blend {L M : ℂ →L[ℝ] ℂ}
    (h : Skein.FramedFamily.OrientedIso cc cc L) (k : Skein.FramedFamily.OrientedIso cc cc M)
    (e : M 1 = L 1) (t : ℝ) (ht : t ∈ (I : Set ℝ)) :
    Bijective ((1-t) • L + t • M) := by
  apply Skein.FramedFamily.OrientedIso.bij
  refine Skein.FramedFamily.OrientedIso.blend Complex.finrank_real_complex h k Complex.imCLM
    (M Complex.I - L Complex.I) ?_ _ _ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  intro y
  have d : y.re • (1 : ℂ) + y.im • Complex.I = y := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  change M y = L y + y.im • _
  conv_lhs => rw [← d]
  nth_rw 3 [← d]
  simp only [map_add, map_smul, e, smul_sub]
  abel

lemma push_complex {f : ℂ → ℂ} (hf : Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f)
    {ef : IsOpenEmbedding f} (x : Hc ℂ n) : push ef n x = x := by
  let L := fderiv ℝ f 0
  let a := L 1
  have hL := warm hf
  have ha : a ≠ 0 := fun e =>
    one_ne_zero (hL.bij.1 (e.trans (map_zero L).symm))
  let M : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ _
  have hM : Skein.FramedFamily.OrientedIso cc cc M := by
    have p :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
          Manifold.Orientation.complexOrientation M :=
      Manifold.Orientation.positive_complex_mul ha
    have k := warm p
    rwa [M.fderiv] at k
  let H : ℝ × ℂ → ℂ := fun z => (1-z.1) • f z.2 + z.1 • M z.2
  refine (push_through_germs ef (mul_open ha) (H := H) ?_ ?_ ?_ x).trans (mul_push ha x)
  · have sm : ContDiff ℝ ∞ f :=
      contMDiff_iff_contDiff.mp fun y => (hf.pointwise y).regular.contMDiffAt
    have hsm : ContDiff ℝ ∞ H := by unfold H; fun_prop
    have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ H :=
      hsm.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
    intro t ht
    apply (Skein.FramedFamily.smoothAt_of_global h (A := Manifold.Orientation.realLine.prod
          smoothPlane) (B := smoothPlane) (t, 0)).localDiffeoAt_over
    have gg : smoothPlane.atlas.SmoothMap smoothPlane.atlas (fun y => H (t, y)) :=
      ContMDiff.comp h (contMDiff_const.prodMk contMDiff_id)
    apply (Skein.FramedFamily.smoothAt_of_global gg (A := smoothPlane)
        (B := smoothPlane) 0).localDiffeoAt
    have d :
        Skein.FramedFamily.derivAt smoothPlane smoothPlane (fun y => H (t, y)) 0 = (1-t) • L +
          t • M :=
      mfderiv_eq_fderiv.trans
        (((sm.differentiable (by simp) 0).hasFDerivAt.const_smul (1-t)).add
          (M.hasFDerivAt.const_smul t)).fderiv
    rw [d]
    exact warm_blend hL hM (mul_one a) t ht
  · intro y; simp [H]
  · intro y
    change H _ = M y
    simp [H]

abbrev xy :=
  Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation

def planeDegree : Hc ℂ 2 ≃+ ℤ :=
  (homeomorphEquiv Complex.equivRealProdCLM.toHomeomorph 2).trans index

lemma planeDegree_xy {f : ℝ × ℝ → ℂ} (hf : Manifold.Orientation.PreservesOrientation xy
      Manifold.Orientation.complexOrientation f)
    {ef : IsOpenEmbedding f} (x : Hc (ℝ × ℝ) 2) :
    planeDegree (push ef 2 x) = index x := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have pos :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation xy e :=
    Manifold.Orientation.positive_complex.inverse e.apply_symm_apply e.symm.surjective
  obtain ⟨z, rfl⟩ := (homeomorphEquiv e 2).surjective x
  rw [tr_eq_push, ← push_comp, push_complex (pos.comp hf)]
  rfl

lemma index_push {f : ℝ × ℝ → ℝ × ℝ} (hf : Manifold.Orientation.PreservesOrientation xy xy f)
    {ef : IsOpenEmbedding f} (x : Hc (ℝ × ℝ) 2) :
    push ef 2 x = x := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  apply index.injective
  rw [← planeDegree_xy Manifold.Orientation.positive_complex (ef := e.isOpenEmbedding)
      (push ef 2 x),
      ← push_comp]
  exact planeDegree_xy (hf.comp Manifold.Orientation.positive_complex) x

/-- Swapping coordinates acts by −1. -/
lemma plane_swap (x : Hc (ℝ × ℝ) 2) :
    push (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding 2 x = -x := by
  have h : Manifold.Orientation.PreservesOrientation xy xy (mirror ℝ ∘ Prod.swap) := by
    have hm :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
            Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation) xy
          (mirror ℝ) := by
      have e :
          xy = Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation.neg
            Manifold.Orientation.realOrientation :=
        (Manifold.Orientation.rightFirst_neg_left ..).symm
      rw [e]
      exact (Manifold.Orientation.negative_real contDiff_id.neg (by intro; simp)).prod (Manifold.Orientation.PreservesOrientation.identity _)
    exact (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation).comp hm
  have e := index_push h (ef := (mirror ℝ).isOpenEmbedding.comp
    (Homeomorph.prodComm _ _).isOpenEmbedding) x
  rw [push_comp (Homeomorph.prodComm _ _).isOpenEmbedding (mirror ℝ).isOpenEmbedding,
      mirror_push] at e
  exact neg_eq_iff_eq_neg.mp e

end VertexCharge

end

end OAI.Geometry.ExoticSphere
