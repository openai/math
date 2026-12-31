module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Invariance of emitter conditions

Jacobi fields are tested via geodesic variations on open neighborhoods
(their width can shrink at the emitter end). These simply transport under
the isometry after restricting to a narrower neighborhood. All required
regularity follows directly by testing in charts pulled through the isometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
section
open SmoothBranching
open Set Filter SmoothBranching.Lor
open scoped Topology Matrix

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {W : Set N}

private lemma jacobi [GeoCore] {f : OpenPartialHomeomorph M N}
    (hg : g.Regular 2 f.source) (hh : h.Regular 2 W)
    (hf : g.LocalIso h 1 f.source W f)
    {γ β J I} (hJ : g.IsJacobiOn γ J I)
    (mem : ∀ t ∈ I, (γ t).base ∈ f.source)
    (eqn : ∀ t ∈ I, β t = tangentMap M N f (γ t)) :
    h.IsJacobiOn β (fun t => jac M N f (γ t).base *ᵥ J t) I := by
  obtain ⟨D, F, ho, h0, hc, geo, charts⟩ := hJ
  let D' := D ∩ (fun p => (F p).base) ⁻¹' f.source
  refine ⟨D', tangentMap M N f ∘ F, hc.isOpen_inter_preimage ho f.open_source, ?_,
    f.continuousOn.comp (hc.mono inter_subset_left) inter_subset_right, ?_, ?_⟩
  · intro t ht
    obtain ⟨hd, he⟩ := h0 t ht
    rw [eqn _ ht, ← he]
    exact ⟨⟨hd, show (F _).base ∈ _ from he.symm ▸ mem t ht⟩, rfl⟩
  · intro u
    exact hf.geoOn hg hh ((geo u).mono (fun _ hp => hp.1)) (fun _ hp => hp.2)
  · intro e he
    have hc' : IsChart M 2 (f.trans e) := by
      constructor
      · exact fun x hx => ((he.cdAt hx.2).comp x (hf.cdAt hx.1)).cdWithinAt
      · exact fun y hy =>
          ((hf.symm.cdAt hy.2).comp y (he.symm_cdAt hy.1)).cdWithinAt
    have vec {x} (hx : x ∈ (f.trans e).source) (v) :
        jac N (flat 4) e (f x) *ᵥ jac M N f x *ᵥ v =
        jac M (flat 4) (f.trans e) x *ᵥ v := by
      rw [Matrix.mulVec_mulVec,
        ← jac_comp (f := f) x ((he.of_le (by decide)).cdAt hx.2) (hf.cdAt_one hx.1)]
      rfl
    obtain ⟨cd, deriv⟩ := charts _ hc'
    constructor
    · intro p hp he
      have hm : (F p).base ∈ (f.trans e).source := ⟨hp.2, he⟩
      apply (cd p hp.1 hm).congr_of_eventuallyEq
      filter_upwards [(hc.continuousAt (ho.mem_nhds hp.1))
        ((f.trans e).open_source.mem_nhds hm)] with q hq
      exact Prod.ext rfl (vec hq _)
    · intro t ht he
      rw [eqn t ht] at he ⊢
      have hm : (γ t).base ∈ (f.trans e).source := ⟨mem _ ht, he⟩
      exact vec hm (J t) ▸ deriv t ht hm

private lemma collapse [GeoCore] {f : OpenPartialHomeomorph M N}
    (hg : g.Regular 2 f.source) (hh : h.Regular 2 W)
    (hf : g.LocalIso h 1 f.source W f)
    {mass a γ} (hc : g.JacobiCollapse mass a γ)
    (mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ f.source) :
    h.JacobiCollapse mass a (tangentMap M N f ∘ γ) := by
  have hi := hf.symm.toLocalIso
  have sub : f.target ⊆ W := by
    intro x hx
    exact f.right_inv hx ▸ hf.mapsTo (f.symm.map_source hx)
  intro b hab hb k hk J hJ horth
  have tm (t) (ht : t ∈ Ioo b 0) := mem t (Ioo_subset_Ioo_left hab ht)
  have invJac {x} (hx : x ∈ f.source) :
      jac N M f.symm (f x) * jac M N f x = 1 :=
    jac_left_inv (hf.cdAt_one hx) (hi.cdAt_one (f.map_source hx))
      ((f.open_source.eventually_mem hx).mono (fun _ => f.left_inv))
  let K := fun i t => jac N M f.symm (f (γ t).base) *ᵥ J i t
  have back (i t) (ht : t ∈ Ioo b 0) :
      jac M N f (γ t).base *ᵥ K i t = J i t := by
    rw [show K i t = jac N M f.symm _ *ᵥ J i t from rfl,
      Matrix.mulVec_mulVec, mul_eq_one_comm.mp (invJac (tm t ht)), Matrix.one_mulVec]
  have hK (i) : g.IsJacobiOn γ (K i) (Ioo b 0) := by
    apply jacobi (hh.mono f.open_target sub) hg hi (hJ i)
      (fun t ht => f.map_source (tm t ht))
    intro t ht
    change γ t = ⟨f.symm (f (γ t).base), jac N M f.symm (f (γ t).base) *ᵥ jac M N f _ *ᵥ (γ t).vec⟩
    rw [Matrix.mulVec_mulVec, invJac (tm t ht), Matrix.one_mulVec, f.left_inv (tm t ht)]
  refine (hc b hab hb k hk K hK ?orth).congr' ?gram
  case orth =>
    intro i t ht
    rw [← hf.bil (tm t ht), ← hf.bil (tm t ht), back i t ht]
    exact horth i t ht
  case gram =>
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [Matrix.of_apply, Matrix.of_apply, ← hf.bil (tm t ht), back i t ht, back j t ht]
    rfl

public theorem emissionAPI [GeoCore] [KAPI] : EmissionAPI where
  map {M N g h U W a γ f} em hg hh hf := by
    have k (d) : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        h.kretsch ((tangentMap M N f ∘ γ d) t).base = g.kretsch (γ d t).base :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT (em.emits d).neg)).mono fun _ ht =>
        hf.kretsch_iso hh ((em.emits d).mem _ ht)
    constructor
    · intro d
      have he := em.emits d
      have hi := hf.toLocalIso.of_le (show 1 ≤ _ by decide)
      let : Nonempty M := ⟨(γ d 0).base⟩
      exact {
        neg := he.neg
        geo := hi.geoOn hg hh he.geo (fun _ => he.mem _)
        mem t ht := hf.mapsTo (he.mem t ht)
        causal t ht := (hf.causal_iff (he.mem t ht)).mpr (he.causal t ht)
        ne t ht := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hf.det _ (he.mem t ht)))
          (he.ne t ht)
        norm t ht := (hf.bil (he.mem t ht) _ _).trans (he.norm t ht)
        jacobi := collapse (f := hf.toOpenPartialHomeomorph) hg hh hi he.jacobi he.mem
        k_fast B := ((he.k_fast B).and_eventually (k d)).mono (fun _ hz =>
          lt_of_lt_of_eq hz.1 (congrArg (fun x => _ * |x|) hz.2.symm))
        winds := by simp
      }
    · exact fun d B => ((em.high d B).and_eventually (k d)).mono
        (fun _ hz => lt_of_lt_of_eq hz.1 hz.2.symm)
    · exact fun d B => ((em.low d B).and_eventually (k d)).mono
        (fun _ hz => lt_of_eq_of_lt hz.2 hz.1)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.emissionAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
