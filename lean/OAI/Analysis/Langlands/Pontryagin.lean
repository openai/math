module

public import OAI.Analysis.Langlands.PontryaginAPI
import OAI.Analysis.Langlands.Pontryagin.PontryaginDensity
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Map dualities; proof of `pontryaginAPI`
-/

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

variable {H : Type*} [CommGroup H] [TopologicalSpace H]

local notation "D" => PontryaginDual.map

section

variable [LocallyCompactSpace G] [IsTopologicalGroup H]

lemma proper_open {f : G →ₜ* H} (hf : IsOpenMap f) : IsProperMap (D f) := by
  let S := {p : PontryaginDual G × (H → Circle) |
    (∀ x y, p.2 (x * y) = p.2 x * p.2 y) ∧ ∀ x, p.2 (f x) = p.1 x}
  have hs : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (by fun_prop) (by fun_prop)
    refine isClosed_iInter fun x => ?_
    exact isClosed_eq (by fun_prop)
      (continuous_eval_pd.comp (continuous_fst.prodMk continuous_const))
  have hc : Continuous (fun z : S × H => z.1.val.2 z.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p, x⟩
    let F : S × G → S × H := Prod.map id ((x * ·) ∘ f)
    have ho : IsOpenMap F := IsOpenMap.id.prodMap ((isOpenMap_mul_left x).comp hf)
    have hF : Continuous F :=
      continuous_fst.prodMk (continuous_const.mul (f.continuous.comp continuous_snd))
    rw [show (p, x) = F (p, 1) by simp [F], ContinuousAt,
      ← ho.map_nhds_eq hF.continuousAt, tendsto_map'_iff]
    apply Continuous.tendsto
    have heq : (fun z : S × H => z.1.val.2 z.2) ∘ F =
        fun z => z.1.val.2 x * z.1.val.1 z.2 := by
      funext z
      change z.1.val.2 (x * f z.2) = _
      rw [z.1.2.1, z.1.2.2]
    rw [heq]
    exact Continuous.mul (by fun_prop)
      (continuous_eval_pd.comp (((continuous_fst.comp continuous_subtype_val).comp
        continuous_fst).prodMk continuous_snd))
  let g : S → PontryaginDual H := fun p =>
    { toFun := p.val.2
      map_mul' := p.2.1
      map_one' := by simpa using p.2.2 1
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id) }
  have hg : Continuous g := ContinuousMonoidHom.continuous_of_continuous_uncurry _ hc
  have hsur : Surjective g := fun c =>
    ⟨⟨(D f c, c), fun x y => map_mul c x y, fun _ => rfl⟩,
      PontryaginDual.ext (fun _ => rfl)⟩
  have heq : D f ∘ g = Prod.fst ∘ Subtype.val := funext fun p => PontryaginDual.ext p.2.2
  refine isProperMap_of_comp_of_surj hg (map_continuous (D f)) ?_ hsur
  rw [heq]
  exact isProperMap_fst_of_compactSpace.comp hs.isClosedEmbedding_subtypeVal.isProperMap

end

lemma dual_injective {f : G →ₜ* H} (hd : DenseRange f) : Injective (D f) := by
  intro c d h
  exact PontryaginDual.ext (fun y => congrFun (hd.equalizer (map_continuous c)
    (map_continuous d) (by funext x; exact DFunLike.congr_fun h x)) y)

lemma desc {K : Type*} [Group K] [TopologicalSpace K] {q : G →ₜ* H}
    (hq : IsQuotientMap q) (f : G →ₜ* K) (h : ∀ x, q x = 1 → f x = 1) :
    ∃ d : H →ₜ* K, ∀ x, d (q x) = f x := by
  obtain ⟨r, hr⟩ := hq.surjective.hasRightInverse
  let d := q.toMonoidHom.liftOfRightInverse r hr ⟨f.toMonoidHom, fun {x} => h x⟩
  have hd : d.comp q.toMonoidHom = f.toMonoidHom := MonoidHom.liftOfRightInverse_comp ..
  have heq : d ∘ q = f := congrArg DFunLike.coe hd
  have hc : Continuous d := hq.continuous_iff.mpr (by rw [heq]; exact map_continuous f)
  exact ⟨⟨d, hc⟩, congrFun heq⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]

lemma closedEmb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hp : IsProperMap f) (hi : Injective f) : IsClosedEmbedding f :=
  IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hp.continuous, hi, hp.isClosedMap⟩

lemma dual_open_surj_proper {f : G →ₜ* H} (hp : IsProperMap f) (hs : Surjective f) :
    IsOpenMap (D f) := by
  have hq := hp.isClosedMap.isQuotientMap hp.continuous hs
  have he := closedEmb (proper_open
    (MonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap)
    (dual_injective hs.denseRange)
  let K := f.toMonoidHom.ker
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (show IsCompact (K : Set G) from hp.isCompact_preimage
      (isCompact_singleton (x := 1)))
  let i : K →ₜ* G := ⟨K.subtype, continuous_subtype_val⟩
  have h : range (D f) = D i ⁻¹' {1} := by
    ext c
    constructor
    · rintro ⟨d, rfl⟩
      refine PontryaginDual.ext fun x => ?_
      change d (f x) = 1
      rw [show f x = 1 from x.2, map_one]
    · intro hc
      obtain ⟨d, hd⟩ := desc hq (show G →ₜ* Circle from c) (fun x hx =>
        DFunLike.congr_fun (show D i c = 1 from hc) ⟨x, hx⟩)
      exact ⟨d, PontryaginDual.ext hd⟩
  refine IsOpenEmbedding.isOpenMap ⟨he.isEmbedding, ?_⟩
  rw [h]
  exact (isOpen_discrete _).preimage (map_continuous _)

variable [LocallyCompactSpace H] [T2Space G] [T2Space H]

lemma dual_dense {f : G →ₜ* H} (hi : Injective f) : DenseRange (D f) :=
  dense_separates (D f).toMonoidHom.range (fun _ _ h => hi <|
    bidual_homeo.injective (PontryaginDual.ext fun c => h _ ⟨c, rfl⟩))

def e : G ≃ₜ PontryaginDual (PontryaginDual G) :=
  bidual_homeo.homeomorph

lemma double (f : G →ₜ* H) : D (D f) = e ∘ f ∘ e.symm := by
  apply funext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [comp_apply, Homeomorph.symm_apply_apply]
  exact PontryaginDual.ext (fun _ => rfl)

lemma double' (f : G →ₜ* H) : f = e.symm ∘ D (D f) ∘ e := by
  funext x
  rw [double]
  simp

omit [T2Space G] in
lemma open_of_proper {f : G →ₜ* H} (hp : IsProperMap (D f)) : IsOpenMap f := by
  let K := f.toMonoidHom.ker
  have : IsClosed (K : Set G) := isClosed_singleton.preimage (map_continuous f)
  let q : G →ₜ* G ⧸ K := ⟨QuotientGroup.mk' K, (QuotientGroup.isQuotientMap_mk K).continuous⟩
  have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk K
  have hk (x : G) : q x = 1 ↔ f x = 1 := QuotientGroup.eq_one_iff _
  obtain ⟨d, hd⟩ := desc hq f (fun x => (hk x).mp)
  have hi : Injective d := by
    apply (injective_iff_map_eq_one d).mpr
    intro x
    obtain ⟨x, rfl⟩ := hq.surjective x
    rw [hd, hk]
    exact id
  have heq : f = d.comp q := DFunLike.ext _ _ fun x => (hd x).symm
  have hdp : IsProperMap (D d) := by
    apply isProperMap_of_comp_of_t2 (map_continuous _) (map_continuous (D q))
    rw [heq, PontryaginDual.map_comp] at hp
    exact hp
  have hs : Surjective (D d) := fun x =>
    (hdp.isClosedMap.isClosed_range.closure_subset (dual_dense hi x))
  rw [heq]
  change IsOpenMap (d ∘ q)
  rw [double' d]
  exact (e.symm.isOpenMap.comp ((dual_open_surj_proper hdp hs).comp e.isOpenMap)).comp
    QuotientGroup.isOpenMap_coe

lemma open_iff (f : G →ₜ* H) : IsOpenMap (D f) ↔ IsProperMap f := by
  constructor
  · intro h
    rw [double' f]
    exact e.symm.isProperMap.comp ((proper_open h).comp e.isProperMap)
  · intro h
    apply open_of_proper
    rw [double]
    exact e.isProperMap.comp (h.comp e.symm.isProperMap)

lemma dense_iff (f : G →ₜ* H) : DenseRange (D f) ↔ Injective f := by
  refine ⟨fun h => ?_, dual_dense⟩
  rw [double' f]
  exact e.symm.injective.comp ((dual_injective h).comp e.injective)

lemma injective_iff (f : G →ₜ* H) : Injective (D f) ↔ DenseRange f := by
  refine ⟨fun h => ?_, dual_injective⟩
  rw [double' f]
  exact e.symm.surjective.denseRange.comp
    ((dual_dense h).comp e.surjective.denseRange (map_continuous _)) e.symm.continuous

lemma surj {M N : Type*} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
    [IsTopologicalGroup N] {f : M →ₜ* N} (hd : DenseRange f) (ho : IsOpenMap f) :
    Surjective f :=
  dense_nhds_surjective hd (ho.isOpen_range.mem_nhds ⟨1, map_one f⟩)

universe u v

public theorem _root_.OAI.Analysis.Langlands.pontryaginAPI : PontryaginAPI.{u,v} where
  bidual_homeo _ := bidual_homeo
  dense_iff := dense_iff
  surjective f hf := surj (dual_dense hf.injective) ((open_iff f).mpr hf.isProperMap)
  open_iff := open_iff
  injective_iff := injective_iff
  closedEmbedding_iff f := by
    constructor
    · intro he
      have ho := open_of_proper he.isProperMap
      exact ⟨ho, surj ((injective_iff f).mp he.injective) ho⟩
    · rintro ⟨ho, hs⟩
      exact closedEmb (proper_open ho) (dual_injective hs.denseRange)
  proper_iff _ := ⟨open_of_proper, proper_open⟩

end OAI.Analysis.Langlands.Pontryagin
