module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Relative.Patch
public import Mathlib.Topology.SeparatedMap
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Topological Ehresmann from vertically C¹ charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

set_option autoImplicit false

open Filter Topology

namespace Relative

variable {B T I : Type} [TopologicalSpace B] [TopologicalSpace T]
  {p : T → B} {M : I → Set T} {b : B}

namespace Atlas

variable {a : Atlas p M b} {f : B × Fiber p b → T} {x : Fiber p b}

lemma local_data (h : ∀ x, a.Step x f)
    {c : Chart p M} (hc : c ∈ a.charts) (hx : x.val ∈ c.e.source) :
    ∃ G, Vert G (b,c.v x) ∧ (∀ᶠ t in 𝓝 (c.v x), G (b,t) = t) ∧
      ∀ᶠ z in 𝓝 (b,x), c.v (f z) = G (z.1,c.v z.2) := by
  obtain ⟨G,hG,ev⟩ := (h x).coords hc hx
  refine ⟨G,hG,?_,ev⟩
  have ht := c.target hx x.property
  have hinto : Tendsto (c.into x) (𝓝 (c.v x)) (𝓝 x) := by
    simpa only [ContinuousAt, c.into_v x hx] using c.into_continuousAt x ht
  filter_upwards [(tendsto_const_nhds.prodMk_nhds hinto).eventually ev,
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (c.e.open_target.mem_nhds ht)] with v hv ht
  change (b,v) ∈ c.e.target at ht
  have hi : c.v (c.into x v) = v := by
    rw [c.into_val x ht, Chart.v, c.e.right_inv ht]
  rw [Step.center (h _), hi] at hv
  exact hv.symm

lemma injective [CompactSpace (Fiber p b)]
    (h : ∀ x, a.Step x f) (hs : IsSeparatedMap p) :
    ∀ᶠ c in 𝓝 b, Function.Injective (fun x => f (c,x)) := by
  have hloc (x y : Fiber p b) :
      ∀ᶠ z in 𝓝 (b,x,y), f (z.1,z.2.1) = f (z.1,z.2.2) → z.2.1 = z.2.2 := by
    have h1 : Tendsto (fun z => (z.1,z.2.1)) (𝓝 (b,x,y)) (𝓝 (b,x)) :=
      continuousAt_fst.prodMk continuousAt_snd.fst
    have h2 : Tendsto (fun z => (z.1,z.2.2)) (𝓝 (b,x,y)) (𝓝 (b,y)) :=
      continuousAt_fst.prodMk continuousAt_snd.snd
    by_cases he : x.val = y.val
    · obtain rfl : x = y := Subtype.ext he
      obtain ⟨c,hc,hx,-⟩ := a.cover x
      obtain ⟨G,hG,hg,ev⟩ := local_data h hc hx
      have cs := continuousAt_snd (p := (b,x,x))
      have cv := c.coord_continuousAt hx
      filter_upwards [h1.eventually ev, h2.eventually ev,
        h1.eventually (Step.in_src hx), h2.eventually (Step.in_src hx),
        ((continuousAt_fst (p := (b,x,x))).prodMk_nhds ((cv.tendsto.comp cs.fst).prodMk_nhds
          (cv.tendsto.comp cs.snd))).eventually (hG.local_injective hg)]
        with z e1 e2 z1 z2 hinj eq
      have : c.v z.2.1 = c.v z.2.2 :=
        hinj (e1.symm.trans ((congrArg c.v eq).trans e2))
      exact (c.into_v x z1).symm.trans ((congrArg (c.into x) this).trans (c.into_v x z2))
    obtain ⟨s,hx,t,hy,hd⟩ := isSeparatedMap_iff_nhds.mp hs _ _
      ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm) he
    filter_upwards [h1.eventually ((h x).tendsto.eventually hx),
      h2.eventually ((h y).tendsto.eventually hy)] with z hx hy eq
    exact False.elim (Set.disjoint_left.mp hd hx (eq.symm ▸ hy))
  have := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun c xy => f (c,xy.1) = f (c,xy.2) → xy.1 = xy.2)
    (fun (xy : Fiber p b × Fiber p b) _ => hloc xy.1 xy.2)
  exact this.mono fun c h x y => h (x,y) trivial

lemma image (h : ∀ x, a.Step x f) (x : Fiber p b) :
    ∀ᶠ t in 𝓝 x.val, ∃ y, f (p t, y) = t ∧ ∀ i, t ∈ M i → y.val ∈ M i := by
  obtain ⟨c,hc,hx,hcen⟩ := a.cover x
  obtain ⟨G,hG,hg,ev⟩ := local_data h hc hx
  have ht := c.target hx x.property
  have hi : Tendsto (c.into x) (𝓝 (c.v x)) (𝓝 x) := by
    simpa only [ContinuousAt, c.into_v x hx] using c.into_continuousAt x ht
  have e : Tendsto (fun z => (z.1,c.into x z.2)) (𝓝 (b,c.v x)) (𝓝 (b,x)) :=
    continuousAt_fst.prodMk_nhds (hi.comp (continuousAt_snd (p := (b,c.v x))))
  have hl : ∀ᶠ z in 𝓝 (b, c.v x),
      (c.into x z.2).val ∈ c.e.source ∧ c.v (c.into x z.2) = z.2 ∧
      c.e (f (z.1,c.into x z.2)) = (z.1,G z) ∧ f (z.1,c.into x z.2) ∈ c.e.source ∧
      ∀ i, z.2 ∈ c.mark i → G z ∈ c.mark i := by
    filter_upwards [e.eventually ev, e.eventually (h x).ok,
      e.eventually ((h x).tendsto.eventually (c.e.open_source.mem_nhds hx)),
      (continuousAt_const.prodMk continuousAt_snd).eventually (c.e.open_target.mem_nhds ht)]
      with z hz ok hf ht
    have hd : (c.into x z.2).val ∈ c.e.source := by
      rw [c.into_val x ht]; exact c.e.map_target ht
    have eq : c.v (c.into x z.2) = z.2 := by
      rw [c.into_val x ht, Chart.v, c.e.right_inv ht]
    change _ = G (z.1,c.v (c.into x z.2)) at hz
    rw [eq] at hz
    refine ⟨hd, eq, Prod.ext ((c.proj hf).trans ok.1) hz, hf, fun i hi => ?_⟩
    exact hz ▸ (c.marked hf i).mp (ok.2 i ((c.marked hd i).mpr (show c.v _ ∈ _ by rw [eq]; exact hi)))
  have ec : Tendsto c.e (𝓝 x.val) (𝓝 (b,c.v x)) := by
    rw [← c.app hx x.property]
    exact c.e.continuousAt hx
  filter_upwards [ec.eventually (hG.image hg hl), c.e.open_source.mem_nhds hx] with t hi ht
  rw [c.app ht rfl] at hi
  obtain ⟨v,hv,⟨hd,eq,he,hf,-⟩,hs⟩ := hi
  refine ⟨c.into x v, c.e.injOn hf ht (he.trans ?_), fun i hti => (c.marked hd i).mpr ?_⟩
  · exact Prod.ext (c.proj ht).symm hv
  · change c.v (c.into x v) ∈ _
    rw [show c.v (c.into x v) = v from eq]
    have hm := (c.marked ht i).mp hti
    refine hs _ (c.flat i).closed ((c.marked hx i).mp (hcen i ⟨_,hm⟩)) fun w hw hp => ?_
    simpa only [one_smul] using (c.flat i).affine hw (hp.2.2.2.2 i hw) hm 1

private lemma via_graph {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W] [CompactSpace W]
    (g : Y → W) (hg : IsClosed {z : Y × W | g z.1 = z.2}) : Continuous g := by
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  have he : g ⁻¹' s = Prod.fst '' ({z | g z.1 = z.2} ∩ Prod.snd ⁻¹' s) := by
    ext y
    constructor
    · intro hy; exact ⟨(y,g y), ⟨rfl,hy⟩,rfl⟩
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      exact (show g z.1 ∈ s from (show g z.1 = z.2 from hz).symm ▸ h)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hg.inter (hs.preimage continuous_snd))

variable (a)
include a

/-- Local trivialization preserving the markings. -/
lemma trivialize (hp : IsProperMap p) (hs : IsSeparatedMap p) :
    ∃ (s : Set B) (_ : IsOpen s) (hb : b ∈ s) (e : s × Fiber p b ≃ₜ ↥(p ⁻¹' s)),
      (∀ z, p (e z) = z.1.val) ∧ (∀ x, (e (⟨b,hb⟩, x)).val = x.val) ∧
        ∀ z i, (e z).val ∈ M i ↔ z.2.val ∈ M i := by
  have : CompactSpace (Fiber p b) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  have : T2Space (Fiber p b) := by
    refine (t2space_iff_isSeparatedMap b).mpr ?_
    have e := hs.comp_right (A := Fiber p b) continuous_subtype_val Subtype.val_injective
    rwa [show p ∘ (Subtype.val : Fiber p b → T) = fun _ => b from funext fun x => x.property] at e
  obtain ⟨f,h⟩ := a.patched isCompact_univ
  replace h : ∀ x, a.Step x f := fun x => h x trivial
  have im : {t | ∃ y, f (p t, y) = t ∧ ∀ i, t ∈ M i → y.val ∈ M i}
      ∈ comap p (𝓝 b) :=
    hp.isClosedMap.comap_nhds_le (mem_nhdsSet_iff_forall.mpr
      (fun x hx => image h ⟨x,hx⟩))
  obtain ⟨u,hu,im⟩ := mem_comap.mp im
  have ok : ∀ᶠ c in 𝓝 b, ∀ x, ContinuousAt f (c,x) ∧ p (f (c,x)) = c ∧
      ∀ i, x.val ∈ M i → f (c,x) ∈ M i :=
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun c x => ContinuousAt f (c,x) ∧ p (f (c,x)) = c ∧
        ∀ i, x.val ∈ M i → f (c,x) ∈ M i)
      (fun x _ => ((h x).cont.and (h x).ok))).mono fun _ hz x => hz x trivial
  obtain ⟨s,hsub,ho,hb⟩ := mem_nhds_iff.mp (inter_mem hu (ok.and (injective h hs)))
  let q := fun t : ↥(p ⁻¹' s) => (⟨p t,t.property⟩ : s)
  have hq : Continuous q := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  let F := fun z : s × Fiber p b => f (z.1,z.2)
  have hpF (z) : p (F z) = z.1.val := ((hsub z.1.property).2.1 z.2).2.1
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((hsub z.1.property).2.1 z.2).1.comp
      (f := fun z : s × Fiber p b => (z.1.val,z.2))
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hinj : Function.Injective F := by
    rintro ⟨c,x⟩ ⟨d,y⟩ he
    have hd := congrArg p he
    rw [hpF, hpF] at hd
    obtain rfl : c = d := Subtype.ext hd
    exact Prod.ext rfl ((hsub c.property).2.2 he)
  have him (t : ↥(p ⁻¹' s)) :
      ∃ x, F (q t,x) = t.val ∧ ∀ i, t.val ∈ M i → x.val ∈ M i :=
    im (show t.val ∈ p ⁻¹' u from (hsub t.property).1)
  choose g hg hm using him
  have gc : Continuous g := by
    refine via_graph g ?_
    have he : {z : ↥(p ⁻¹' s) × Fiber p b | g z.1 = z.2} = {z | z.1.val = F (q z.1,z.2)} :=
      Set.ext fun z => ⟨fun h => (show _ from (hg z.1).symm.trans
        (congrArg F (Prod.ext rfl h))),
        fun h => congrArg Prod.snd (hinj ((hg z.1).trans h))⟩
    rw [he]
    exact hs.isClosed_eqLocus (continuous_subtype_val.comp continuous_fst)
      (hF.comp ((hq.comp continuous_fst).prodMk continuous_snd))
      (funext fun z => (hpF (q z.1,z.2)).symm)
  let e : s × Fiber p b ≃ₜ ↥(p ⁻¹' s) := {
    toFun := fun z => ⟨F z, show p (F z) ∈ s from by rw [hpF]; exact z.1.property⟩
    invFun := fun t => (q t,g t)
    left_inv := fun z => hinj (hg _)
    right_inv := fun t => Subtype.ext (hg _)
    continuous_toFun := hF.subtype_mk _
    continuous_invFun := hq.prodMk gc
  }
  refine ⟨s,ho,hb,e,hpF,fun x => (h x).center, fun z i => ⟨fun hz => ?_,
    ((hsub z.1.property).2.1 z.2).2.2 i⟩⟩
  have he : g (e z) = z.2 := congrArg Prod.snd (e.symm_apply_apply z)
  rw [← he]
  exact hm _ _ hz

end Atlas
end Relative
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
