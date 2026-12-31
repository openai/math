module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import Mathlib.Order.Monotone.Union

/-!
# Global causal paths

Implementation lemmas for `LimitAPI`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit

set_option autoImplicit false

open Set Filter
open scoped Topology

section

variable {M : Mfd 4} {g : Lor M} {U V : Set M} {x : M}
variable {p : ℝ → M} {I : Set ℝ} {a : ℝ}

/-! ## Reparametrizing intervals -/

-- If there is no last point, the tail can be parametrized by [0, ∞).

private lemma tail_param (hI : I.OrdConnected) (ha : a ∈ I)
    (hn : ¬ ∃ b, IsGreatest I b) :
    ∃ f : ℝ → ℝ, f 0 = a ∧ f '' Ici 0 = I ∩ Ici a ∧
      ContinuousOn f (Ici 0) ∧ StrictMonoOn f (Ici 0) := by
  by_cases hb : BddAbove I
  · let b := sSup I
    have bl : IsLUB I b := isLUB_csSup ⟨a, ha⟩ hb
    have hlt (t : ℝ) (ht : t ∈ I) : t < b :=
      (bl.1 ht).lt_of_ne (by rintro rfl; exact hn ⟨_, ht, bl.1⟩)
    have hba := sub_pos.mpr (hlt a ha)
    let f (s : ℝ) := b - (b - a) / (s + 1)
    have f₀ : f 0 = a := by simp [f]
    have pos {s : ℝ} (hs : s ∈ Ici 0) := add_pos_of_nonneg_of_pos hs zero_lt_one
    have hm : StrictMonoOn f (Ici 0) := fun _ hs _ _ lst =>
      sub_lt_sub_left (div_lt_div_of_pos_left hba (pos hs) (add_lt_add_left lst _)) _
    refine ⟨f, f₀, ?_, continuousOn_const.sub (continuousOn_const.div
      (continuousOn_id.add continuousOn_const) fun _ hs => (pos hs).ne'), hm⟩
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, hft, _⟩ := bl.exists_between
        (show f s < b from sub_lt_self _ (div_pos hba (pos hs)))
      have hle : a ≤ f s := f₀ ▸ hm.monotoneOn self_mem_Ici hs hs
      exact ⟨hI.out ha ht ⟨hle, hft.le⟩, hle⟩
    · rintro t ⟨ht, hat⟩
      refine ⟨(b - a) / (b - t) - 1, sub_nonneg.mpr
        ((one_le_div (sub_pos.mpr (hlt t ht))).mpr (sub_le_sub_left hat _)), ?_⟩
      simp [f, div_div_cancel₀ hba.ne']
  · refine ⟨(· + a), zero_add _, ?_, continuousOn_id.add continuousOn_const,
      fun _ _ _ _ l => add_lt_add_left l _⟩
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hle := le_add_of_nonneg_left (a := a) hs
      obtain ⟨t, ht, hlt⟩ := not_bddAbove_iff.mp hb (s + a)
      exact ⟨hI.out ha ht ⟨hle, hlt.le⟩, hle⟩
    · rintro t ⟨_, hat⟩
      exact ⟨t - a, mem_Ici.mpr (sub_nonneg.mpr hat), sub_add_cancel ..⟩

lemma neg_ordConnected (hI : I.OrdConnected) : ((-·) ⁻¹' I).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩

private lemma full_param (hI : I.OrdConnected) (ha : a ∈ I)
    (hn : ¬ ∃ b, IsGreatest I b) (hm : ¬ ∃ b, IsLeast I b) :
    ∃ f : ℝ → ℝ, f 0 = a ∧ range f = I ∧ Continuous f ∧ StrictMono f := by
  obtain ⟨r, r₀, rim, rc, rm⟩ := tail_param hI ha hn
  have mem {x : ℝ} (hx : x ∈ I) : -x ∈ (-·) ⁻¹' I := by simpa using hx
  obtain ⟨l, l₀, lim, lc, lm⟩ := tail_param (neg_ordConnected hI) (mem ha) <| by
    rintro ⟨b, hb⟩
    exact hm ⟨-b, hb.1, fun _ hx => neg_le.mp (hb.2 (mem hx))⟩
  let f := splice (fun s => -l (-s)) r 0
  have fl : EqOn f (fun s => -l (-s)) (Iic 0) := fun _ hs => splice_left hs
  have fr : EqOn f r (Ici 0) := fun _ hs => splice_right (by simp [l₀, r₀]) hs
  have n : MapsTo (-·) (Iic (0 : ℝ)) (Ici 0) := fun _ hs => mem_Ici.mpr (neg_nonneg.mpr hs)
  refine ⟨f, (fr self_mem_Ici).trans r₀, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      rcases le_total s 0 with hs | hs
      · rw [fl hs]
        exact (lim.subset ⟨_, n hs, rfl⟩).1
      · rw [fr hs]
        exact (rim.subset ⟨_, hs, rfl⟩).1
    · intro t ht
      rcases le_total t a with h | h
      · obtain ⟨s, hs, e⟩ := lim.symm.subset ⟨mem ht, neg_le_neg h⟩
        exact ⟨-s, (fl (show -s ≤ 0 from neg_nonpos.mpr hs)).trans (by simp [e])⟩
      · obtain ⟨s, hs, e⟩ := rim.symm.subset ⟨ht, h⟩
        exact ⟨s, (fr hs).trans e⟩
  · rw [← continuousOn_univ, ← Iic_union_Ici (a := 0)]
    exact ((lc.comp continuousOn_id.neg n).neg.congr fl).union_of_isClosed (rc.congr fr)
      isClosed_Iic isClosed_Ici
  · refine StrictMonoOn.Iic_union_Ici (a := 0) ?_ ?_
    · intro s hs t ht hst
      rw [fl hs, fl ht]
      exact neg_lt_neg (lm (n ht) (n hs) (neg_lt_neg hst))
    · intro s hs t ht hst
      rw [fr hs, fr ht]
      exact rm hs ht hst

private lemma not_greatest (hm : MapsTo p I U)
    (hp : ∀ x ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 x)) :
    ¬ ∃ b, IsGreatest I b := by
  rintro ⟨b, hb⟩
  exact hp _ (hm hb.1) (by rw [upperEnd_eq_pure hb, Tendsto, map_pure]; exact pure_le_nhds _)

lemma reparam_ray (hp : g.CausalOn p I) (hI : I.OrdConnected) (hm : MapsTo p I U) (ha : a ∈ I)
    (hu : ∀ x ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 x)) :
    ∃ f, g.Ray U (p ∘ f) ∧ f 0 = a ∧ f '' Ici 0 = I ∩ Ici a ∧
      ContinuousOn f (Ici 0) ∧ StrictMonoOn f (Ici 0) := by
  obtain ⟨f, f₀, im, fc, fm⟩ := tail_param hI ha (not_greatest hm hu)
  have map : MapsTo f (Ici 0) I := fun _ ht => (im.subset ⟨_, ht, rfl⟩).1
  refine ⟨f, ⟨hp.reparam map fc fm.monotoneOn, hm.comp map, fun x hx ht => hu x hx ?_⟩,
    f₀, im, fc, fm⟩
  rwa [← upperEnd_inter_Ici ha, ← im, upperEnd_image fm.monotoneOn, upperEnd_Ici, tendsto_map'_iff]

lemma reparam_line (hp : g.CausalOn p I) (hI : I.OrdConnected) (hm : MapsTo p I U) (ha : a ∈ I)
    (hu : ∀ x ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 x))
    (hl : ∀ x ∈ U, ¬ Tendsto p (lowerEnd I) (𝓝 x)) :
    ∃ f, g.Line U (p ∘ f) ∧ f 0 = a ∧ range f = I ∧ Continuous f ∧ StrictMono f := by
  have hnl : ¬ ∃ b, IsLeast I b := by
    rintro ⟨b, hb⟩
    apply hl _ (hm hb.1)
    rw [lowerEnd_eq_pure hb, Tendsto, map_pure]
    exact pure_le_nhds _
  obtain ⟨f, f₀, im, fc, fs⟩ := full_param hI ha (not_greatest hm hu) hnl
  have map : MapsTo f univ I := fun _ _ => im.subset ⟨_, rfl⟩
  have fm := fs.monotone.monotoneOn univ
  refine ⟨f, ⟨hp.reparam map fc.continuousOn fm, fun _ => hm (map trivial),
    fun x hx ht => hu x hx ?_, fun x hx ht => hl x hx ?_⟩, f₀, im, fc, fs⟩
  · rwa [← im, ← image_univ, upperEnd_image fm, upperEnd_univ, tendsto_map'_iff]
  · rwa [← im, ← image_univ, lowerEnd_image fm, lowerEnd_univ, tendsto_map'_iff]

/-- Inextendibility is preserved on restricting to a connected component in
the preimage of an open set. One end; apply again in the order dual. -/
private lemma restrict_endpoint {α : Type} [ConditionallyCompleteLinearOrder α]
    [DenselyOrdered α] [NoMaxOrder α] [TopologicalSpace α] [OrderTopology α]
    [LocallyConnectedSpace α] {p : α → M} {a : α} (hp : Continuous p) (ho : IsOpen (p ⁻¹' U))
    (ha : p a ∈ U) (hx : x ∈ U) (hno : ¬ Tendsto p atTop (𝓝 x)) :
    ¬ Tendsto p (upperEnd (connectedComponentIn (p ⁻¹' U) a)) (𝓝 x) := by
  let J := connectedComponentIn (p ⁻¹' U) a
  have haj : a ∈ J := mem_connectedComponentIn (show a ∈ p ⁻¹' U from ha)
  intro ht
  change Tendsto p (upperEnd J) _ at ht
  by_cases h : BddAbove J
  · -- If the interval ends at a finite time, p would belong to U there.
    let b := sSup J
    have hb : IsLUB J b := isLUB_csSup ⟨_, haj⟩ h
    have hlim : upperEnd J ≤ 𝓝 b := by
      rw [← tendsto_id', tendsto_order]
      constructor <;> intro c hc
      · obtain ⟨d, hd, hcd, _⟩ := hb.exists_between hc
        exact (upperEnd_ge hd).mono fun _ hy => hcd.trans_le hy
      · exact (upperEnd_mem J).mono fun _ hy => (hb.1 hy).trans_lt hc
    have := upperEnd_neBot ⟨_, haj⟩
    have e : x = p b := tendsto_nhds_unique ht ((hp.tendsto b).mono_left hlim)
    have hbU : b ∈ p ⁻¹' U := show p b ∈ U from e ▸ hx
    have hJ : J ∈ 𝓝 b := by
      have hn := connectedComponentIn_mem_nhds (ho.mem_nhds hbU)
      obtain ⟨d, hd, hd'⟩ := ((upperEnd_mem J).and (hlim hn)).exists
      rwa [connectedComponentIn_eq hd', ← connectedComponentIn_eq hd] at hn
    obtain ⟨d, hbd, hd⟩ := ((frequently_gt_nhds b).and_eventually hJ).exists
    exact hbd.not_ge (hb.1 hd)
  · have hJ : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have he : upperEnd J = atTop := by
      apply map_val_atTop_of_Ici_subset (a := a)
      intro t ht
      obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp h t
      exact hJ.out haj hu ⟨ht, htu.le⟩
    rw [he] at ht
    exact hno ht

lemma restrict_line (hp : g.Line V p) (h : U ⊆ V) (ho : ∀ x ∈ U, U ∈ 𝓝[V] x) (ha : p a ∈ U) :
    ∃ f, g.Line U (p ∘ f) ∧ f 0 = a ∧ Continuous f ∧ StrictMono f := by
  have hopen : IsOpen (p ⁻¹' U) := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have htend : Tendsto p (𝓝 t) (𝓝[V] (p t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp.continuous.tendsto t, Eventually.of_forall hp.mem⟩
    exact htend (ho _ ht)
  let J := connectedComponentIn (p ⁻¹' U) a
  have haj : a ∈ J := mem_connectedComponentIn (show a ∈ p ⁻¹' U from ha)
  have hu (x) (hx : x ∈ U) : ¬ Tendsto p (upperEnd J) (𝓝 x) :=
    restrict_endpoint hp.continuous hopen ha hx (hp.future _ (h hx))
  have : LocallyConnectedSpace ℝᵒᵈ := (inferInstance : LocallyConnectedSpace ℝ)
  have hl (x) (hx : x ∈ U) : ¬ Tendsto p (lowerEnd J) (𝓝 x) :=
    restrict_endpoint (α := ℝᵒᵈ) hp.continuous hopen ha hx (hp.past _ (h hx))
  obtain ⟨f, hf, f₀, _, hc⟩ := reparam_line (hp.causalOn.mono (subset_univ J))
    isPreconnected_connectedComponentIn.ordConnected
    (show MapsTo p J U from connectedComponentIn_subset ..) haj hu hl
  exact ⟨f, hf, f₀, hc⟩

/-! ## Attaching an endpoint

The causal condition defined by local scalar tests also holds up to an endpoint.
Thus, by a change to a bounded parameter, the endpoint is causally related to
each point of the curve.
-/

private lemma close_curve (hp : g.CausalOn p (Ico 0 1))
    (ht : Tendsto p (𝓝[<] 1) (𝓝 (p 1))) : g.CausalOn p (Icc 0 1) := by
  refine CausalOn.of_interior (hp.mono (by rw [interior_Icc]; exact Ioo_subset_Ico_self)) ?_
  intro s hs
  rcases hs.2.eq_or_lt with rfl | h
  · exact (show ContinuousWithinAt p (Iio 1) 1 from ht).insert.mono
      (fun _ h => h.2.eq_or_lt)
  · refine (hp.continuousOn s ⟨hs.1, h⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Iio_mem_nhds h)] with t ht
    exact ⟨ht.1.1, ht.2⟩

private lemma causal_top (hp : g.CausalOn p (Ici 0)) (hm : MapsTo p (Ici 0) U)
    (ht : Tendsto p atTop (𝓝 x)) (hx : x ∈ U) : g.Causal U (p 0) x := by
  let f (t : ℝ) := (1 - t)⁻¹ + -1
  have f₀ : f 0 = 0 := by simp [f]
  have pos {t : ℝ} (h : t < 1) : 0 < 1 - t := sub_pos.mpr h
  have fm : MonotoneOn f (Ico 0 1) := fun _ _ _ hu l =>
    add_le_add_left (inv_anti₀ (pos hu.2) (sub_le_sub_left l _)) _
  have map : MapsTo f (Ico 0 1) (Ici 0) := fun _ h =>
    f₀ ▸ fm ⟨le_rfl, zero_lt_one⟩ h h.1
  have fc : ContinuousOn f (Ico 0 1) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun _ h => (pos h.2).ne').add continuousOn_const
  have ft : Tendsto f (𝓝[<] 1) atTop := by
    have h₀ : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun _ h => pos h⟩
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id'.mpr (nhdsWithin_le_nhds (s := Iio 1) (a := 1)))
    exact tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.comp h₀)
  let q t := if t < 1 then p (f t) else x
  have q₁ : q 1 = x := ite_eq_right (lt_irrefl _)
  refine ⟨q, close_curve ((hp.reparam map fc fm).congr fun _ h => ite_eq_left h.2) ?_, ?_,
    (ite_eq_left zero_lt_one).trans (congrArg p f₀), q₁⟩
  · rw [q₁]
    exact (ht.comp ft).congr' (eventually_nhdsWithin_of_forall fun _ h => (ite_eq_left h).symm)
  · intro t h
    unfold q
    split
    · exact hm (map ⟨h.1, ‹t < 1›⟩)
    · exact hx

lemma causal_upper (hp : g.CausalOn p I) (hI : I.OrdConnected) (hm : MapsTo p I U) (ha : a ∈ I)
    (ht : Tendsto p (upperEnd I) (𝓝 x)) (hx : x ∈ U) : g.Causal U (p a) x := by
  by_cases h : ∃ b, IsGreatest I b
  · obtain ⟨b, hb⟩ := h
    rw [upperEnd_eq_pure hb] at ht
    have e : x = p b := tendsto_nhds_unique ht (by rw [Tendsto, map_pure]; exact pure_le_nhds _)
    rw [e]
    have sub := hI.out ha hb.1
    exact (hp.mono sub).causal (hb.2 ha) (hm.mono_left sub)
  obtain ⟨f, f₀, im, fc, fs⟩ := tail_param hI ha h
  have map : MapsTo f (Ici 0) I := fun _ h => (im.subset ⟨_, h, rfl⟩).1
  rw [← upperEnd_inter_Ici ha, ← im, upperEnd_image fs.monotoneOn, upperEnd_Ici,
    tendsto_map'_iff] at ht
  rw [← f₀]
  exact causal_top (hp.reparam map fc fs.monotoneOn) (hm.comp map) ht hx

/-- Partial imprisonment implies convergence under strong causality. -/
lemma tendsto_upper (hs : g.StronglyCausal U) (hp : g.CausalOn p I) (hI : I.OrdConnected)
    (hm : MapsTo p I U) (hc : IsCompact V) (hv : V ⊆ U) (hf : ∃ᶠ t in upperEnd I, p t ∈ V) :
    ∃ x ∈ V, Tendsto p (upperEnd I) (𝓝 x) := by
  obtain ⟨x, hx, hx'⟩ := hc.exists_mapClusterPt_of_frequently hf
  refine ⟨x, hx, ?_⟩
  intro W hW
  obtain ⟨S, hS, h⟩ := hs (hv hx) W hW
  have fr := ((mapClusterPt_iff_frequently.mp hx') S hS).and_eventually (upperEnd_mem I)
  obtain ⟨a, hpa, ha⟩ := fr.exists
  have path {a b} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) : g.Causal U (p a) (p b) :=
    (hp.mono (hI.out ha hb)).causal hab (hm.mono_left (hI.out ha hb))
  change ∀ᶠ t in upperEnd I, p t ∈ W
  filter_upwards [upperEnd_mem I, upperEnd_ge ha] with t ht hat
  obtain ⟨b, ⟨hpb, hb⟩, htb⟩ := (fr.and_eventually (upperEnd_ge ht)).exists
  exact h hpa hpb (path ha ht hat) (path ht hb htb)

lemma prepend {q : ℝ → M} (hp : g.Ray U p) (_ha : 0 ≤ a)
    (hq : g.CausalOn q (Icc 0 a)) (hm : MapsTo q (Icc 0 a) U) (he : q a = p 0) :
    ∃ r, g.Ray U r ∧ EqOn r q (Icc 0 a) ∧ EqOn r (fun t => p (t - a)) (Ici a) := by
  let q' := p ∘ (· - a)
  have e : q a = q' a := by simpa [q'] using he
  have map : MapsTo (· - a) (Ici 0 ∩ Ici a) (Ici 0) :=
    fun _ ht => mem_Ici.mpr (sub_nonneg.mpr ht.2)
  have cr : g.CausalOn q' (Ici 0 ∩ Ici a) :=
    hp.causalOn.reparam map (continuousOn_id.sub continuousOn_const)
      (fun _ _ _ _ l => sub_le_sub l le_rfl)
  refine ⟨splice q q' a, ⟨CausalOn.splice (by rwa [Ici_inter_Iic]) cr e,
    mapsTo_splice (by rwa [Ici_inter_Iic]) (hp.mapsTo.comp map), ?_⟩,
    fun _ ht => splice_left ht.2, fun _ ht => splice_right e ht⟩
  intro x hx ht
  apply hp.future x hx
  rw [← map_sub_atTop_eq a, tendsto_map'_iff]
  exact ht.congr' ((eventually_ge_atTop a).mono fun _ h => splice_right e h)

end

/-!
## Constructing inextendible paths

We concatenate a sequence of paths avoiding convergence. This will be used

* here, for existence of inextendible timelike paths in open regions;
* in the limit curve argument, for gluing local limiting segments.

To ensure non-convergence, choose steps leaving a neighborhood at each point
at a locally uniform scale; we implement this with a countable cover.

Implementation lemmas for `LimitAPI`.
-/

variable {M : Mfd 4} {g : Lor M} {U S : Set M} {x : M}

private lemma jumps (hS : S ⊆ U) (hx : x ∈ S) (R : M → M → Prop)
    (step : ∀ z ∈ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ y ∈ S, y ∈ W → ∃ b ∈ S, b ∉ W ∧ R y b) :
    ∃ u : ℕ → M, u 0 = x ∧ (∀ n, R (u n) (u (n + 1))) ∧ ∀ z ∈ U, ¬ Tendsto u atTop (𝓝 z) := by
  classical
  have : Nonempty U := ⟨⟨x, hS hx⟩⟩
  choose W ho hz step using fun z : U => step z z.property
  choose V hv hc sub using fun z => exists_mem_nhds_isClosed_subset ((ho z).mem_nhds (hz z))
  obtain ⟨k, hk⟩ := eq_open_union_nat (fun z => interior (V z)) (fun _ => isOpen_interior)
  have cover (z : M) (hz : z ∈ U) : ∃ i, z ∈ interior (V (k i)) :=
    mem_iUnion.mp (hk.symm.subset (mem_iUnion.mpr ⟨⟨z, hz⟩,
      mem_interior_iff_mem_nhds.mpr (hv ⟨z, hz⟩)⟩))

  -- Jump out of W corresponding to the first interior V containing y.
  let h (y : S) := cover y (hS y.property)
  let i (y : S) := Nat.find (h y)
  have sp (y : S) : (y : M) ∈ V (k (i y)) :=
    interior_subset (Nat.find_spec (h y))
  choose b hb hout hr using fun y => step _ y.1 y.2 (sub _ (sp y))
  let u : ℕ → S := Nat.rec ⟨x, hx⟩ fun _ y => ⟨_, hb y⟩
  refine ⟨Subtype.val ∘ u, rfl, fun n => hr (u n), ?_⟩

  -- If u converges, i(u n) stays bounded, but none of these jumps
  -- remain possible.
  intro z hz ht
  obtain ⟨j, hj⟩ := cover z hz
  have ht' : Tendsto (fun n => (u (n + 1)).1) atTop (𝓝 z) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have he : ∀ᶠ n in atTop, ∀ l ∈ Iic j,
      (u n).1 ∈ V (k l) → (u (n + 1)).1 ∈ W (k l) := by
    rw [eventually_all_finite (finite_Iic _)]
    intro l _
    by_cases hl : z ∈ V (k l)
    · filter_upwards [ht' ((ho _).mem_nhds (sub _ hl))] with _ h using fun _ => h
    · filter_upwards [ht ((hc _).isOpen_compl.mem_nhds hl)] with _ h using fun h' => (h h').elim
  obtain ⟨n, he, hn⟩ := (he.and (ht.eventually (isOpen_interior.mem_nhds hj))).exists
  exact hout (u n) (he _ (Nat.find_min' (h (u n)) hn) (sp _))

/-- Chain over the positive half-line. -/
private lemma chain (P : Set ℝ → Prop)
    (hloc : (∀ t ∈ Ici (0 : ℝ), ∃ I ∈ 𝓝[Ici 0] t, P I) → P (Ici 0))
    (mono : ∀ {I J}, P I → J ⊆ I → P J)
    (join : ∀ {t : ℝ} {I}, P (I ∩ Iic t) → P (I ∩ Ici t) → P I)
    (pieces : ∀ n : ℕ, P (Icc n (n + 1))) : P (Ici 0) := by
  have pref (n : ℕ) : P (Icc 0 (n + 1)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using pieces 0
    | succ n ih =>
      apply join (t := (n : ℝ) + 1)
      · exact mono ih (fun _ h => ⟨h.1.1, h.2⟩)
      · rw [← Nat.cast_succ n]
        exact mono (pieces _) (fun _ h => ⟨h.2, h.1.2⟩)
  refine hloc fun t _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine ⟨_, ?_, pref n⟩
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (hn.trans (lt_add_one _)))

/-- Glue the path segments. If T, carry a timelike condition in addition. -/
private lemma ray_chain (T : Prop) (u : ℕ → M)
    (hu : ∀ z ∈ U, ¬ Tendsto u atTop (𝓝 z))
    (h : ∀ n : ℕ, ∃ q : ℝ → M, g.CausalOn q (Icc n (n + 1)) ∧
      MapsTo q (Icc n (n + 1)) U ∧ q n = u n ∧ q (n + 1) = u (n + 1) ∧
      (T → g.TimelikeOn q (Icc n (n + 1)))) :
    ∃ p, g.Ray U p ∧ p 0 = u 0 ∧ (T → g.TimelikeOn p (Ici 0)) := by
  choose q hc hm q₀ q₁ ht using h
  let p (t : ℝ) := q ⌊t⌋₊ t
  have pu (n : ℕ) : p n = u n := by simp [p, q₀]
  have piece (n : ℕ) : EqOn p (q n) (Icc n (n + 1)) := by
    intro t h
    rcases h.2.eq_or_lt with rfl | hlt
    · rw [q₁, ← Nat.cast_succ, pu]
    · exact congrArg (fun k => q k t)
        ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h.1)).mpr ⟨h.1, hlt⟩)
  refine ⟨p, ⟨?_, ?_, ?_⟩, by simpa using pu 0, fun hT => ?_⟩
  · exact chain _ CausalOn.of_local CausalOn.mono (fun hl => hl.join)
      (fun n => (hc n).congr (piece n))
  · exact fun t h => hm _ ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩
  · intro z hz hlim
    exact hu z hz ((hlim.comp tendsto_natCast_atTop_atTop).congr (fun n => pu n))
  · exact chain _ TimelikeOn.of_local TimelikeOn.mono (fun hl => hl.join)
      (fun n => (ht n hT).congr (piece n))

variable [PathTheory]

private lemma ray_chain' (T : Prop) (u : ℕ → M)
    (hu : ∀ z ∈ U, ¬ Tendsto u atTop (𝓝 z))
    (h : ∀ n, ∃ q, g.CausalOn q (Icc 0 1) ∧ MapsTo q (Icc 0 1) U ∧
      q 0 = u n ∧ q 1 = u (n + 1) ∧ (T → g.TimelikeOn q (Icc 0 1))) :
    ∃ p, g.Ray U p ∧ p 0 = u 0 ∧ (T → g.TimelikeOn p (Ici 0)) := by
  refine ray_chain T u hu fun n => ?_
  obtain ⟨q, hc, hm, q₀, q₁, ht⟩ := h n
  let f (t : ℝ) := t - n
  have map : MapsTo f (Icc n (n + 1)) (Icc 0 1) :=
    fun _ h => ⟨sub_nonneg.mpr h.1, sub_le_iff_le_add'.mpr h.2⟩
  refine ⟨q ∘ f, hc.reparam map (continuousOn_id.sub continuousOn_const)
    (fun _ _ _ _ l => sub_le_sub l le_rfl), hm.comp map, by simpa [f] using q₀,
    by simpa [f] using q₁, fun hT => ?_⟩
  refine (ht hT).reparam map (fun _ _ => contDiffAt_id.sub contDiffAt_const) ?_
  intro t _
  have hd : HasDerivAt f 1 t := (hasDerivAt_id' t).sub_const (n : ℝ)
  rw [hd.deriv]
  exact zero_lt_one

/-- Existence of a ray by iteration. It suffices to give causal steps
escaping a neighborhood and returning to S. -/
lemma ray_steps (hS : S ⊆ U) (hx : x ∈ S)
    (step : ∀ z ∈ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ y ∈ S, y ∈ W → ∃ b ∈ S, b ∉ W ∧ g.Causal U y b) :
    ∃ p, g.Ray U p ∧ p 0 = x := by
  obtain ⟨u, rfl, hc, hu⟩ := jumps hS hx _ step
  suffices ∃ p, g.Ray U p ∧ p 0 = u 0 ∧ (False → g.TimelikeOn p (Ici 0)) by
    obtain ⟨p, hp, e, _⟩ := this
    exact ⟨p, hp, e⟩
  refine ray_chain' False _ hu fun n => ?_
  obtain ⟨q, hq, hm, e, e'⟩ := hc n
  exact ⟨q, hq, hm, e, e', False.elim⟩

lemma ray_loop {y : M} (hxy : g.Causal U x y) (hyx : g.Causal U y x) (hne : x ≠ y) :
    ∃ p, g.Ray U p ∧ p 0 = x := by
  refine ray_steps (S := {x, y})
    (insert_subset hxy.left_mem (singleton_subset_iff.mpr hyx.left_mem))
    (mem_insert _ _) ?_
  intro z _
  by_cases e : z = y
  · subst z
    refine ⟨_, isOpen_compl_singleton, hne.symm, fun w hw hw' => ?_⟩
    have : w = y := (mem_insert_iff.mp hw).resolve_left hw'
    subst w
    exact ⟨x, mem_insert _ _, fun h => h rfl, hyx⟩
  · refine ⟨_, isOpen_compl_singleton, e, fun w hw hw' => ?_⟩
    have : w = x := (mem_insert_iff.mp hw).resolve_right hw'
    subst w
    exact ⟨y, by simp, fun h => h rfl, hxy⟩

private lemma timelike_ray (hg : g.GoodOn U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p, g.Ray U p ∧ p 0 = x ∧ g.TimelikeOn p (Ici 0) := by
  have step (z) (hz : z ∈ U) : ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ y ∈ U, y ∈ W → ∃ b ∈ U, b ∉ W ∧ g.Chron U y b := by
    obtain ⟨c, hc⟩ := (hg.frequent_chron (ho.mem_nhds hz)).1.exists
    obtain ⟨b, hne, hb, _⟩ := hc.exists_right_ne hg
    obtain ⟨W, sub, hW, hz⟩ := mem_nhds_iff.mp (hb.eventually_left hg ho)
    refine ⟨_, hW.inter isOpen_compl_singleton, ⟨hz, hne.symm⟩, ?_⟩
    exact fun _ _ hy => ⟨b, hb.right_mem, fun h => h.2 rfl, sub hy.1⟩
  obtain ⟨u, rfl, hc, hu⟩ := jumps subset_rfl hx _ step
  suffices ∃ p, g.Ray U p ∧ p 0 = u 0 ∧ (True → g.TimelikeOn p (Ici 0)) by simpa
  refine ray_chain' True _ hu fun n => ?_
  obtain ⟨q, hq, hm, e, e'⟩ := hc n
  exact ⟨q, hq.causalOn (fun _ ht => hg.good _ (hm ht)), hm, e, e', fun _ => hq⟩

variable {p q : ℝ → M}

lemma glue (hp : g.Ray U p) (hq : g.reverse.Ray U q) (he : p 0 = q 0) :
    ∃ r, g.Line U r ∧ EqOn r p (Ici 0) ∧ EqOn r (fun t => q (-t)) (Iic 0) := by
  let l (t : ℝ) := q (-t)
  have e : l 0 = p 0 := by simpa [l] using he.symm
  have cl := hq.causalOn.reverse
  rw [reverse_reverse] at cl
  have m : (univ ∩ Iic (0 : ℝ)) ⊆ (-·) ⁻¹' Ici 0 :=
    fun t h => show 0 ≤ -t from neg_nonneg.mpr h.2
  let r := splice l p 0
  have hm : MapsTo r univ U :=
    mapsTo_splice (fun _ h => hq.mapsTo (m h)) (hp.mapsTo.mono_left inter_subset_right)
  refine ⟨r, ⟨(cl.mono m).splice (hp.causalOn.mono inter_subset_right) e,
    fun _ => hm trivial, ?_, ?_⟩, fun _ ht => splice_right e ht, fun _ ht => splice_left ht⟩
  · intro x hx ht
    exact hp.future _ hx (ht.congr' ((eventually_ge_atTop 0).mono fun _ h => splice_right e h))
  · intro x hx ht
    apply hq.future _ hx
    rw [← map_neg_atBot, tendsto_map'_iff]
    exact ht.congr' ((eventually_le_atBot 0).mono fun _ h => splice_left h)

lemma extend (hp : g.Ray U p) (hg : g.GoodOn U) (ho : IsOpen U) :
    ∃ r, g.Line U r ∧ EqOn r p (Ici 0) := by
  obtain ⟨q, hq, eq, _⟩ := timelike_ray (PathTheory.good_reverse hg) ho hp.zero_mem
  obtain ⟨r, hr, er, _⟩ := glue hp hq eq.symm
  exact ⟨r, hr, er⟩

lemma exists_timelike_line (hg : g.GoodOn U) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p, g.Line U p ∧ p 0 = x ∧ g.TimelikeOn p univ := by
  obtain ⟨p, hp, ep, tp⟩ := timelike_ray hg ho hx
  obtain ⟨q, hq, eq, tq⟩ := timelike_ray (PathTheory.good_reverse hg) ho hx
  obtain ⟨r, hr, er, el⟩ := glue hp hq (ep.trans eq.symm)
  refine ⟨r, hr, (er self_mem_Ici).trans ep, TimelikeOn.join ?_
    ((tp.congr er).mono inter_subset_right)⟩
  have tl := tq.reverse
  rw [reverse_reverse] at tl
  exact (tl.mono (fun t h => show 0 ≤ -t from neg_nonneg.mpr h.2)).congr
    (el.mono inter_subset_right)

/-! ## Time-reversed statements -/

lemma reverse_line (hp : g.Line U p) : g.reverse.Line U (fun t => p (-t)) := by
  refine ⟨hp.causalOn.reverse, fun _ => hp.mem _, ?_, ?_⟩
  · intro x hx ht
    apply hp.past _ hx
    rwa [← map_neg_atTop, tendsto_map'_iff]
  · intro x hx ht
    apply hp.future _ hx
    rwa [← map_neg_atBot, tendsto_map'_iff]

lemma reverse_strongAt (hs : g.StrongAt U x) : g.reverse.StrongAt U x := by
  intro V hV
  obtain ⟨W, hw, h⟩ := hs V hV
  exact ⟨W, hw, fun _ ha _ hb _ haz hzb => h hb ha hzb.of_reverse haz.of_reverse⟩

variable {I : Set ℝ}

omit [PathTheory] in
private lemma map_upper (I : Set ℝ) :
    map (-·) (upperEnd ((-·) ⁻¹' I)) = lowerEnd I := by
  rw [← lowerEnd_image_anti
      ((show Antitone (fun s : ℝ => -s) from fun _ _ => neg_le_neg).antitoneOn _),
    image_preimage_eq I (fun s => ⟨-s, neg_neg s⟩)]

lemma causal_lower {a : ℝ} (hp : g.CausalOn p I) (hI : I.OrdConnected) (hm : MapsTo p I U)
    (ha : a ∈ I) (ht : Tendsto p (lowerEnd I) (𝓝 x)) (hx : x ∈ U) : g.Causal U x (p a) := by
  rw [← map_upper, tendsto_map'_iff] at ht
  have h : -a ∈ (-·) ⁻¹' I := by simpa using ha
  simpa using (causal_upper hp.reverse (neg_ordConnected hI) (fun _ ht => hm ht) h ht hx).of_reverse

lemma tendsto_lower (hs : g.StronglyCausal U) (hp : g.CausalOn p I) (hI : I.OrdConnected)
    (hm : MapsTo p I U) (hc : IsCompact S) (hv : S ⊆ U) (hf : ∃ᶠ t in lowerEnd I, p t ∈ S) :
    ∃ x ∈ S, Tendsto p (lowerEnd I) (𝓝 x) := by
  rw [← map_upper, frequently_map] at hf
  have hr : g.reverse.StronglyCausal U := fun _ hx => reverse_strongAt (hs hx)
  obtain ⟨x, hx, ht⟩ :=
    tendsto_upper hr hp.reverse (neg_ordConnected hI) (fun _ ht => hm ht) hc hv hf
  exact ⟨x, hx, by rwa [← map_upper, tendsto_map'_iff]⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit
