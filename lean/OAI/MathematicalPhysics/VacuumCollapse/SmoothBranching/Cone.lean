module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Topology on time-oriented cone data

Convergence to a good cone is convergence of metrics (through good cones) plus
eventual agreement on time orientation, tested by a single timelike vector.
Throughout, the set of good cones is clopen.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone

set_option autoImplicit false

noncomputable section

open Filter Set Matrix
open scoped Topology

open SmoothBranching.Extensions
open TopologicalSpace

variable {m n : ℕ} {c d : Cone n} {u v p : V n}
variable {X : Type*} {l : Filter X} {C : X → Cone n} {w : X → V n}

lemma continuous_g : Continuous (g : Cone n → _) :=
  continuous_def.mpr fun s hs => isOpen_generateFrom_of_mem (Or.inl ⟨s, hs, rfl⟩)

lemma isOpen_time_const (v : V n) : IsOpen {c : Cone n | c.time v} :=
  isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨v, rfl⟩))

lemma isOpen_good : IsOpen {c : Cone n | c.Good} :=
  isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inl rfl)))

lemma isOpen_bad (hc : ¬ c.Good) : IsOpen ({c} : Set (Cone n)) :=
  isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩)))

lemma isClosed_good : IsClosed {c : Cone n | c.Good} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun c hc => ?_)
  exact mem_of_superset ((isOpen_bad hc).mem_nhds rfl) (singleton_subset_iff.mpr hc)

lemma Good.eventually (h : c.Good) : ∀ᶠ d in 𝓝 c, d.Good :=
  isOpen_good.mem_nhds h

protected lemma Extensions.Filter.Tendsto.cone_g (h : Tendsto C l (𝓝 c)) :
    Tendsto (fun x => (C x).g) l (𝓝 c.g) :=
  (continuous_g.tendsto _).comp h

protected lemma Extensions.Filter.Tendsto.eventually_good (h : Tendsto C l (𝓝 c)) (hc : c.Good) :
    ∀ᶠ x in l, (C x).Good := h.eventually hc.eventually

protected lemma Extensions.Filter.Tendsto.eventually_bad (h : Tendsto C l (𝓝 c)) (hc : ¬ c.Good) :
    ∀ᶠ x in l, C x = c := h ((isOpen_bad hc).mem_nhds rfl)

protected lemma Extensions.Filter.Tendsto.eventually_time_const (h : Tendsto C l (𝓝 c)) (hv : c.time v) :
    ∀ᶠ x in l, (C x).time v := h ((isOpen_time_const v).mem_nhds hv)

private lemma eventually_time_aux (hc : c.Good) (hg : Tendsto (fun x => (C x).g) l (𝓝 c.g))
    (hG : ∀ᶠ x in l, (C x).Good) (hu : c.time u) (ht : ∀ᶠ x in l, (C x).time u)
    (hw : Tendsto w l (𝓝 v)) (hv : c.time v) : ∀ᶠ x in l, (C x).time (w x) := by
  filter_upwards [hG, ht, (hg.bil hw hw).eventually_lt tendsto_const_nhds (hc.neg hv),
    (hg.bil tendsto_const_nhds hw).eventually_lt tendsto_const_nhds (hc.bil_time hu hv)]
    with x h h' h₁ h₂
  exact (h.time_iff h').mpr ⟨h₁, h₂⟩

open Cone.Extensions

protected lemma Extensions.Filter.Tendsto.eventually_time (h : Tendsto C l (𝓝 c))
    (hw : Tendsto w l (𝓝 v)) (hc : c.Good) (hv : c.time v) :
    ∀ᶠ x in l, (C x).time (w x) :=
  eventually_time_aux hc h.cone_g (h.eventually_good hc) hv (h.eventually_time_const hv) hw hv

lemma isOpen_time : IsOpen {z : Cone n × V n | z.1.Good ∧ z.1.time z.2} := by
  refine isOpen_iff_mem_nhds.mpr fun ⟨c, v⟩ ⟨hc, hv⟩ => ?_
  have h := continuous_fst.tendsto (c, v)
  exact (h.eventually_good hc).and (h.eventually_time (continuous_snd.tendsto _) hc hv)

lemma Good.tendsto_iff (hc : c.Good) (hu : c.time u) :
    Tendsto C l (𝓝 c) ↔ Tendsto (fun x => (C x).g) l (𝓝 c.g) ∧
      (∀ᶠ x in l, (C x).Good) ∧ (∀ᶠ x in l, (C x).time u) := by
  refine ⟨fun h => ⟨h.cone_g, h.eventually_good hc, h.eventually_time_const hu⟩,
    fun ⟨hg, hG, ht⟩ => ?_⟩
  rw [show 𝓝 c = _ from nhds_generateFrom, tendsto_iInf]
  refine fun s => tendsto_iInf.mpr fun hs => tendsto_principal.mpr ?_
  rcases hs with ⟨hm, ⟨s, h, rfl⟩ | ⟨v, rfl⟩ | rfl | ⟨d, hd, rfl⟩⟩
  · exact hg (h.mem_nhds hm)
  · exact eventually_time_aux hc hg hG hu ht tendsto_const_nhds hm
  · exact hG
  · change c = d at hm
    exact (hd (hm ▸ hc)).elim

lemma causal_of_tendsto [l.NeBot] (h : Tendsto C l (𝓝 c)) (hw : Tendsto w l (𝓝 v))
    (he : ∀ᶠ x in l, (C x).causal (w x)) : c.causal v := by
  refine ⟨le_of_tendsto (h.cone_g.bil hw hw) (he.mono fun _ hx => hx.1), fun u hu =>
    le_of_tendsto (h.cone_g.bil tendsto_const_nhds hw) ?_⟩
  filter_upwards [he, h.eventually_time_const hu] with _ h h'
  exact h.2 u h'

lemma isClosed_causal : IsClosed {z : Cone n × V n | z.1.causal z.2} := by
  refine isClosed_iff_forall_filter.mpr fun z l _ h hl => ?_
  have he := tendsto_id'.mpr hl
  exact causal_of_tendsto he.fst_nhds he.snd_nhds (le_principal_iff.mp h)

private lemma unique [l.NeBot] (hc : Tendsto C l (𝓝 c)) (hd : Tendsto C l (𝓝 d)) : c = d := by
  have hiff : c.Good ↔ d.Good :=
    ⟨fun h => isClosed_good.mem_of_tendsto hd (hc.eventually_good h),
     fun h => isClosed_good.mem_of_tendsto hc (hd.eventually_good h)⟩
  by_cases h : c.Good
  · obtain ⟨u, hu⟩ := h.exists_time
    have hg := tendsto_nhds_unique hc.cone_g hd.cone_g
    have he : d.causal u := by
      apply causal_of_tendsto hd tendsto_const_nhds
      filter_upwards [hc.eventually_good h, hc.eventually_time_const hu] with x hx hx'
      exact hx.causal_of_time hx'
    exact h.eq_of_time (hiff.mp h) hg hu ((hiff.mp h).time_of_causal he (hg ▸ h.neg hu))
  · obtain ⟨x, hx, hx'⟩ := ((hc.eventually_bad h).and (hd.eventually_bad (mt hiff.mpr h))).exists
    exact hx.symm.trans hx'

instance : T2Space (Cone n) := by
  refine t2Space_iff_disjoint_nhds.mpr fun c d h l hc hd => ?_
  by_contra hn
  have : l.NeBot := ⟨fun he => hn he.le⟩
  exact h (unique (tendsto_id'.mpr hc) (tendsto_id'.mpr hd))

lemma mono_of_tendsto [l.NeBot] (h : Tendsto C l (𝓝 c)) (hw : Tendsto w l (𝓝 p))
    (he : ∀ᶠ x in l, (C x).mono (w x)) : c.mono p := by
  by_cases hc : c.Good
  · refine hc.mono_iff_forall_time.mpr fun u hu => ge_of_tendsto (hw.dotProduct tendsto_const_nhds) ?_
    filter_upwards [h.eventually_good hc, h.eventually_time_const hu, he] with _ hg ht hm
    exact hm _ (hg.causal_of_time ht)
  · refine fun u hu => ge_of_tendsto (hw.dotProduct tendsto_const_nhds) ?_
    filter_upwards [h.eventually_bad hc, he] with _ he hm
    exact hm _ (he.symm ▸ hu)

lemma isClosed_mono : IsClosed {z : Cone n × V n | z.1.mono z.2} := by
  refine isClosed_iff_forall_filter.mpr fun z l _ h hl => ?_
  have he := tendsto_id'.mpr hl
  exact mono_of_tendsto he.fst_nhds he.snd_nhds (le_principal_iff.mp h)

lemma isClosed_causal_set (c : Cone n) : IsClosed {v | c.causal v} :=
  isClosed_causal.preimage (continuous_const.prodMk continuous_id')

lemma isClosed_mono_set (c : Cone n) : IsClosed {p | c.mono p} :=
  isClosed_mono.preimage (continuous_const.prodMk continuous_id')

lemma eventually_forall_causal_unit {P : X → V n → Prop} (h : Tendsto C l (𝓝 c))
    (hp : ∀ v, c.causal v → ‖v‖ = 1 → ∀ᶠ z in l ×ˢ 𝓝 v, P z.1 z.2) :
    ∀ᶠ x in l, ∀ v, (C x).causal v → ‖v‖ = 1 → P x v := by
  have : ∀ᶠ x in l, ∀ v, ‖v‖ = 1 → (C x).causal v → P x v := by
    refine eventually_forall_unit fun v hv => ?_
    by_cases hc : c.causal v
    · exact (hp v hc hv).mono fun _ hz _ => hz
    · have he : ∀ᶠ z in l ×ˢ 𝓝 v, ¬ (C z.1).causal z.2 :=
        ((h.comp tendsto_fst).prodMk_nhds tendsto_snd) (isClosed_causal.isOpen_compl.mem_nhds hc)
      exact he.mono fun _ hn hc => (hn hc).elim
  exact this.mono fun _ hx v hc hv => hx v hv hc

lemma temporal.eventually_speed (hp : c.temporal p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (c, p), ∀ v, z.1.causal v → ‖v‖ ≤ K * (z.2 ⬝ᵥ v) := by
  suffices ∃ t : ℝ, 0 < t ∧
      ∀ᶠ z in 𝓝 (c, p), ∀ v, z.1.causal v → ‖v‖ = 1 → t ≤ z.2 ⬝ᵥ v by
    obtain ⟨t, ht, he⟩ := this
    refine ⟨_, inv_pos.mpr ht, he.mono fun z hz =>
      norm_le_mul_of_unit (P := z.1.causal) (f := fun v => z.2 ⬝ᵥ v)
        (fun _ hr _ hv => hv.smul hr.le) (fun _ _ _ => dotProduct_smul ..) ht hz⟩
  apply exists_threshold
  have h₂ : Tendsto Prod.snd (𝓝 (0 : ℝ) ×ˢ 𝓝 (c, p)) (𝓝 (c, p)) := tendsto_snd
  refine eventually_forall_causal_unit h₂.fst_nhds fun v hc hv => ?_
  have ht : Tendsto (fun z => z.1.2.2 ⬝ᵥ z.2)
      ((𝓝 (0 : ℝ) ×ˢ 𝓝 (c, p)) ×ˢ 𝓝 v) (𝓝 (p ⬝ᵥ v)) :=
    (h₂.snd_nhds.comp tendsto_fst).dotProduct tendsto_snd
  exact ((tendsto_fst.comp tendsto_fst).eventually_lt ht
    (hp v hc (ne_zero_of_norm_one hv))).mono fun _ hz => hz.le

lemma temporal_iff_speed : c.temporal p ↔
    ∃ K : ℝ, 0 < K ∧ ∀ v, c.causal v → ‖v‖ ≤ K * (p ⬝ᵥ v) := by
  constructor
  · intro hp
    obtain ⟨K, hK, he⟩ := hp.eventually_speed
    exact ⟨K, hK, he.self_of_nhds⟩
  · rintro ⟨K, hK, h⟩ v hv hv0
    exact pos_of_mul_pos_right ((norm_pos_iff.mpr hv0).trans_le (h v hv)) hK.le

lemma temporal.eventually (hp : c.temporal p) : ∀ᶠ z in 𝓝 (c, p), z.1.temporal z.2 := by
  obtain ⟨K, hK, he⟩ := hp.eventually_speed
  exact he.mono fun _ hz => temporal_iff_speed.mpr ⟨K, hK, hz⟩

lemma isOpen_temporal : IsOpen {z : Cone n × V n | z.1.temporal z.2} :=
  isOpen_iff_mem_nhds.mpr fun _ h => temporal.eventually h

lemma isOpen_temporal_set (c : Cone n) : IsOpen {p | c.temporal p} :=
  isOpen_temporal.preimage (continuous_const.prodMk continuous_id')

protected lemma Extensions.Filter.Tendsto.eventually_temporal (h : Tendsto C l (𝓝 c))
    (hw : Tendsto w l (𝓝 p)) (hp : c.temporal p) :
    ∀ᶠ x in l, (C x).temporal (w x) :=
  (h.prodMk_nhds hw).eventually hp.eventually

protected lemma Extensions.Filter.Tendsto.cone_reverse (h : Tendsto C l (𝓝 c)) :
    Tendsto (fun x => (C x).reverse) l (𝓝 c.reverse) := by
  by_cases hc : c.Good
  · obtain ⟨u, hu⟩ := hc.reverse.exists_time
    exact (hc.reverse.tendsto_iff hu).mpr
      ⟨h.cone_g, (h.eventually_good hc).mono fun _ hx => hx.reverse,
        h.eventually_time_const (show c.time (-u) from hu)⟩
  exact tendsto_const_nhds.congr' ((h.eventually_bad hc).mono fun _ hx => congrArg reverse hx.symm)

lemma continuous_reverse : Continuous (reverse : Cone n → _) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.cone_reverse

protected lemma Extensions.Filter.Tendsto.cone_scale {f : X → ℝ} {r : ℝ}
    (h : Tendsto C l (𝓝 c)) (hf : Tendsto f l (𝓝 r)) (hc : c.Good) (hr : 0 < r) :
    Tendsto (fun x => (C x).scale (f x)) l (𝓝 (c.scale r)) := by
  obtain ⟨u, hu⟩ := hc.exists_time
  refine ((hc.scale hr).tendsto_iff hu).mpr
    ⟨hf.smul h.cone_g, ?_, h.eventually_time_const hu⟩
  filter_upwards [h.eventually_good hc, hf.eventually (lt_mem_nhds hr)] with _ h hr
  exact h.scale hr

protected lemma Extensions.Filter.Tendsto.cone_pull_of_lorentz {A : X → Mat n m} {a : Mat n m}
    (h : Tendsto C l (𝓝 c)) (hA : Tendsto A l (𝓝 a)) (hc : c.Good)
    (ha : Lorentz (SmoothBranching.pull c.g a)) :
    Tendsto (fun x => (C x).pull (A x)) l (𝓝 (c.pull a)) := by
  obtain ⟨u, hu⟩ := (hc.pull_of_lorentz ha).exists_time
  have ht := h.cone_g.pull hA
  refine ((hc.pull_of_lorentz ha).tendsto_iff hu).mpr ⟨ht, ?_, ?_⟩
  · have he := h.eventually_good hc
    have he' := ht.eventually_lorentz ha (he.mono fun _ hx => hx.isSymm.pull _)
    exact (he.and he').mono fun _ hx => hx.1.pull_of_lorentz hx.2
  · exact h.eventually_time (hA.matrix_mulVec (tendsto_const_nhds (x := u))) hc hu

protected lemma Extensions.Filter.Tendsto.cone_pull {A : X → Mat n n} {a : Mat n n}
    (h : Tendsto C l (𝓝 c)) (hA : Tendsto A l (𝓝 a)) (hc : c.Good) (ha : a.det ≠ 0) :
    Tendsto (fun x => (C x).pull (A x)) l (𝓝 (c.pull a)) :=
  h.cone_pull_of_lorentz hA hc (hc.toLorentz.pull ha)

variable {G : X → Mat n n} {a : Mat n n}

protected lemma Extensions.Filter.Tendsto.cone_ofTime (h : Tendsto G l (𝓝 a))
    (hw : Tendsto w l (𝓝 v)) (ha : Lorentz a) (hv : bil a v v < 0)
    (hs : ∀ᶠ x in l, (G x).IsSymm) :
    Tendsto (fun x => ofTime (G x) (w x)) l (𝓝 (ofTime a v)) := by
  refine ((ha.good_ofTime hv).tendsto_iff (ofTime_self hv)).mpr ⟨h, ?_, ?_⟩
  · filter_upwards [h.eventually_lorentz ha hs, (h.bil hw hw).eventually_lt tendsto_const_nhds hv]
      with _ hg hv
    exact hg.good_ofTime hv
  · exact ((h.bil tendsto_const_nhds tendsto_const_nhds).eventually_lt tendsto_const_nhds hv).and
      ((h.bil hw tendsto_const_nhds).eventually_lt tendsto_const_nhds hv)

protected lemma Extensions.Filter.Tendsto.cone_ofTemporal (h : Tendsto G l (𝓝 a))
    (hw : Tendsto w l (𝓝 p)) (ha : Lorentz a) (hp : bil a⁻¹ p p < 0)
    (hs : ∀ᶠ x in l, (G x).IsSymm) :
    Tendsto (fun x => ofTemporal (G x) (w x)) l (𝓝 (ofTemporal a p)) := by
  obtain ⟨u, hu⟩ := (ha.good_ofTemporal hp).exists_time
  refine ((ha.good_ofTemporal hp).tendsto_iff hu).mpr ⟨h, ?_, ?_⟩
  · filter_upwards [h.eventually_lorentz ha hs,
      ((h.matrix_inv ha.det_ne).bil hw hw).eventually_lt tendsto_const_nhds hp] with _ hg hp
    exact hg.good_ofTemporal hp
  · exact ((h.bil tendsto_const_nhds tendsto_const_nhds).eventually_lt tendsto_const_nhds hu.1).and
      (tendsto_const_nhds.eventually_lt (hw.dotProduct tendsto_const_nhds) hu.2)

protected lemma Extensions.Filter.Tendsto.cone_eventually_eq {D : X → Cone n}
    (h : Tendsto C l (𝓝 c)) (h' : Tendsto D l (𝓝 c))
    (he : ∀ᶠ x in l, (C x).g = (D x).g) : C =ᶠ[l] D := by
  by_cases hc : c.Good
  · obtain ⟨u, hu⟩ := hc.exists_time
    filter_upwards [h.eventually_good hc, h'.eventually_good hc, he, h.eventually_time_const hu,
      h'.eventually_time_const hu] with _ h h' he hu hu'
    exact h.eq_of_time h' he hu hu'
  · filter_upwards [h.eventually_bad hc, h'.eventually_bad hc] with _ h h'
    exact h.trans h'.symm

lemma temporal.isCompact_le (hp : c.temporal p) (r : ℝ) :
    IsCompact {v | c.causal v ∧ p ⬝ᵥ v ≤ r} := by
  obtain ⟨K, hK, h⟩ := temporal_iff_speed.mp hp
  refine (isCompact_closedBall 0 (K * r)).of_isClosed_subset
    ((isClosed_causal_set c).inter
      (isClosed_le (continuous_const.dotProduct continuous_id') continuous_const)) ?_
  exact fun v hv => mem_closedBall_zero_iff.mpr
    ((h v hv.1).trans (mul_le_mul_of_nonneg_left hv.2 hK.le))

lemma temporal.isCompact_eq (hp : c.temporal p) (r : ℝ) :
    IsCompact {v | c.causal v ∧ p ⬝ᵥ v = r} :=
  (hp.isCompact_le r).of_isClosed_subset
    ((isClosed_causal_set c).inter
      (isClosed_eq (continuous_const.dotProduct continuous_id') continuous_const))
    (fun _ hv => ⟨hv.1, hv.2.le⟩)

private lemma cone_closure {T K : V n → Prop} (ho : IsOpen {v | T v})
    (hc : IsClosed {v | K v}) (hs : ∀ v, T v → K v) (hne : ∃ v, T v)
    (h : ∀ u, T u → ∀ v, K v → ∀ r : ℝ, 0 < r → T (v + r • u)) :
    closure {v | T v} = {v | K v} ∧ interior {v | K v} = {v | T v} := by
  obtain ⟨u, hu⟩ := hne
  have h0 : Tendsto (fun r : ℝ => r • u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul, id_eq] using
      ((tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := u)))
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  constructor
  · refine Subset.antisymm (closure_minimal (fun v => hs v) hc) fun v hv => ?_
    have ht : Tendsto (fun r : ℝ => v + r • u) (𝓝[>] 0) (𝓝 v) := by
      simpa only [add_zero] using h0.const_add v
    exact isClosed_closure.mem_of_tendsto ht
      (hp.mono fun r hr => subset_closure (h u hu v hv r hr))
  · refine Subset.antisymm (fun v hv => ?_) (interior_maximal (fun v => hs v) ho)
    have ht : Tendsto (fun r : ℝ => v - r • u) (𝓝[>] 0) (𝓝 v) := by
      simpa only [sub_zero] using h0.const_sub v
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), K (v - r • u) := ht (mem_interior_iff_mem_nhds.mp hv)
    obtain ⟨r, hr, hv⟩ := (hp.and he).exists
    show T v
    simpa only [sub_add_cancel] using h u hu (v - r • u) hv r hr

private lemma Good.time_closure_aux (h : c.Good) :
    closure {v | c.time v} = {v | c.causal v} ∧
    interior {v | c.causal v} = {v | c.time v} :=
  cone_closure h.isOpen_time (isClosed_causal_set c) (fun _ => h.causal_of_time) h.exists_time
    (fun _ hu _ hv _ hr => h.causal_add_time hv (h.time_smul hr hu))

private lemma Good.temporal_closure_aux (h : c.Good) :
    closure {v | c.temporal v} = {v | c.mono v} ∧
    interior {v | c.mono v} = {v | c.temporal v} :=
  cone_closure (isOpen_temporal_set c) (isClosed_mono_set c) (fun _ => temporal.mono)
    h.exists_temporal (fun _ hu _ hv _ hr => hv.add_temporal (hu.smul hr))

lemma Good.closure_time (h : c.Good) : closure {v | c.time v} = {v | c.causal v} :=
  h.time_closure_aux.1

lemma Good.interior_causal (h : c.Good) : interior {v | c.causal v} = {v | c.time v} :=
  h.time_closure_aux.2

lemma Good.closure_temporal (h : c.Good) : closure {v | c.temporal v} = {v | c.mono v} :=
  h.temporal_closure_aux.1

lemma Good.interior_mono (h : c.Good) : interior {v | c.mono v} = {v | c.temporal v} :=
  h.temporal_closure_aux.2

variable [TopologicalSpace X] {s : Set X} {x : X}

protected lemma Extensions.ContinuousWithinAt.cone_g (h : ContinuousWithinAt C s x) :
    ContinuousWithinAt (fun x => (C x).g) s x :=
  Filter.Tendsto.cone_g h

protected lemma Extensions.ContinuousAt.cone_g (h : ContinuousAt C x) :
    ContinuousAt (fun x => (C x).g) x :=
  Filter.Tendsto.cone_g h

protected lemma Extensions.ContinuousOn.cone_g (h : ContinuousOn C s) :
    ContinuousOn (fun x => (C x).g) s :=
  fun x hx => (h x hx).cone_g

protected lemma Extensions.Continuous.cone_g (h : Continuous C) :
    Continuous (fun x => (C x).g) :=
  continuous_g.comp h

protected lemma Extensions.ContinuousWithinAt.cone_reverse (h : ContinuousWithinAt C s x) :
    ContinuousWithinAt (fun x => (C x).reverse) s x :=
  Filter.Tendsto.cone_reverse h

protected lemma Extensions.ContinuousAt.cone_reverse (h : ContinuousAt C x) :
    ContinuousAt (fun x => (C x).reverse) x :=
  Filter.Tendsto.cone_reverse h

protected lemma Extensions.ContinuousOn.cone_reverse (h : ContinuousOn C s) :
    ContinuousOn (fun x => (C x).reverse) s :=
  fun x hx => (h x hx).cone_reverse

protected lemma Extensions.Continuous.cone_reverse (h : Continuous C) :
    Continuous (fun x => (C x).reverse) :=
  continuous_reverse.comp h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
