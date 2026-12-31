module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.MeasureTheory.Integral.Prod
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Sensor arithmetic

Lemmas on Ha feedback windows, footprints and the sample integral. In particular,
`Listens` describes time domains containing all sample windows needed to determine
the feedback on the domain.

Also some operations on the cable data (`Setup`, `Scene`, allocator cells) independent
of the choice of evolution equations. See `Basic` and `Cable` for conventions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching

open _root_.Filter _root_.Set MeasureTheory
open scoped Topology _root_.ContDiff ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {span pad t : ℝ} {n : ℤ}

/-! ## Slab arithmetic -/

def Listens (span : ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, span/2 < t - slabNo span t * span → first span (slabNo span t) ⊆ T

theorem slabNo_eq_iff (h : 0 < span) :
    slabNo span t = n ↔ t ∈ Ico (n * span) (n * span + span) := by
  rw [slabNo, Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff₀ h, add_mul, one_mul]
  rfl

theorem slabNo_le (h : 0 < span) (t : ℝ) : (slabNo span t : ℝ) * span ≤ t :=
  ((slabNo_eq_iff h).mp rfl).1

theorem lt_slabNo_add (h : 0 < span) (t : ℝ) : t < slabNo span t * span + span :=
  ((slabNo_eq_iff h).mp rfl).2

theorem slabNo_add (h : 0 < span) (t : ℝ) (n : ℤ) :
    slabNo span (t + n * span) = slabNo span t + n := by
  rw [slabNo, add_div, mul_div_cancel_right₀ _ h.ne', Int.floor_add_intCast]
  rfl

theorem slabNo_first (h : 0 < span) (ht : t ∈ first span n) :
    slabNo span t = n :=
  (slabNo_eq_iff h).mpr ⟨ht.1, ht.2.trans_lt (by rarith [h])⟩

theorem preimage_add_first (m : ℤ) :
    (· + m * span) ⁻¹' first span (n + m) = first span n := by
  rw [first, Int.cast_add, preimage_add_const_Icc, add_mul, add_sub_cancel_right,
    add_right_comm, add_sub_cancel_right, first]

theorem eventually_slabNo (h : 0 < span) (ht : slabNo span t * span < t) :
    ∀ᶠ r in 𝓝 t, slabNo span r = slabNo span t := by
  filter_upwards [Ioo_mem_nhds ht (lt_slabNo_add h t)]
  exact fun _ hr => (slabNo_eq_iff h).mpr ⟨hr.1.le, hr.2⟩

theorem Listens.univ : Listens span Set.univ := fun _ _ _ => subset_univ _

theorem Listens.inter {T T' : Set ℝ} (h : Listens span T) (h' : Listens span T') :
    Listens span (T ∩ T') :=
  fun _ ht hn => subset_inter (h _ ht.1 hn) (h' _ ht.2 hn)

theorem Listens.Iic (b : ℝ) : Listens span (Set.Iic b) :=
  fun _ ht hn _ hx => le_trans (hx.2.trans (by rarith [hn])) ht

theorem Listens.Ici (h : 0 < span) (m : ℤ) : Listens span (Set.Ici (m * span)) :=
  fun _ ht _ _ hx =>
    le_trans (mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr (Int.le_floor.mpr ((le_div_iff₀ h).mpr ht))) h.le) hx.1

theorem Listens.Icc (h : 0 < span) (m : ℤ) (b : ℝ) :
    Listens span (Set.Icc (m * span) b) :=
  (Listens.Ici h m).inter (Listens.Iic b)

theorem Listens.Icc_zero (h : 0 < span) (b : ℝ) : Listens span (Set.Icc 0 b) := by
  simpa only [Int.cast_zero, zero_mul] using Listens.Icc h 0 b

/-- The periodic closed gate of relative times `[a,b]`, interior to the slab. -/
theorem isClosed_gate (h : 0 < span) {a b : ℝ} (ha : 0 < a) (hb : b < span) :
    IsClosed {t | t - slabNo span t * span ∈ Icc a b} := by
  refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr ?_)
  intro t ht
  change t - slabNo span t * span ∈ (Icc a b)ᶜ at ht
  have hc : IsOpen {r : ℝ | r - slabNo span t * span ∈ (Icc a b)ᶜ} :=
    isClosed_Icc.isOpen_compl.preimage (continuous_id'.sub continuous_const)
  obtain ⟨δ,hδ,hb'⟩ := Metric.isOpen_iff.mp hc t ht
  refine ⟨min δ (min a (span - b)), lt_min hδ (lt_min ha (sub_pos.mpr hb)), ?_⟩
  intro r hr hr'
  obtain ⟨h₁,h₂,h₃⟩ := show dist r t < δ ∧ dist r t < a ∧ dist r t < span - b
    by rwa [← lt_min_iff, ← lt_min_iff]
  rw [Real.dist_eq, abs_lt] at h₂ h₃
  have e : slabNo span t = slabNo span r := (slabNo_eq_iff h).mpr
    ⟨by rarith [hr'.1,h₂.2], by rarith [hr'.2,h₃.1]⟩
  apply hb' h₁
  rw [e]
  exact hr'

section
variable {E : Type*} [Zero E] {v : Ground E} {z : V 4}

theorem Early.mono (hv : Early span pad v) {p : ℝ} (h : p ≤ pad) : Early span p v :=
  fun t x hn => let ht := hv t x hn; ⟨h.trans ht.1,
    ht.2.trans (sub_le_sub_left h _)⟩

theorem Early.zero : Early span pad (0 : Ground E) :=
  fun _ _ hn => False.elim (hn rfl)

theorem Early.isClosed_gate (h : 0 < span) (hp : 0 < pad) :
    IsClosed {t | t - slabNo span t * span ∈ Icc pad (span/2 - pad)} :=
  Ha.isClosed_gate h (by rarith [h,hp]) (by rarith [h,hp])

theorem Early.tsupport (hv : Early span pad v) (h : 0 < span) (hp : 0 < pad)
    (hz : z ∈ _root_.tsupport v.uncurry) :
    z 0 - slabNo span (z 0) * span ∈ Icc pad (span/2 - pad) :=
  (closure_minimal (s := Function.support v.uncurry) (fun _ hx => hv _ _ hx)
    ((Early.isClosed_gate h hp).preimage
      (show Continuous (fun z : V 4 => z 0) from continuous_apply 0) :) hz :)

theorem Late.mono (hv : Late span pad v) {p : ℝ} (h : p ≤ pad) : Late span p v :=
  fun t x hn => let ht := hv t x hn; ⟨(add_le_add_right h _).trans ht.1,
    ht.2.trans (sub_le_sub_left h _)⟩

theorem Late.zero : Late span pad (0 : Ground E) :=
  fun _ _ hn => False.elim (hn rfl)

theorem Late.isClosed_gate (h : 0 < span) (hp : 0 < pad) :
    IsClosed {t | t - slabNo span t * span ∈ Icc (span/2 + pad) (span - pad)} :=
  Ha.isClosed_gate h (by rarith [h,hp]) (by rarith [h,hp])

theorem Late.tsupport (hv : Late span pad v) (h : 0 < span) (hp : 0 < pad)
    (hz : z ∈ _root_.tsupport v.uncurry) :
    z 0 - slabNo span (z 0) * span ∈ Icc (span/2 + pad) (span - pad) :=
  (closure_minimal (s := Function.support v.uncurry) (fun _ hx => hv _ _ hx)
    ((Late.isClosed_gate h hp).preimage
      (show Continuous (fun z : V 4 => z 0) from continuous_apply 0) :) hz :)

theorem Late.lt (hv : Late span pad v) (hp : 0 < pad) {x : V 3} (hn : v t x ≠ 0) :
    span/2 < t - slabNo span t * span :=
  (lt_add_of_pos_right _ hp).trans_le (hv _ _ hn).1

theorem Late.first (hv : Late span pad v) (hp : 0 < pad)
    {T : Set ℝ} (hT : Listens span T) (ht : t ∈ T) {x : V 3} (hn : v t x ≠ 0) :
    Ha.first span (slabNo span t) ⊆ T :=
  hT _ ht (hv.lt hp hn)

theorem Late.eventually_zero (hv : Late span pad v) (h : 0 < span) (hp : 0 < pad)
    (ht : t - slabNo span t * span ≤ span/2) :
    ∀ᶠ r in 𝓝 t, v r = 0 := by
  have hn : t - slabNo span t * span ∉ Icc (span/2 + pad) (span - pad) :=
    fun ht' => (lt_add_of_pos_right _ hp).not_ge (ht'.1.trans ht)
  filter_upwards [(Late.isClosed_gate h hp).isOpen_compl.mem_nhds hn]
  exact fun _ hr => funext fun _ => not_not.mp fun hv' => hr (hv _ _ hv')

theorem Late.eventually_zero_of_first (hv : Late span pad v) (h : 0 < span) (hp : 0 < pad)
    (ht : t ∈ Ha.first span n) :
    ∀ᶠ r in 𝓝 t, v r = 0 :=
  hv.eventually_zero h hp (by rw [slabNo_first h ht]; rarith [ht.2])

end

/-! ## The sample window -/

theorem isCompact_cube : IsCompact cube := isCompact_closedBall ..

theorem volume_cube : volume cube = 1 := by
  rw [cube, volume_pi_closedBall _ (by rarith)]
  simp [Real.volume_closedBall]

def window (span : ℝ) (n : ℤ) : Set (V 4) :=
  {z | z 0 ∈ first span n ∧ sp z ∈ cube}

theorem tx_mem_window {x : V 3} :
    tx t x ∈ window span n ↔ t ∈ first span n ∧ x ∈ cube := by
  rw [window, mem_ofPred_eq, tx_zero, sp_tx]

theorem isCompact_window : IsCompact (window span n) := by
  have hs : (fun p => tx p.1 p.2) '' (first span n ×ˢ cube) = window span n :=
    Subset.antisymm (image_subset_iff.mpr fun _ hp => tx_mem_window.mpr hp)
      (fun z hz => ⟨(z 0, sp z), hz, tx_sp z⟩)
  rw [← hs]
  exact (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd)

def sampleCont (span : ℝ) (n : ℤ) (f : Ground ℝ) : Prop :=
  ContinuousOn f.uncurry (window span n)

section
variable {f g : Ground ℝ}

theorem sampleCont.add (hf : sampleCont span n f) (hg : sampleCont span n g) :
    sampleCont span n (f + g) := ContinuousOn.add hf hg

theorem sampleCont.sub (hf : sampleCont span n f) (hg : sampleCont span n g) :
    sampleCont span n (f - g) := ContinuousOn.sub hf hg

theorem sampleCont.smul (hf : sampleCont span n f) (a : ℝ) :
    sampleCont span n (a • f) := ContinuousOn.const_smul hf a

theorem sampleCont.integrable (hf : sampleCont span n f) :
    IntegrableOn (Function.uncurry f) (first span n ×ˢ cube) (volume.prod volume) := by
  have e : Function.uncurry f = f.uncurry ∘ (fun p => tx p.1 p.2) :=
    funext fun _ => (f.uncurry_tx ..).symm
  rw [e]
  exact (ContinuousOn.comp hf (continuous_fst.tx continuous_snd).continuousOn
    (fun _ hp => tx_mem_window.mpr hp)).integrableOn_compact
    (isCompact_Icc.prod isCompact_cube)

theorem sample_prod (hf : sampleCont span n f) :
    sample span n f = ∫ p in first span n ×ˢ cube, f p.1 p.2 ∂volume.prod volume :=
  (setIntegral_prod _ hf.integrable).symm

theorem sample_add (hf : sampleCont span n f) (hg : sampleCont span n g) :
    sample span n (f + g) = sample span n f + sample span n g := by
  rw [sample_prod (hf.add hg), sample_prod hf, sample_prod hg]
  exact integral_add hf.integrable hg.integrable

theorem sample_sub (hf : sampleCont span n f) (hg : sampleCont span n g) :
    sample span n (f - g) = sample span n f - sample span n g := by
  rw [sample_prod (hf.sub hg), sample_prod hf, sample_prod hg]
  exact integral_sub hf.integrable hg.integrable

theorem sample_smul (a : ℝ) (f : Ground ℝ) :
    sample span n (a • f) = a • sample span n f := by
  simp only [sample, Pi.smul_apply, integral_smul]

theorem sample_zero : sample span n 0 = 0 := by simp [sample]

theorem sample_congr (he : ∀ t ∈ first span n, ∀ x ∈ cube, f t x = g t x) :
    sample span n f = sample span n g :=
  setIntegral_congr_fun measurableSet_Icc fun t ht =>
    setIntegral_congr_fun isCompact_cube.measurableSet (he t ht)

theorem sample_bound (h : 0 < span) {C : ℝ}
    (he : ∀ t ∈ first span n, ∀ x ∈ cube, ‖f t x‖ ≤ C) :
    ‖sample span n f‖ ≤ C * (span/2) := by
  have hx : volume.real cube = 1 := by rw [measureReal_def, volume_cube, ENNReal.toReal_one]
  have ht : volume.real (first span n) = span/2 := by
    rw [first, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left (by rarith [h])]
  rw [← ht]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t ht'
  simpa only [hx, mul_one] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_cube.measure_lt_top (he t ht')

theorem sample_shift (m : ℤ) (f : Ground ℝ) :
    sample span (n + m) f = sample span n (fun t => f (t + m * span)) := by
  rw [sample, ← (measurePreserving_add_right volume ((m : ℝ) * span)).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding, preimage_add_first]
  rfl
end

/-! ## Footprints -/

section
variable {E : Type*} [Zero E] {f : Ground E} {z : V 4} {x : V 3}

theorem isClosed_footprint : IsClosed (footprint f) :=
  (isClosed_tsupport _).inter (isCompact_cube.isClosed.preimage continuous_sp)

theorem footprint_zero : footprint (0 : Ground E) = ∅ := by
  change tsupport (0 : V 4 → E) ∩ _ = _
  rw [tsupport_zero, empty_inter]

theorem mem_footprint (hz : sp z ∈ cube) (hn : f.uncurry z ≠ 0) :
    z ∈ footprint f :=
  ⟨subset_tsupport _ hn, hz⟩

theorem tx_mem_footprint (hx : x ∈ cube) (hn : f t x ≠ 0) :
    tx t x ∈ footprint f := by
  apply mem_footprint
  · rwa [sp_tx]
  · rwa [Ground.uncurry_tx]

theorem eventually_zero_of_notMem_footprint (hz : sp z ∈ cube)
    (h : z ∉ footprint f) : f.uncurry =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hz' => h ⟨hz', hz⟩)

end

section
variable {I : Type*} [Fintype I] {v u : Ground (I → ℝ)}

theorem sampleCont_dot (hv : Continuous v.uncurry)
    (hu : ∀ z ∈ window span n, z ∈ footprint v → ContinuousAt u.uncurry z) :
    sampleCont span n (fun t x => v t x ⬝ᵥ u t x) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun p => v.uncurry p ⬝ᵥ u.uncurry p) z
  by_cases hs : z ∈ footprint v
  · exact (show Continuous (fun p : (I → ℝ) × (I → ℝ) => p.1 ⬝ᵥ p.2)
      from continuous_fst.dotProduct continuous_snd).continuousAt.comp
      (hv.continuousAt.prodMk (hu z hz hs))
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [eventually_zero_of_notMem_footprint hz.2 hs] with p hp
  rw [hp, Pi.zero_apply, zero_dotProduct]

variable {u' : Ground (I → ℝ)}

theorem sample_dot_congr
    (he : ∀ z ∈ window span n, z ∈ footprint v → u.uncurry z = u'.uncurry z) :
    sample span n (fun t x => v t x ⬝ᵥ u t x) =
    sample span n (fun t x => v t x ⬝ᵥ u' t x) := by
  apply sample_congr
  intro t ht x hx
  by_cases hv : v t x = 0
  · rw [hv, zero_dotProduct, zero_dotProduct]
  rw [← Ground.uncurry_tx u, ← Ground.uncurry_tx u',
    he (tx t x) (tx_mem_window.mpr ⟨ht,hx⟩) (tx_mem_footprint hx hv)]
end

/-! ## Cable operations -/

variable {P : ℝ} {k j : ℕ∞} {d : ℕ}

namespace Setup

variable {s : Setup}

theorem Periodic.reps_pos (h : s.Periodic P) : 0 < s.reps P := by
  by_contra! hn
  apply h.pos.ne
  rw [← h.reps, hn.antisymm (Nat.zero_le _), Nat.cast_zero, zero_mul]

theorem Periodic.reps_mul (h : s.Periodic P) (d : ℕ) :
    s.reps (d * P) = d * s.reps P := by
  have e : d * P / s.span = ((d * s.reps P : ℕ) : ℝ) :=
    (div_eq_iff h.span_pos.ne').mpr (by rw [Nat.cast_mul, mul_assoc, h.reps])
  rw [Setup.reps, e, Nat.floor_natCast]

theorem Periodic.repeat (h : s.Periodic P) (hd : 0 < d) : s.Periodic (d * P) where
  span_pos := h.span_pos
  pos := mul_pos (Nat.cast_pos.mpr hd) h.pos
  reps := by rw [h.reps_mul, Nat.cast_mul, mul_assoc, h.reps]
  localS := h.localS.nat_mul _
  recvX i := (h.recvX i).nat_mul _
  sendX i := (h.sendX i).nat_mul _
  recvC i := (h.recvC i).nat_mul _
  sendC i := (h.sendC i).nat_mul _
  recvA i := (h.recvA i).nat_mul _
  sendA i := (h.sendA i).nat_mul _

section
variable {K : Type*} [Zero K] {ξ η : Slots K}

theorem Valid.repeat (h : s.Valid P ξ) (hp : s.Periodic P) (d : ℕ) :
    s.Valid (d * P) ξ :=
  ⟨by rw [hp.reps_mul, Nat.cast_mul]; exact h.1.nat_mul _, h.2⟩

theorem valid_zero : s.Valid P (0 : Slots K) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem valid_tile (ξ : Slots K) : s.Valid P (s.tile P ξ) := by
  constructor
  · intro n
    funext i
    simp [tile]
  · intro n i h
    exact ite_eq_right h.not_gt

theorem mem_cells {n : ℤ} {i : ℕ} :
    (n, i) ∈ s.cells P ↔ (0 ≤ n ∧ n < s.reps P) ∧ i < s.na := by
  exact Finset.mem_product.trans (and_congr Finset.mem_Ico Finset.mem_range)

theorem tile_cell (ξ : Slots K) {n : ℤ} {i : ℕ} (h : (n, i) ∈ s.cells P) :
    s.tile P ξ n i = ξ n i := by
  obtain ⟨⟨h,h'⟩,hi⟩ := mem_cells.mp h
  rw [tile, ite_eq_left hi, Int.emod_eq_of_lt h h']

theorem emod_cell (h : s.Periodic P) {i : ℕ} (hi : i < s.na) (n : ℤ) :
    (n % (s.reps P : ℤ), i) ∈ s.cells P :=
  let hr := Int.natCast_pos.mpr h.reps_pos
  mem_cells.mpr ⟨⟨Int.emod_nonneg n hr.ne', Int.emod_lt_of_pos n hr⟩, hi⟩

theorem Valid.emod (h : s.Valid P ξ) (n : ℤ) :
    ξ (n % (s.reps P : ℤ)) = ξ n := by
  let b : ℤ := s.reps P
  have e : n % b + (n / b) • b = n := by
    rw [smul_eq_mul, mul_comm, Int.emod_add_mul_ediv]
  exact (h.1.zsmul (n / b) _).symm.trans (congrArg ξ e)

theorem Valid.tile (h : s.Valid P ξ) : s.tile P ξ = ξ := by
  funext n i
  rw [Setup.tile, h.emod]
  split
  · rfl
  · exact (h.2 _ _ (le_of_not_gt ‹_›)).symm

theorem Valid.eq_of_cell (h : s.Valid P ξ) (h' : s.Valid P η) (hp : s.Periodic P)
    (he : ∀ n i, (n, i) ∈ s.cells P → ξ n i = η n i) : ξ = η := by
  funext n i
  rcases lt_or_ge i s.na with hi | hi
  · rw [← h.emod n, ← h'.emod n]
    exact he _ _ (emod_cell hp hi n)
  · rw [h.2 _ _ hi, h'.2 _ _ hi]
end

theorem Valid.add {K : Type*} [AddMonoid K] {ξ η : Slots K}
    (h : s.Valid P ξ) (h' : s.Valid P η) : s.Valid P (ξ + η) :=
  ⟨h.1.add h'.1, fun _ _ hi => by rw [Pi.add_apply, Pi.add_apply, h.2 _ _ hi, h'.2 _ _ hi, add_zero]⟩

theorem Valid.sub {K : Type*} [AddGroup K] {ξ η : Slots K}
    (h : s.Valid P ξ) (h' : s.Valid P η) : s.Valid P (ξ - η) :=
  ⟨h.1.sub h'.1, fun _ _ hi => by rw [Pi.sub_apply, Pi.sub_apply, h.2 _ _ hi, h'.2 _ _ hi, sub_self]⟩

theorem Valid.smul {R K : Type*} [Zero K] [SMulZeroClass R K] {ξ : Slots K}
    (h : s.Valid P ξ) (r : R) : s.Valid P (r • ξ) :=
  ⟨fun n => congrArg (r • ·) (h.1 n),
    fun _ _ hi => by rw [Pi.smul_apply, Pi.smul_apply, h.2 _ _ hi, smul_zero]⟩

variable {s' s'' : Setup}

theorem Keys.refl (s : Setup) : s.Keys s := ⟨rfl,rfl,rfl,rfl⟩
theorem Keys.symm (h : s.Keys s') : s'.Keys s :=
  ⟨h.span.symm, h.nx.symm, h.nc.symm, h.na.symm⟩
theorem Keys.trans (h : s.Keys s') (h' : s'.Keys s'') : s.Keys s'' :=
  ⟨h.span.trans h'.span, h.nx.trans h'.nx, h.nc.trans h'.nc, h.na.trans h'.na⟩

theorem Keys.reps (h : s.Keys s') (P : ℝ) : s.reps P = s'.reps P := by
  rw [Setup.reps, Setup.reps, h.span]

theorem Keys.cells (h : s.Keys s') (P : ℝ) : s.cells P = s'.cells P := by
  rw [Setup.cells, Setup.cells, h.reps, h.na]

theorem Keys.valid (h : s.Keys s') {K : Type*} [Zero K] {ξ : Slots K}
    (hv : s.Valid P ξ) : s'.Valid P ξ := by
  rw [Valid, ← h.reps, ← h.na]
  exact hv

end Setup

namespace Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Ground E}

theorem of_le (h : Profile k v) (le : j ≤ k) : Profile j v :=
  ⟨h.cd.of_le (WithTop.coe_le_coe.mpr le), h.per⟩

theorem const (x : E) : Profile k (fun _ _ => x) :=
  ⟨contDiff_const, fun _ _ _ => rfl⟩

theorem zero : Profile k (0 : Ground E) := const 0

end Profile

theorem Paint.Smooth.of_le {p : Paint} (h : p.Smooth k) (le : j ≤ k) : p.Smooth j :=
  ⟨h.dell.of_le le, h.lam.of_le le, h.recv.of_le le, h.send.of_le le⟩

theorem Paint.basic_smooth (r : ℝ) : (Paint.basic r).Smooth k :=
  ⟨Profile.const _, Profile.zero, Profile.zero, Profile.zero⟩

namespace Setup

variable {s : Setup}

theorem Smooth.of_le (h : s.Smooth k) (le : j ≤ k) : s.Smooth j where
  localS := h.localS.of_le le
  recvX i := (h.recvX i).of_le le
  sendX i := (h.sendX i).of_le le
  recvC i := (h.recvC i).of_le le
  sendC i := (h.sendC i).of_le le
  recvA i := (h.recvA i).of_le le
  sendA i := (h.sendA i).of_le le

theorem Timed.mono (h : s.Timed pad) {p : ℝ} (le : p ≤ pad) : s.Timed p where
  recvX i := (h.recvX i).mono le
  sendX i := (h.sendX i).mono le
  recvC i := (h.recvC i).mono le
  sendC i := (h.sendC i).mono le
  recvA i := (h.recvA i).mono le
  sendA i := (h.sendA i).mono le
  zeroX := h.zeroX
  zeroC := h.zeroC
  zeroA := h.zeroA
  scale := h.scale

theorem RightI.of_le (h : s.RightI k P) (le : j ≤ k) : s.RightI j P :=
  { h with smooth := h.smooth.of_le le }

theorem RightI.repeat (h : s.RightI k P) (hd : 0 < d) : s.RightI k (d * P) :=
  { h with periodic := h.periodic.repeat hd }

theorem RightE.of_le (h : s.RightE k P) (le : j ≤ k) : s.RightE j P :=
  { h with smooth := h.smooth.of_le le }

theorem RightE.repeat (h : s.RightE k P) (hd : 0 < d) : s.RightE k (d * P) :=
  { h with periodic := h.periodic.repeat hd }

section
variable {ξ : Slots ℝ}

theorem Periodic.shrink (h : s.Periodic P) : (s.shrink).Periodic P :=
  ⟨h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, valid_zero⟩

theorem Timed.shrink (h : s.Timed pad) : (s.shrink).Timed pad :=
  ⟨h, Early.zero, Late.zero⟩

theorem Smooth.shrink (h : s.Smooth k) : (s.shrink).Smooth k :=
  ⟨h, Paint.basic_smooth _⟩

theorem Periodic.expand (h : s.Periodic P) (hv : s.Valid P ξ) : (s.expand ξ).Periodic P :=
  ⟨h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hv⟩

theorem Timed.expand (h : s.Timed pad) : (s.expand ξ).Timed pad :=
  ⟨h, Early.zero, Late.zero⟩

theorem Smooth.expand (h : s.Smooth k) : (s.expand ξ).Smooth k :=
  ⟨h, Paint.basic_smooth _⟩

end
end Setup

namespace Scene

variable {s : Scene}

theorem Timed.mono (h : s.Timed pad) {p : ℝ} (le : p ≤ pad) : s.Timed p :=
  ⟨h.setup.mono le, h.recv.mono le, h.send.mono le⟩

theorem Smooth.of_le (h : s.Smooth k) (le : j ≤ k) : s.Smooth j :=
  ⟨h.setup.of_le le, h.paint.of_le le⟩

theorem Periodic.repeat (h : s.Periodic P) (hd : 0 < d) : s.Periodic (d * P) where
  setup := h.setup.repeat hd
  dell := h.dell.nat_mul _
  lam := h.lam.nat_mul _
  recv := h.recv.nat_mul _
  send := h.send.nat_mul _
  bias := by rw [h.setup.reps_mul, Nat.cast_mul]; exact h.bias.nat_mul _
  xi := h.xi.repeat h.setup d

/-- Closed supports in the central cube, including scale. -/
def sensors (s : Scene) : Set (V 4) := s.setup.sensors ∪ footprint s.paint.recv

def senders (s : Scene) : Set (V 4) := s.setup.senders ∪ footprint s.paint.send

end Scene

namespace Setup

variable (s : Setup)

theorem sensors_subset : s.sensors ⊆ s.locus :=
  subset_union_left

theorem recvX_subset (i : ℕ) : footprint (s.recvX i) ⊆ s.sensors :=
  fun _ h => mem_iUnion.mpr ⟨i, .inl (.inl h)⟩

theorem recvC_subset (i : ℕ) : footprint (s.recvC i) ⊆ s.sensors :=
  fun _ h => mem_iUnion.mpr ⟨i, .inl (.inr h)⟩

theorem recvA_subset (i : ℕ) : footprint (s.recvA i) ⊆ s.sensors :=
  fun _ h => mem_iUnion.mpr ⟨i, .inr h⟩

theorem shrink_sensors : s.shrink.sensors = s.sensors := by
  change s.sensors ∪ footprint (0 : Ground (EAlg.Ten ℝ)) = _
  rw [footprint_zero, union_empty]

theorem expand_sensors (ξ : Slots ℝ) : (s.expand ξ).sensors = s.sensors :=
  s.shrink_sensors

theorem senders_subset : s.senders ⊆ s.locus :=
  subset_union_right

theorem sendX_subset (i : ℕ) : footprint (s.sendX i) ⊆ s.senders :=
  fun _ h => mem_iUnion.mpr ⟨i, .inl (.inl h)⟩

theorem sendC_subset (i : ℕ) : footprint (s.sendC i) ⊆ s.senders :=
  fun _ h => mem_iUnion.mpr ⟨i, .inl (.inr h)⟩

theorem sendA_subset (i : ℕ) : footprint (s.sendA i) ⊆ s.senders :=
  fun _ h => mem_iUnion.mpr ⟨i, .inr h⟩

theorem shrink_senders : s.shrink.senders = s.senders := by
  change s.senders ∪ footprint (0 : Ground (EAlg.Vec ℝ)) = _
  rw [footprint_zero, union_empty]

theorem expand_senders (ξ : Slots ℝ) : (s.expand ξ).senders = s.senders :=
  s.shrink_senders

end Setup

theorem isClosed_footprints {E : Type*} [Zero E] {v : ℕ → Ground E} (N : ℕ) (h : ∀ i ≥ N, v i = 0) :
    IsClosed (⋃ i, footprint (v i)) := by
  have e : (⋃ i, footprint (v i)) = ⋃ i ∈ range (fun i : Fin N => i.val), footprint (v i) := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      rcases lt_or_ge i N with hi | hi
      · exact fun _ hz => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨⟨i,hi⟩,rfl⟩, hz⟩⟩
      · rw [h i hi, footprint_zero]
        exact empty_subset _
    · exact iUnion_mono fun i => iUnion_subset fun _ => Subset.rfl
  rw [e]
  exact (finite_range _).isClosed_biUnion fun _ _ => isClosed_footprint

namespace Setup

theorem Timed.isClosed_sensors {s : Setup} (h : s.Timed pad) : IsClosed s.sensors := by
  rw [sensors, iUnion_union_distrib, iUnion_union_distrib]
  refine IsClosed.union (IsClosed.union ?_ ?_) ?_
  · exact isClosed_footprints s.nx fun i hi => (h.zeroX i hi).1
  · exact isClosed_footprints s.nc fun i hi => (h.zeroC i hi).1
  · exact isClosed_footprints s.na fun i hi => (h.zeroA i hi).1

theorem Timed.isClosed_senders {s : Setup} (h : s.Timed pad) : IsClosed s.senders := by
  rw [senders, iUnion_union_distrib, iUnion_union_distrib]
  refine IsClosed.union (IsClosed.union ?_ ?_) ?_
  · exact isClosed_footprints s.nx fun i hi => (h.zeroX i hi).2
  · exact isClosed_footprints s.nc fun i hi => (h.zeroC i hi).2
  · exact isClosed_footprints s.na fun i hi => (h.zeroA i hi).2

theorem Timed.isClosed_locus {s : Setup} (h : s.Timed pad) : IsClosed s.locus :=
  h.isClosed_sensors.union h.isClosed_senders

end Setup

namespace Scene

variable {s : Scene} {z : V 4}

theorem Timed.isClosed_sensors (ht : s.Timed pad) : IsClosed s.sensors :=
  ht.setup.isClosed_sensors.union isClosed_footprint

theorem Timed.sensors (ht : s.Timed pad) (hp : 0 < pad) (hs : 0 < s.setup.span)
    (h : z ∈ s.sensors) :
    z 0 - slabNo s.setup.span (z 0) * s.setup.span ∈
      Icc pad (s.setup.span/2 - pad) := by
  rcases h with h | h
  · obtain ⟨i, (h | h) | h⟩ := mem_iUnion.mp h
    · exact (ht.setup.recvX i).tsupport hs hp h.1
    · exact (ht.setup.recvC i).tsupport hs hp h.1
    · exact (ht.setup.recvA i).tsupport hs hp h.1
  · exact ht.recv.tsupport hs hp h.1

theorem Timed.isClosed_senders (ht : s.Timed pad) : IsClosed s.senders :=
  ht.setup.isClosed_senders.union isClosed_footprint

theorem Timed.senders (ht : s.Timed pad) (hp : 0 < pad) (hs : 0 < s.setup.span)
    (h : z ∈ s.senders) :
    z 0 - slabNo s.setup.span (z 0) * s.setup.span ∈
      Icc (s.setup.span/2 + pad) (s.setup.span - pad) := by
  rcases h with h | h
  · obtain ⟨i, (h | h) | h⟩ := mem_iUnion.mp h
    · exact (ht.setup.sendX i).tsupport hs hp h.1
    · exact (ht.setup.sendC i).tsupport hs hp h.1
    · exact (ht.setup.sendA i).tsupport hs hp h.1
  · exact ht.send.tsupport hs hp h.1

theorem Periodic.listens (hp : s.Periodic P) : Listens s.setup.span (Icc 0 P) :=
  Listens.Icc_zero hp.setup.span_pos _

end Scene

open SmoothBranching.EAlg

theorem Setup.Periodic.sample_shift {s : Setup} (h : s.Periodic P) (f : Ground ℝ) (m : ℤ) :
    sample s.span (n + m * s.reps P) f =
    sample s.span n (fun t => f (t + m * P)) := by
  rw [Ha.sample_shift, Int.cast_mul, Int.cast_natCast, mul_assoc, h.reps]

theorem Setup.Periodic.slabNo_shift {s : Setup} (h : s.Periodic P) (t : ℝ) (m : ℤ) :
    slabNo s.span (t + m * P) = slabNo s.span t + m * s.reps P := by
  convert slabNo_add h.span_pos t (m * s.reps P) using 2
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, h.reps]

theorem period_add (P : ℝ) {E : Type*} {f : ℝ → E} (h : Function.Periodic f P)
    (m : ℤ) (t : ℝ) : f (t + m * P) = f t := by
  rw [← zsmul_eq_mul]
  exact h.zsmul m t

namespace Setup

variable {s : Setup}

theorem Periodic.senses_shift (hp : s.Periodic P)
    {I : Type*} [Fintype I] (u : Ground (I → ℝ))
    {v : ℕ → Ground (I → ℝ)} (hv : ∀ i, Function.Periodic (v i) P)
    (m n : ℤ) :
    senses s.span v u (n + m * s.reps P) =
    senses s.span v (fun t => u (t + m * P)) n := by
  funext i
  rw [senses, senses, hp.sample_shift]
  simp_rw [period_add _ (hv i)]

theorem Periodic.readX_shift (hp : s.Periodic P) (u : Ground (Ten ℝ)) (m n : ℤ) :
    s.readX u (n + m * s.reps P) = s.readX (fun t => u (t + m * P)) n :=
  hp.senses_shift u hp.recvX m n

theorem Timed.readX_zero (ht : s.Timed pad) (u : Ground (Ten ℝ))
    (n : ℤ) {i : ℕ} (hi : s.nx ≤ i) :
    s.readX u n i = 0 := by
  simp [readX, senses, (ht.zeroX i hi).1, sample]

theorem Periodic.readC_shift (hp : s.Periodic P) (u : Ground (Vec ℝ)) (m n : ℤ) :
    s.readC u (n + m * s.reps P) = s.readC (fun t => u (t + m * P)) n :=
  hp.senses_shift u hp.recvC m n

theorem Timed.readC_zero (ht : s.Timed pad) (u : Ground (Vec ℝ))
    (n : ℤ) {i : ℕ} (hi : s.nc ≤ i) :
    s.readC u n i = 0 := by
  simp [readC, senses, (ht.zeroC i hi).1, sample]

theorem Periodic.readA_shift (hp : s.Periodic P) (u : Ground (Ten ℝ)) (m n : ℤ) :
    s.readA u (n + m * s.reps P) = s.readA (fun t => u (t + m * P)) n :=
  hp.senses_shift u hp.recvA m n

theorem Timed.readA_zero (ht : s.Timed pad) (u : Ground (Ten ℝ))
    (n : ℤ) {i : ℕ} (hi : s.na ≤ i) :
    s.readA u n i = 0 := by
  simp [readA, senses, (ht.zeroA i hi).1, sample]

theorem Periodic.readA_valid (hp : s.Periodic P) (ht : s.Timed pad)
    {u : Ground (Ten ℝ)} (hu : Function.Periodic u P) :
    s.Valid P (s.readA u) :=
  ⟨fun n => by simpa only [one_mul, Int.cast_one, hu _] using hp.readA_shift u 1 n,
    fun n _ hi => ht.readA_zero u n hi⟩

end Setup

namespace Scene

variable {s : Scene}

theorem Periodic.output_shift (hp : s.Periodic P) (u : Ground (Ten ℝ)) (m n : ℤ) :
    s.output u (n + m * s.setup.reps P) = s.output (fun t => u (t + m * P)) n := by
  simp only [output, Pi.add_apply, hp.setup.readA_shift]
  rw [show s.xi (n + m * s.setup.reps P) = s.xi n from hp.xi.1.zsmul m n]

theorem Periodic.readScale_shift (hp : s.Periodic P) (u : Ground (Ten ℝ)) (m n : ℤ) :
    s.readScale u (n + m * s.setup.reps P) = s.readScale (fun t => u (t + m * P)) n := by
  rw [readScale, readScale, hp.setup.sample_shift]
  simp_rw [period_add _ hp.recv]

theorem Periodic.output_valid (hp : s.Periodic P) (ht : s.Timed pad)
    {u : Ground (Ten ℝ)} (hu : Function.Periodic u P) :
    s.setup.Valid P (s.output u) :=
  (hp.setup.readA_valid ht.setup hu).add hp.xi

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
