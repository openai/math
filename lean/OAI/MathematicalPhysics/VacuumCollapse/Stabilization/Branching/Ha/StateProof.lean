module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StateProof

/-!
## Chamber cutting and smoothing; the state spaces

Implementation of `StateAPI`.

To realize chamber states, we use the canonical extension preferred by
the stencil in `Shop`, i.e. we work in a fixed closed subspace of the
torus state space at high regularity. This avoids having to work directly
with quotients even in compactness arguments or when chambers vary; and
we retain the bounded projection onto canonical extensions for estimating
at low orders too.

Cf. Ha (wave state spaces), He (averaged inward smoothings and renewal),
and V.A5.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Filter SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : Shop} {D : Drum} {s r t A : ℝ} {x y : Phase E} {u v : V 3 → E}

/-! ### The cut projection -/

section

variable [ParaPhysAPI]

theorem cut_eq_iff (hc : c.Good) (hs : (3 : ℕ) + 2 ≤ s)
    (hu : (torGauge (sob s)).mem u) (hv : (torGauge (sob s)).mem v) :
    c.cut u = c.cut v ↔ EqOn u v c.out := by
  constructor
  · intro he
    exact (hc.out.eqOn_extendPhys hs hu).symm.trans
      (show EqOn (c.cut u) v c.out from he ▸ hc.out.eqOn_extendPhys hs hv)
  · obtain ⟨_, hu : TorBall ..⟩ := hu
    obtain ⟨_, hv : TorBall ..⟩ := hv
    exact hc.out.extendPhys_congr hu.per hu.continuous hv.per hv.continuous

theorem cut_congr (hc : c.Good) (hx : (Phase.gauge 20).mem x) (hy : (Phase.gauge 20).mem y) :
    c.cutPair x = c.cutPair y ↔ EqOn x.1 y.1 c.out ∧ EqOn x.2 y.2 c.out := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact Prod.ext_iff.trans <| and_congr
    (cut_eq_iff hc (by norm_num) ⟨_, hx.1⟩ ⟨_, hy.1⟩)
    (cut_eq_iff hc (by norm_num) ⟨_, hx.2⟩ ⟨_, hy.2⟩)

theorem cut_fits (hc : c.Good) (hs : (3 : ℕ) + 2 ≤ s)
    (hu : (torGauge (sob s)).mem u) (h : c.Safe t u) : c.Fits t (c.cut u) :=
  ⟨hc.out.extendPhys_extendPhys hs hu,
    fun p hp => (hc.out.eqOn_extendPhys hs hu (hc.sub t hp)).trans (h p hp)⟩

end

/-! ### Smoothing notation for pairs -/

def smooth (D : Drum) : Phase E →ₗ[ℝ] Phase E :=
  let S : (V 3 → E) →ₗ[ℝ] (V 3 → E) := D.stencil.avgSmoothPhys D.n D.len
  S.prodMap S

theorem low_eq : D.low c x = c.cutPair (smooth D x) := by
  rw [Drum.low, Drum.lowAux]
  rfl

theorem avg_safe [ParaPhysAPI] (hd : D.Good c)
    (hu : TorBall (sob s) u A) (h : c.Safe 0 u) :
    c.Safe 0 (D.stencil.avgSmoothPhys D.n D.len u) := fun _ hp =>
  image_eq_zero_of_notMem_tsupport fun hmem =>
    hd.inner.support_avgSmoothPhys _ _ hu.per hu.continuous h hmem (subset_closure hp)

theorem tendsto_avg [ParaPhysAPI] (D : Drum) (hs : (3 : ℕ) + 2 ≤ s)
    (hu : (torGauge (sob s)).mem u) :
    (torGauge (sob s)).Tendsto (fun k => D.stencil.avgSmoothPhys k 1 u) atTop u := by
  simpa [Stencil.avgSmoothPhys_apply, Stencil.mean] using D.stencil.tendsto_smoothPhys hs hu

theorem tendsto_smooth [ParaPhysAPI] (D : Drum) (hs : 20 ≤ s) (hx : (Phase.gauge s).mem x) :
    (Phase.gauge s).Tendsto (fun n => smooth { D with n := n, len := 1 } x) atTop x := by
  obtain ⟨_, hx⟩ := hx
  exact fun ε hε => (tendsto_avg D (by push_cast; linarith only [hs]) ⟨_, hx.1⟩ ε hε).and
    (tendsto_avg D (by push_cast; linarith only [hs]) ⟨_, hx.2⟩ ε hε)

/-! ### Estimates at arbitrary orders

From the para estimates on Fourier arrays; when lifting to physical fields,
also use a high order estimate to ensure summability.
-/

theorem lift_bound {T : Op (Λ 3) (Λ 3)} {s' r' C : ℝ}
    (hT : ∀ g, flipConj (T g) = T (flipConj g))
    (hb : Bd (sob s) (sob r) T C)
    (hb' : Maps (sob s') (sob r') T) (hr' : (3 : ℕ) / 2 < r')
    (hu : TorBall (sob s) u A) (hu' : (torGauge (sob s')).mem u) :
    TorBall (sob r) (Physical.lift T u) (C * A) := by
  obtain ⟨_, hu' : TorBall ..⟩ := hu'
  exact (hu'.sends_lift_sob hb' hT hr').torBall hu hb

section
variable [ParaAPI]

section
variable (E)

theorem cut_field (st : Stencil 3) (s : ℝ) {r : ℝ} (hr : (3 : ℕ) / 2 < r) :
    ∃ C > 0, ∀ {O : Set (V 3)} {u : V 3 → E} {A : ℝ}, IsOpen O →
      TorBall (sob s) u A → (torGauge (sob r)).mem u →
      TorBall (sob s) (st.extendPhys O u) (C * A) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sextend s
  obtain ⟨_, _, hb'⟩ := st.bd_sextend r
  exact ⟨C, hC, fun h => lift_bound (st.flip_sextend _) (hb _ h) (hb' _ h).maps hr⟩

theorem cut_bound (st : Stencil 3) (s : ℝ) :
    ∃ C > 0, ∀ {c : Shop} {x : Phase E} {A : ℝ},
      c.Good → c.st = st → (Phase.gauge 20).mem x → Phase.gauge s x A →
      Phase.gauge s (c.cutPair x) (C * A) := by
  obtain ⟨C, hC, hb⟩ := cut_field E st s (r := 20) (by norm_num)
  obtain ⟨C', _, hb'⟩ := cut_field E st (s - 1) (r := 20 - 1) (by norm_num)
  refine ⟨max C C', hC.trans_le (le_max_left ..), ?_⟩
  rintro c x A hc rfl ⟨_, hx'⟩ hx
  have h := hc.out.torOpen.isOpen
  have ha := Phase.gauge_valid.nonneg hx
  exact ⟨(hb h hx.1 ⟨_, hx'.1⟩).mono (mul_le_mul_of_nonneg_right (le_max_left ..) ha),
    (hb' h hx.2 ⟨_, hx'.2⟩).mono (mul_le_mul_of_nonneg_right (le_max_right ..) ha)⟩

theorem avg_bound (st : Stencil 3) (hs : s ≤ r) :
    ∃ C > 0, ∀ (k l : ℕ) {u : V 3 → E} {A}, TorBall (sob s) u A →
      TorBall (sob r) (st.avgSmoothPhys k l u) (C * dyad (k+l) ^ (r-s) * A) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sAvgSmooth hs
  obtain ⟨_, _, hb'⟩ := st.bd_sAvgSmooth (le_max_left s 20)
  refine ⟨C, hC, ?_⟩
  intro k l u A hu
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · rw [show st.avgSmoothPhys k 0 u = 0 by simp [Stencil.avgSmoothPhys_apply, Stencil.mean]]
    exact TorBall.zero_of_nonneg (mul_nonneg (mul_nonneg hC.le
      (Real.rpow_nonneg (dyad_pos _).le _)) hu.nonneg)
  · exact lift_bound (st.flip_sAvgSmooth k l) (hb k hl) (hb' k hl).maps
      (lt_of_lt_of_le (by norm_num) (le_max_right ..)) hu ⟨_, hu⟩

theorem smooth_bound (st : Stencil 3) (hs : s ≤ r) :
    ∃ C > 0, ∀ {D : Drum} {x : Phase E} {A}, D.stencil = st → Phase.gauge s x A →
      Phase.gauge r (smooth D x) (C * dyad (D.n + D.len) ^ (r-s) * A) := by
  obtain ⟨C, hC, hb⟩ := avg_bound E st hs
  obtain ⟨C', _, hb'⟩ := avg_bound E st (sub_le_sub_right hs 1)
  rw [sub_sub_sub_cancel_right] at hb'
  refine ⟨max C C', hC.trans_le (le_max_left ..), ?_⟩
  rintro D x A rfl hx
  have h {c d : ℝ} (hcd : c ≤ d) :
      c * dyad (D.n + D.len) ^ (r-s) * A ≤ d * dyad (D.n + D.len) ^ (r-s) * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcd
      (Real.rpow_nonneg (dyad_pos _).le _)) (Phase.gauge_valid.nonneg hx)
  exact ⟨(hb _ _ hx.1).mono (h (le_max_left ..)),
    (hb' _ _ hx.2).mono (h (le_max_right ..))⟩

end

theorem smooth_mem (hx : (Phase.gauge s).mem x) (D : Drum) (r : ℝ) :
    (Phase.gauge r).mem (smooth D x) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, _, hb⟩ := smooth_bound E D.stencil (le_max_left s r)
  exact ⟨_, Phase.gauge_of_le (hb rfl hx) (le_max_right ..)⟩

variable (E) in
theorem low_bound (st S : Stencil 3) (hs : s ≤ r) :
    ∃ C > 0, ∀ {c : Shop} {D : Drum} {x : Phase E} {A : ℝ},
      c.Good → c.st = st → D.stencil = S → Phase.gauge s x A →
      Phase.gauge r (D.low c x) (C * dyad (D.n + D.len) ^ (r - s) * A) := by
  obtain ⟨C, hC, hb⟩ := cut_bound E st r
  obtain ⟨C', hC', hb'⟩ := smooth_bound E S hs
  refine ⟨C*C', mul_pos hC hC', ?_⟩
  intro c D x A hc hst hS hx
  rw [low_eq, mul_assoc C, mul_assoc C]
  exact hb hc hst (smooth_mem ⟨_, hx⟩ D _) (hb' hS hx)

/-! ### Invariance and density at time zero -/

variable [ParaPhysAPI]

theorem cut_mem (hc : c.Good) (hs : 20 ≤ s) (hx : (Phase.gauge s).mem x)
    (h₁ : c.Safe t x.1) (h₂ : c.Safe t x.2) :
    (c.state s t).mem (c.cutPair x) := by
  obtain ⟨_, _, hb⟩ := cut_bound E c.st s
  have h := Phase.gauge_mem_of_le hx hs
  obtain ⟨_, hx⟩ := hx
  exact ⟨_, ⟨cut_fits hc (by push_cast; linarith only [hs]) ⟨_, hx.1⟩ h₁,
    cut_fits hc (by push_cast; linarith only [hs]) ⟨_, hx.2⟩ h₂⟩,
    hb hc rfl h hx⟩

theorem low_erase_state (hc : c.Good) (hx : (Phase.gauge s).mem x) (D : Drum) (r t : ℝ) :
    (c.erase.state r t).mem (D.low c x) := by
  rw [low_eq]
  exact Shop.state_mem_of_le (cut_mem hc.erase (le_max_left 20 r)
    (smooth_mem hx D _) Shop.safe_erase Shop.safe_erase) (le_max_right ..)

theorem low_state (hc : c.Good) (hd : D.Good c) (hx : (c.state s 0).mem x) (r : ℝ) :
    (c.state r 0).mem (D.low c x) := by
  obtain ⟨_, ⟨hf, hf'⟩, hx⟩ := hx
  rw [low_eq]
  exact Shop.state_mem_of_le (cut_mem hc (le_max_left 20 r)
    (smooth_mem ⟨_, hx⟩ D _) (avg_safe hd hx.1 hf.2) (avg_safe hd hx.2 hf'.2)) (le_max_right ..)

-- Also for closedness of canonical states.

omit [ParaPhysAPI] in
theorem tendsto_cut {ι : Type} {l : Filter ι} {f : ι → Phase E} (hc : c.Good)
    (hf : ∀ᶠ i in l, (Phase.gauge 20).mem (f i)) (hx : (Phase.gauge 20).mem x)
    (h : (Phase.gauge s).Tendsto f l x) :
    (Phase.gauge s).Tendsto (fun i => c.cutPair (f i)) l (c.cutPair x) := by
  obtain ⟨C, hC, hb⟩ := cut_bound E c.st s
  intro ε hε
  filter_upwards [hf, h _ (div_pos hε hC)] with i hi he
  rw [← map_sub]
  simpa only [mul_div_cancel₀ _ hC.ne'] using hb hc rfl (Phase.gauge_valid.sub_mem hi hx) he

theorem low_tendsto (hc : c.Good) (hd : D.Good c) (hs : 20 ≤ s) (hx : (c.state s 0).mem x) :
    (c.state s 0).Tendsto (fun n => ({ D with n := n, len := 1 }).low c x) atTop x := by
  have hm := Shop.state_mem.mp hx
  have h := tendsto_cut hc (Eventually.of_forall fun _ => smooth_mem hm.2 _ _)
    (Phase.gauge_mem_of_le hm.2 hs) (tendsto_smooth D hs hm.2)
  have he : c.cutPair x = x := Prod.ext hm.1.1.1 hm.1.2.1
  rw [he] at h
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have hd' : Drum.Good { D with n := n, len := 1 } c := ⟨hd.period, hd.out, hd.inner⟩
  refine ⟨(Shop.state_mem.mp (Shop.state_valid.sub_mem (low_state hc hd' hx s) hx)).1, ?_⟩
  rwa [low_eq]

end

/-! ### Compactness -/

open Topology

omit [FiniteDimensional ℝ E] in
theorem phase_separated : (Phase.gauge (E := E) s).Separated :=
  fun _ hx => Prod.ext (torGauge_separated _ hx.1) (torGauge_separated _ hx.2)

theorem compact_phase (hs : 20 ≤ s) (A : ℝ) :
    IsCompact {x : Phase E | Phase.gauge s x A} :=
  (isCompact_torBall_sob (by push_cast; linarith only [hs]) _).prod
    (isCompact_torBall_sob (by push_cast; linarith only [hs]) _)

theorem phase_complete (hs : 20 ≤ s) : (Phase.gauge (E := E) s).Complete :=
  Phase.gauge_valid.complete_of_compact (compact_phase hs)

variable {ι : Type} {f : ι → Phase E}

omit [FiniteDimensional ℝ E] in
theorem phase_tendsto (hs : 20 ≤ s) (hr : r < s) {l : Filter ι}
    (ht : Tendsto f l (𝓝 x)) (hb : ∀ᶠ i in l, Phase.gauge s (f i) A) :
    (Phase.gauge r).Tendsto f l x :=
  fun ε hε => (tor_tendsto_sob (by push_cast; linarith only [hs]) hr ht.fst_nhds
    (hb.mono fun _ h => h.1) ε hε).and
      (tor_tendsto_sob (by push_cast; linarith only [hs]) (sub_lt_sub_right hr 1) ht.snd_nhds
        (hb.mono fun _ h => h.2) ε hε)

variable [ParaAPI]

-- Compactness on a high ball. Extract by pointwise compactness.
-- Canonical extension passes by convergence one level down; inner
-- vanishing passes pointwise (allowing moving inner chambers).

theorem state_lim (hc : c.Good) (hs : 20 ≤ s)
    (m : Ultrafilter ι) {c' : ι → Shop} {t' : ι → ℝ}
    (he : ∀ᶠ i in ↑m, (c' i).erase = c.erase)
    (hi : ∀ p ∈ c.inner t, ∀ᶠ i in ↑m, p ∈ (c' i).inner (t' i))
    (hb : ∀ᶠ i in ↑m, (c' i).state s (t' i) (f i) A) :
    ∃ x, c.state s t x A ∧ Tendsto f ↑m (𝓝 x) := by
  have hb' : ∀ᶠ i in ↑m, Phase.gauge s (f i) A := hb.mono fun _ h => h.2
  obtain ⟨x, hx, ht⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (compact_phase hs A) (m.map f) hb'
  change Tendsto f ↑m (𝓝 x) at ht
  have ce : c.cutPair x = x := by
    have hf := phase_tendsto hs (sub_one_lt _) ht hb'
    refine sub_eq_zero.mp (phase_separated (Phase.gauge_valid.tendsto_unique ?_ hf))
    have hc' := tendsto_cut hc (hb'.mono fun _ h => Phase.gauge_mem_of_le ⟨_, h⟩ hs)
      (Phase.gauge_mem_of_le ⟨_, hx⟩ hs) hf
    intro ε hε
    filter_upwards [hc' ε hε, he, hb] with i h he hb
    have e : c.cutPair (f i) = f i := by
      change c.erase.cutPair (f i) = _
      rw [← he]
      exact Prod.ext hb.1.1.1 hb.1.2.1
    rwa [e] at h
  refine ⟨x, ⟨⟨⟨(Prod.ext_iff.mp ce).1, ?_⟩, ⟨(Prod.ext_iff.mp ce).2, ?_⟩⟩, hx⟩, ht⟩
  · exact fun p hp => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp ht.fst_nhds p) tendsto_const_nhds
        ((hb.and (hi p hp)).mono fun _ h => h.1.1.1.2 p h.2)
  · exact fun p hp => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp ht.snd_nhds p) tendsto_const_nhds
        ((hb.and (hi p hp)).mono fun _ h => h.1.1.2.2 p h.2)

theorem compact_state (hc : c.Good) (hs : 20 ≤ s) (A : ℝ) :
    IsCompact {x : Phase E | c.state s t x A} := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun m hm => ?_
  obtain ⟨x, hx, ht⟩ := state_lim (t := t) (c' := fun _ => c) (t' := fun _ => t) (f := id)
    hc hs m (Eventually.of_forall fun _ => rfl) (fun _ h => Eventually.of_forall fun _ => h)
    (A := A) hm
  exact ⟨x, hx, tendsto_id'.mp ht⟩

theorem state_complete (hc : c.Good) (hs : 20 ≤ s) :
    (c.state (E := E) s t).Complete :=
  Shop.state_valid.complete_of_compact (compact_state hc hs)

theorem state_compact (hc : c.Good) (hs : 20 ≤ s) (hrs : r < s) :
    (c.state (E := E) r t).Compact {x | c.state s t x A} where
  mem _ hx := ⟨_, Shop.state_of_le hx hrs.le⟩
  limit_id m hb := by
    obtain ⟨x, hx, ht⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (compact_state hc hs A) m hb
    change ∀ᶠ i in (m : Filter (Phase E)), c.state s t i A at hb
    have hf := phase_tendsto hs hrs (tendsto_id'.mpr ht) (hb.mono fun _ h => h.2)
    refine ⟨x, hx, fun ε hε => ?_⟩
    filter_upwards [hf ε hε, hb] with i h hi
    exact ⟨(Shop.state_valid.sub hi hx).1, h⟩

theorem state_limit (hc : c.Good) (hs : 20 ≤ s)
    {c' : Hy Shop} {t' : Hy ℝ} (he : Ev (c'.erase = c.erase))
    (hi : ∀ p ∈ c.inner t, Ev (p ∈ c'.inner t'))
    {f : Hy (Phase E)} (hb : Ev (c'.state s t' f A)) :
    ∃ x : Phase E, c.state s t x A ∧
      ∀ r : ℝ, r < s → f - x ≺₀g[Phase.gauge r] 1 := by
  obtain ⟨x, hx, ht⟩ := state_lim hc hs ultra he hi hb
  exact ⟨x, hx, fun _ hr => Phase.gauge_valid.tendsto_uf_iff.mp <|
    phase_tendsto hs hr ht (Eventually.mono hb fun _ h => h.2)⟩

public theorem make [ParaPhysAPI] : StateAPI where
  phase_separated := fun h => phase_separated h
  phase_complete := phase_complete
  state_complete := state_complete
  state_compact := state_compact
  state_limit := state_limit
  cut_bound _ _ := cut_bound _
  cut_mem := fun hc hs hx => cut_mem hc hs hx
  cut_congr := cut_congr
  low_bound _ _ st S := low_bound _ st S
  low_erase_state := low_erase_state
  low_state := low_state
  low_tendsto := low_tendsto

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.StateProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StateProof
