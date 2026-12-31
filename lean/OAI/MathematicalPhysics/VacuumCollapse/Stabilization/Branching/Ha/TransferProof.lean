module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRenewalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.TransferProof

open scoped Names

open_stabilization_methods

/-!
## Chamber step bounds from torus renewal

See Ha and He (step powers). We give an exact transfer: the chamber evolution
through a chain of slabs can be recovered just by cutting at the *final* seam
after applying the chain on the torus. In particular we take no norm loss per
step. We work at level 20 (classical solutions) throughout, even when measuring
at lower levels.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro SmoothBranching.He Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]
  {D : Drum} {c : Shop} {l : Machine I} {χ : V 3 → ℝ}
  {s t : ℝ} {x : Phase (I → ℝ)} {y : Arr (WaveIdx 3 I)}

/-! ### The mask -/

def mul (χ : V 3 → ℝ) (x : Phase (I → ℝ)) : Phase (I → ℝ) :=
  (fun z => χ z • x.1 z, fun z => χ z • x.2 z)

theorem mask_eq : c.mask χ x = c.cutPair (mul χ x) := rfl

section
variable (hc : ContDiff ℝ ∞ χ) (hp : TPer χ)
include hc

theorem mask_cd (n : ℕ) : ContDiff ℝ n (fun z => (χ z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hc.of_le (WithTop.coe_le_coe.mpr le_top))

include hp
section
omit [Fintype I]

theorem maps_wall (s : ℝ) :
    Maps (waveWt s) (waveWt s) (wall (I := Bool × I) χ) := by
  have h (r : ℝ) := component_bd' I
    (maps_mulOp_sob (hp.map Complex.ofReal) (mask_cd hc _) (Nat.le_ceil |r|)).self
  exact ⟨_, add_nonneg (h s).nonneg (h (s-1)).nonneg, fun {x} {_} hx => by
    rw [← joinWave_bpr (wall χ x), wall, bpr_componentOp, bpr_componentOp, add_mul]
    exact Ball.joinWave ((h s).ap hx.wave_bpr_false) ((h (s-1)).ap hx.wave_bpr_true)⟩

theorem synth_wall_field (hs : (3 : ℕ) / 2 < s) {u : FSeq 3 I} (hu : Fits (vsob s) u) :
    synthField (K := ℝ) (wall χ u) = fun z => χ z • synthField u z := by
  rw [synthField_R, synthField_R, wall]
  funext z i
  rw [vsynth_apply, pr_componentOp,
    (hu.pr i).synth_mulOp hs (hp.map Complex.ofReal) (mask_cd hc _) (Nat.le_ceil s)]
  simp [vsynth_apply]

theorem synth_wall (hy : Fits (waveWt 20) y) :
    synthPhase ℝ (wall χ y) = mul χ (synthPhase ℝ y) := by
  rw [synthPhase_apply, wall, bpr_componentOp, bpr_componentOp]
  exact Prod.ext (synth_wall_field hc hp (by norm_num) (fits_wave_iff.mp hy).1)
    (synth_wall_field hc hp (by norm_num) (fits_wave_iff.mp hy).2)

end
variable [PhaseAPI]

variable (I) in
theorem mul_bound (s : ℝ) :
    ∃ C > 0, ∀ {x : Phase (I → ℝ)} {A : ℝ}, (Phase.gauge 20).mem x →
      Phase.gauge s x A → Phase.gauge s (mul χ x) (C*A) := by
  obtain ⟨K, hk⟩ := PhaseAPI.props I ℝ
  obtain ⟨C, hC⟩ := maps_wall (I := I) hc hp s
  refine ⟨K * (max C 1 * K), mul_pos hk.pos (mul_pos ?_ hk.pos), ?_⟩
  · positivity
  intro x A hm hx
  have h := fits_analyzePhase hm
  rw [show mul χ x = _ from (PhaseAPI.synth_analyze hm ▸ (synth_wall hc hp h).symm),
    mul_assoc, mul_assoc]
  exact hk.synth ((maps_wall hc hp 20).ap h) ((hC.mono (le_max_left ..)).ap (hk.analyze hx))

theorem mul_mem (hx : (Phase.gauge 20).mem x) : (Phase.gauge 20).mem (mul χ x) :=
  let ⟨_, _, h⟩ := mul_bound I hc hp 20
  ⟨_, h hx hx.choose_spec⟩

variable [StateAPI]

variable (I) in
theorem mask (st : Stencil 3) (s : ℝ) :
    ∃ K > 0, ∀ {c : Shop} {x : Phase (I → ℝ)} {t A : ℝ},
      c.Good → c.st = st → (c.state 20 t).mem x → Phase.gauge s x A →
      c.state s t (c.mask χ x) (K * A) := by
  obtain ⟨C, hC, hb⟩ := mul_bound I hc hp s
  obtain ⟨K, hK, hk⟩ := StateAPI.cut_bound I st s
  refine ⟨_, mul_pos hK hC, ?_⟩
  intro c x t A hg he hx hx'
  obtain ⟨⟨h₁, h₂⟩, hm⟩ := Shop.state_mem.mp hx
  have h := mul_mem hc hp hm
  rw [mask_eq, mul_assoc]
  refine ⟨(Shop.state_mem.mp (StateAPI.cut_mem hg le_rfl h ?_ ?_)).1,
    hk hg he h (hb hm hx')⟩
  · intro z hz
    simp only [mul, h₁.2 z hz, smul_zero]
  · intro z hz
    simp only [mul, h₂.2 z hz, smul_zero]

theorem mask_fixed (hg : c.Good) (hx : (c.state 20 t).mem x)
    (he : ∀ z ∈ c.out, χ z ≠ 1 → x.1 z = 0 ∧ x.2 z = 0) :
    c.mask χ x = x := by
  have hm := (Shop.state_mem.mp hx).2
  apply Eq.trans _ (Shop.cutPair_of_state hx)
  apply (StateAPI.cut_congr hg (mul_mem hc hp hm) hm).mpr
  constructor <;> intro z hz <;> by_cases h : χ z = 1
  all_goals first | simp [mul, he z hz h] | simp [mul, h]

end

/-! ### The inward high pass -/

def smooth (D : Drum) : Phase (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) :=
  let S := D.stencil.avgSmoothPhys D.n D.len
  S.prodMap S
section

variable [ParaAPI]

omit [Fintype I] in
theorem fits_avg (hy : Fits (waveWt s) y) (D : Drum) :
    Fits (waveWt s) (D.stencil.avgSmooth D.n D.len y) :=
  (D.stencil.rapid_avgSmooth _ _ (hy.wmono (vsob_le_waveWt s)).vdistr s).wmono
    (waveWt_le_vsob s)

theorem synth_avg_field (D : Drum) {u : FSeq 3 I} (hu : Summable u) :
    synthField (K := ℝ) (D.stencil.avgSmooth D.n D.len u) =
      D.stencil.avgSmoothPhys D.n D.len (synthField u) := by
  rw [synthField_R, synthField_R]
  let R : (I → ℂ) →L[ℝ] (I → ℝ) :=
    .pi fun i => Complex.reCLM.comp (.proj i)
  change R ∘ vsynth (D.stencil.avgSmooth D.n D.len u) =
    D.stencil.avgSmoothPhys D.n D.len (R ∘ vsynth u)
  rw [← Stencil.avgSmoothPhys_natural]
  congr 1
  have h := D.stencil.avgSmoothPhys_vproject D.n D.len (.id ℝ _) (vsynth u)
  simpa [vanalyze_vsynth' hu] using h.symm

theorem synth_avg (D : Drum) (hy : Fits (waveWt 20) y) :
    synthPhase ℝ (D.stencil.avgSmooth D.n D.len y) = smooth D (synthPhase ℝ y) := by
  rw [synthPhase_apply, Stencil.avgSmooth, bpr_componentOp, bpr_componentOp]
  exact Prod.ext (synth_avg_field D ((fits_wave_iff.mp hy).1.summable_vsob (by norm_num)))
    (synth_avg_field D ((fits_wave_iff.mp hy).2.summable_vsob (by norm_num)))

variable [PhaseAPI]

theorem smooth_mem (D : Drum) (hx : (Phase.gauge 20).mem x) :
    (Phase.gauge 20).mem (smooth D x) := by
  have h := fits_analyzePhase hx
  rw [← PhaseAPI.synth_analyze hx, ← synth_avg D h]
  exact mem_synthPhase (fits_avg h D) (fits_avg h D)

end

section cut
variable [StateAPI]

theorem cut_mem (hg : c.Good) (hx : (Phase.gauge 20).mem x) :
    (Phase.gauge 20).mem (c.cutPair x) :=
  (Shop.state_mem.mp (hg.cutPair_mem le_rfl hx 0)).2

theorem cut_out (hg : c.Good) (hx : (Phase.gauge 20).mem x) :
    EqOn (c.cutPair x).1 x.1 c.out ∧ EqOn (c.cutPair x).2 x.2 c.out :=
  (StateAPI.cut_congr hg (cut_mem hg hx) hx).mp
    (Shop.cutPair_of_state (c := c.erase) (hg.cutPair_mem le_rfl hx 0))

theorem mask_synth [PhaseAPI] (hc : ContDiff ℝ ∞ χ) (hp : TPer χ)
    (hg : c.Good) (hy : Fits (waveWt 20) y) :
    c.mask χ (c.cutPair (synthPhase ℝ y)) = c.cutPair (synthPhase ℝ (wall χ y)) := by
  rw [mask_eq, synth_wall hc hp hy]
  have hm := mem_synthPhase (K := ℝ) hy hy
  apply (StateAPI.cut_congr hg (mul_mem hc hp (cut_mem hg hm)) (mul_mem hc hp hm)).mpr
  exact ⟨fun z hz => congrArg (χ z • ·) ((cut_out hg hm).1 hz),
    fun z hz => congrArg (χ z • ·) ((cut_out hg hm).2 hz)⟩

end cut

section
variable [ParaPhysAPI]

theorem smooth_congr {x' : Phase (I → ℝ)} (hd : D.Good c)
    (hx : (Phase.gauge 20).mem x) (hx' : (Phase.gauge 20).mem x')
    (he : EqOn x.1 x'.1 c.out ∧ EqOn x.2 x'.2 c.out) :
    EqOn (smooth D x).1 (smooth D x').1 c.out ∧
    EqOn (smooth D x).2 (smooth D x').2 c.out := by
  have h {u v : V 3 → I → ℝ} (hp : FieldCP (u - v)) (hz : EqOn u v c.out) :
      EqOn (D.stencil.avgSmoothPhys D.n D.len u)
        (D.stencil.avgSmoothPhys D.n D.len v) c.out := by
    intro z hm
    by_contra hn
    exact hd.out.support_avgSmoothPhys D.n D.len hp.2 hp.1
      (fun _ h => sub_eq_zero.mpr (hz h)) (subset_closure (show
        D.stencil.avgSmoothPhys D.n D.len (u-v) z ≠ 0 by
          rw [map_sub]; exact sub_ne_zero.mpr hn)) (subset_closure hm)
  have hp := phaseCP_of_mem (Phase.gauge_valid.sub_mem hx hx')
  exact ⟨h hp.1 he.1, h hp.2 he.2⟩

variable [ParaAPI] [PhaseAPI] [StateAPI]

theorem high_synth (hg : c.Good) (hd : D.Good c) (hy : Fits (waveWt 20) y) :
    D.high c (c.cutPair (synthPhase ℝ y)) =
    c.cutPair (synthPhase ℝ (HP D.stencil D.n D.len y)) := by
  have hm := mem_synthPhase (K := ℝ) hy hy
  rw [HP_apply, map_sub, synth_avg D hy, map_sub, Drum.high, LinearMap.sub_apply,
    LinearMap.id_apply, Drum.low, Drum.lowAux]
  exact congrArg (c.cutPair (synthPhase ℝ y) - ·)
    ((StateAPI.cut_congr hg (smooth_mem D (cut_mem hg hm)) (smooth_mem D hm)).mpr
      (smooth_congr hd (cut_mem hg hm) hm (cut_out hg hm)))
end

/-! ### The homogeneous cycle -/

def Regular (s : ℝ) (y : Arr (WaveIdx 3 I)) : Prop :=
  Fits (waveWt 20) y ∧ Fits (waveWt s) y

section
variable [WaveWPAPI] [WaveGenAPI]

theorem wp {P : ℝ} (hP : 0 < P) (hs : 1 ≤ s) (hr : l.Can c s (Icc 0 P)) :
    ∃ C, WP (waveQ s) 0 P l.onTorus C := by
  obtain ⟨_, h, _, hr⟩ := hr
  exact machine_wp hr hP.le (machine_allows hr hs h)

variable [WavePhysicalAPI] [RunAPI]

theorem cycle_synth {P : ℝ} (hP : 0 < P) (hs : 1 ≤ s)
    (hr : l.Can c s (Icc 0 P)) (hn : l.NoDelay) (hy : Regular s y) :
    Regular s (period P s l.onTorus y) ∧
    l.cycle c 0 P (c.cutPair (synthPhase ℝ y)) =
      c.cutPair (synthPhase ℝ (period P s l.onTorus y)) := by
  obtain ⟨_, w⟩ := wp hP hs hr
  obtain ⟨_, w'⟩ := wp hP (by norm_num) hr.ready.can20
  have he : period P s l.onTorus y = period P 20 l.onTorus y := by
    rcases le_total s 20 with h|h
    · exact w'.flow_eq_of_le w (waveWt_mono h) hy.1
    · exact (w.flow_eq_of_le w' (waveWt_mono h) hy.2).symm
  refine ⟨⟨he.symm ▸ w'.flow_bd.maps.ap hy.1, w.flow_bd.maps.ap hy.2⟩, ?_⟩
  rw [he]
  have h := w'.solve hy.1 (pg_valid (fun _ => w'.valid)).zero_mem
  obtain ⟨_, hr'⟩ := hr.ready
  obtain ⟨u, hu, hu'⟩ := WavePhysicalAPI.noDelay_lift hr' hn hP h
  have e := hu' _ (left_mem_Icc.mpr hP.le)
  rw [h.init] at e
  exact (hr.ready.erase.eq_cycle hP hn.aligned hu e).symm.trans
    (hu' _ (right_mem_Icc.mpr hP.le))

/-! ### Step chains and final estimates -/

variable [ParaAPI] [ParaPhysAPI] [PhaseAPI] [StateAPI]

theorem step_synth (hd : D.Good c) (hs : 1 ≤ s) (hr : l.Can c s D.slab) (hn : l.NoDelay)
    (hc : ContDiff ℝ ∞ χ) (hp : TPer χ) (hy : Regular s y) :
    Regular s (D.torStep l s χ y) ∧
    D.masked l c χ (c.cutPair (synthPhase ℝ y)) =
      c.cutPair (synthPhase ℝ (D.torStep l s χ y)) := by
  have hm : Regular s (HP D.stencil D.n D.len y) :=
    ⟨hy.1.sub (fits_avg hy.1 D), hy.2.sub (fits_avg hy.2 D)⟩
  obtain ⟨hm', he⟩ := cycle_synth hd.period hs hr hn hm
  refine ⟨⟨(maps_wall hc hp _).ap hm'.1, (maps_wall hc hp _).ap hm'.2⟩, ?_⟩
  rw [Drum.masked, Drum.step, LinearMap.comp_apply, LinearMap.comp_apply,
    high_synth hr.shop hd hy.1, he]
  exact mask_synth hc hp hr.shop hm'.1

variable (I) in
theorem transfer (st : Stencil 3) (hs : 1 ≤ s) (t : ℝ) :
    ∃ K > 0, Drum.TransferCost I st s t K := by
  obtain ⟨P, hP⟩ := PhaseAPI.props I ℝ
  obtain ⟨K, hK, hk⟩ := StateAPI.cut_bound I st t
  refine ⟨_, mul_pos hK (mul_pos hP.pos hP.pos), ?_⟩
  intro c D l n χ C A x hg he hd hr hc hp hb hx hx' heq
  let y := fun i => chain (fun j => D.torStep (l j) s χ) 0 i (analyzePhase (x 0))
  have hm := (Shop.state_mem.mp hx).2
  have h (i) (hi : i ≤ n) :
      Regular s (y i) ∧ x i = c.erase.cutPair (synthPhase ℝ (y i)) := by
    induction i with
    | zero =>
      simp only [y, chain_self, LinearMap.id_apply, PhaseAPI.synth_analyze hm]
      exact ⟨⟨fits_analyzePhase hm, fits_analyzePhase ⟨_, hx'⟩⟩,
        (Shop.cutPair_of_state hx).symm⟩
    | succ i ih =>
      obtain ⟨hm, he⟩ := ih (Nat.le_of_succ_le hi)
      have e : y (i+1) = D.torStep (l i) s χ (y i) := by
        unfold y; rw [chain_succ _ (Nat.zero_le i)]; rfl
      rw [e, heq i hi, he]
      exact step_synth (c := c.erase) hd hs (hr i hi).2 (hr i hi).1 hc hp hm
  obtain ⟨hn, en⟩ := h n le_rfl
  rw [en, show K * (P * P) * C * A = K * (P * (C * (P * A))) by ring]
  exact hk hg he (mem_synthPhase hn.1 hn.1) (hP.synth hn.1 (hb.ap (hP.analyze hx')))

end

public theorem make [WaveWPAPI] [WaveGenAPI] [WavePhysicalAPI] [RunAPI]
    [ParaAPI] [ParaPhysAPI] [PhaseAPI] [StateAPI] : TransferAPI where
  estimate I _ st s hs := by
    obtain ⟨K, hK, hk⟩ := WavePhysicalAPI.noDelay_estimate I st s hs
    refine ⟨K, hK, ?_⟩
    rintro l c a z C he hz hn ⟨_, hs', _, hr⟩ hw
    exact hk hr hn hz he hs' hw
  mask I _ st s _ _ hc hp := mask I hc hp st s
  mask_fixed := fun hc hp => mask_fixed hc hp
  chain I _ st _ t ht hs := transfer I st (ht.trans hs) t
  decay I _ st s t ht hs := by
    obtain ⟨K, hK, hk⟩ := transfer I st (ht.trans hs) t
    refine ⟨K, hK, ?_⟩
    intro D l c χ α C hd he hi hn hr hc hp hχ hg n x A hx hx'
    let z := fun i : ℕ => (D.step l c ^ i) x
    have z0 : z 0 = x := by simp [z]
    have ze (i : ℕ) : z (i+1) = D.step l c (z i) := by
      unfold z; rw [pow_succ']; rfl
    have hm (i : ℕ) : (c.state 20 0).mem (z i) := by
      induction i with
      | zero => rwa [z0]
      | succ i ih =>
        rw [ze]
        have e : c.state (E := I → ℝ) 20 D.period = c.state 20 0 := by
          unfold Shop.state Shop.Fits Shop.Safe
          rw [hi]
        rw [← e]
        exact hr.ready.can20.cycle_mem hd.period hn.aligned le_rfl (hd.high_mem hr.shop ih)
    rw [mul_assoc K C]
    refine hk (c := c) (n := n) (x := z) hr.shop.erase he hd.erase
      (fun _ _ => ⟨hn, hr.erase⟩) hc hp ?_ (Shop.state_mem_erase (hm 0)) (z0.symm ▸ hx') ?_
    · rw [chain_const, Nat.sub_zero]
      exact hg n
    intro i _
    rw [Drum.masked, LinearMap.comp_apply, ← ze]
    refine (mask_fixed hc hp hr.shop (hm _) ?_).symm
    intro y hy h
    have hinner : y ∈ c.inner 0 := by_contra fun hy' => h (hχ ⟨hy, hy'⟩)
    obtain ⟨⟨h₁, h₂⟩, -⟩ := Shop.state_mem.mp (hm (i+1))
    exact ⟨h₁.2 y hinner, h₂.2 y hinner⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.TransferProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.TransferProof
