module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.Power
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# The bridge network
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## A halo around the recurrent set -/

section

theorem box_radius {p : R3} (hp : p ∈ box 1.1) : -π < p 1 :=
  lt_of_lt_of_le (by linarith [Real.two_le_pi]) (abs_le.mp hp.2).1

theorem box_near {p : R3} {a b : ℝ} (hp : p ∈ box a) (h : a < b) :
    box b ∈ 𝓝 p :=
  (show ContinuousAt (fun x : R3 => x 0) p by fun_prop).eventually (Icc_mem_nhds
    (lt_of_lt_of_le (neg_lt_neg h) hp.1.1)
    (hp.1.2.trans_lt (by gcongr))) |>.and
    ((show ContinuousAt (fun x : R3 => x 1) p by fun_prop).abs.eventually
      (ge_mem_nhds (hp.2.trans_lt h)))

variable {s : Seed} {p : R3}

namespace TwoBridgeRealization
variable (T : TwoBridgeRealization s)

/-- Chart properties we require on our halo. -/
structure Visible (p : R3) : Prop where
  start : p ∈ box 1.1
  endBox : T.tip p ∈ box 0.32
  placed : volumeCoordinates (T.tip p) = Flux.next T.M s.L (volumeCoordinates p)
  plane (v : R3) : v 2 = 0 → fderiv ℝ T.tip p v = s.a • v

theorem tip_shift (p i) :
    T.tip (p + period i) = T.tip p + period (s.d ^ 2 * i) :=
  print_shift ..

theorem visible_congr {q : R3} (h : T.Visible p) (e : volumeCoordinates q = volumeCoordinates p) :
    T.Visible q := by
  have hp := box_radius h.start
  have hq : -π < q 1 := level_volumeCoordinates_inv (by rwa [e, level_volumeCoordinates hp])
  obtain ⟨i, rfl⟩ := (volumeCoordinates_eq_volumeCoordinates hp hq).mp e.symm
  constructor
  · simpa [box] using h.start
  · simpa [T.tip_shift, box] using h.endBox
  · simpa [T.tip_shift, volumeCoordinates_add_period] using h.placed
  · rw [← fderiv_comp_add_right]
    simp_rw [T.tip_shift]
    rw [fderiv_add_const]
    exact h.plane

theorem diff_tip (hp : -π < p 1) : DifferentiableAt ℝ T.tip p := by
  have hd : GevreyAt (fun p => Flux.next T.M s.L (volumeCoordinates p)) p :=
    gevreyAt_const.smul
      ((gevreyAt_const.prodMk (gAt_volumeCoordinates hp)).post (T.setup.bodyMove.gev _))
  apply GevreyAt.differentiableAt
  unfold tip print
  suffices ∀ (f : R3 → R3), GevreyAt f p → GevreyAt
      (fun q => vec (f q 0) (level (f q)) (s.m * q 2 + 0)) p from this _ hd
  intro f hf
  fun_prop

theorem visible_near {x} (hx : x ∈ T.home) :
    ∀ᶠ y in 𝓝 x, ∀ p, volumeCoordinates p = y → T.Visible p := by
  obtain ⟨p, -, rfl⟩ := exists_volumeCoordinates x
  have hp := T.radius_home hx
  rw [← map_nhds_volumeCoordinates hp, eventually_map]
  filter_upwards [box_near (T.box_home hx) (by norm_num : (1 : ℝ) < 1.1),
    (T.diff_tip hp).continuousAt.eventually
      (box_near (T.tip_box hx) (by norm_num : (0.304 : ℝ) < 0.32)),
    T.placed_near hx, T.horizontal_near hx] with q h₁ h₂ h₃ h₄ y e
  exact T.visible_congr ⟨h₁, h₂, h₃, h₄⟩ e

end TwoBridgeRealization

structure Halo (T : TwoBridgeRealization s) (t : Twin) (U : Set R3) : Prop where
  isOpen : IsOpen U
  cover : T.home ⊆ U
  maps : MapsTo (Flux.next T.M s.L) U T.home
  visible {p : R3} : volumeCoordinates p ∈ U → T.Visible p
  warp {x : R3} : x ∈ U → t.M.Warp 1 x t.K t.m t.d

variable {T : TwoBridgeRealization s} {t : Twin} {n : ℕ}

theorem Power.halo (g : Power T n t) : ∃ U, Halo T t U := by
  let S := {x | Flux.next T.M s.L x ∈ T.home ∧ (∀ p, volumeCoordinates p = x → T.Visible p) ∧
    t.M.Warp 1 x t.K t.m t.d}
  refine ⟨interior S, isOpen_interior, ?_,
    fun x hx => (interior_subset hx).1,
    fun hp => (interior_subset hp).2.1 _ rfl,
    fun hx => (interior_subset hx).2.2⟩
  obtain ⟨_, hk, c⟩ := g.slack
  intro x hx
  obtain ⟨l, v, -, -, -, e, w⟩ := c.warp x
  obtain ⟨rfl, rfl⟩ := e hx
  have hc : ContinuousAt (Flux.next T.M s.L) x :=
    (continuousAt_const (y := s.L⁻¹)).smul (T.M.diff 1 x).continuousAt
  exact mem_interior_iff_mem_nhds.mpr ((hc.eventually (mem_interior_iff_mem_nhds.mp
    (T.maps_home hx))).and ((T.visible_near hx).and (warp_near w hk)))

namespace Halo
variable {U} (h : Halo T t U)
include h

theorem shift (hp : volumeCoordinates p ∈ U) : volumeCoordinates (T.tip p) ∈ U := by
  rw [(h.visible hp).placed]
  exact h.cover (h.maps hp)

theorem iter (hp : volumeCoordinates p ∈ U) (m) : volumeCoordinates (T.tip^[m] p) ∈ U := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.shift ih

theorem next (hp : volumeCoordinates p ∈ U) {m} (hm : 0 < m) :
    volumeCoordinates (T.tip^[m] p) ∈ T.home ∧ T.tip^[m] p ∈ box 0.32 := by
  cases m with
  | zero => omega
  | succ m =>
    have v := h.visible (h.iter hp m)
    rw [Function.iterate_succ_apply', v.placed]
    exact ⟨h.maps (h.iter hp m), v.endBox⟩

theorem semiconj (hp : volumeCoordinates p ∈ U) (m) :
    volumeCoordinates (T.tip^[m] p) = (Flux.next T.M s.L)^[m] (volumeCoordinates p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', (h.visible (h.iter hp m)).placed, ih,
      Function.iterate_succ_apply']

theorem horizontal (hp : volumeCoordinates p ∈ U) (m) :
    DifferentiableAt ℝ (T.tip^[m]) p ∧
    ∀ v : R3, v 2 = 0 → fderiv ℝ (T.tip^[m]) p v = s.a ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    have vis := h.visible (h.iter hp m)
    have hd := T.diff_tip (box_radius vis.start)
    rw [Function.iterate_succ', fderiv_comp _ hd ih.1]
    refine ⟨hd.comp _ ih.1, fun v hv => ?_⟩
    rw [ContinuousLinearMap.comp_apply, ih.2 _ hv, map_smul, vis.plane _ hv, smul_smul, pow_succ]

variable (g : Power T n t)
include g

theorem placed (hp : volumeCoordinates p ∈ U) (j) :
    Flux.next (rollPlain t.M t.L j) ((t.L : ℝ) ^ j)
      (volumeCoordinates p) = volumeCoordinates (T.tip^[n * j] p) := by
  rw [Flux.next, Flux.rollPlain_eq g.charge.pos.ne', inv_smul_smul₀ (pow_ne_zero _ g.charge.pos.ne'),
    g.normed_step, h.semiconj hp, Function.iterate_mul]

theorem charge : Charge t.M t.L t.d t.m t.K U := by
  refine ⟨g.charge.scale, ?_, fun x => ?_⟩
  · rw [g.normed_step]
    exact (h.maps.mono_right h.cover).iterate n
  · obtain ⟨_, _, a, b, c, _, w⟩ := g.charge.warp x
    by_cases hx : x ∈ U
    · have hm : (t.d : ℝ) ≤ t.m := by
        rw [g.m, g.d, Nat.cast_pow]
        exact pow_le_pow_left₀ s.d_pos.le s.d_le n
      exact ⟨_, _, le_rfl, hm, rfl, fun _ => ⟨rfl, rfl⟩, h.warp hx⟩
    exact ⟨_, _, a, b, c, fun hy => (hx hy).elim, w⟩

theorem warp_many {x} (hx : x ∈ U) (j) (r) :
    (rollPlain t.M t.L j).Warp r x (t.K ^ j) ((t.m : ℝ) ^ j) ((t.d : ℝ) ^ j) := by
  obtain ⟨_, _, _, _, _, d, w⟩ := (Charge.many (fun _ => t.M) (fun _ => h.charge g) j).warp x
  obtain ⟨rfl, rfl⟩ := d hx
  exact w.congr (Motion.endpoints_const ..)

end Halo

end

/-! ## Uniform bounds in the lifted chart -/

section

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {p : R3}

theorem invSmall {r : ℝ} (hr : 0 < r) : ∀ᶠ C in atTop, C⁻¹ ≤ r :=
  tendsto_inv_atTop_zero.eventually (ge_mem_nhds hr)

theorem box_ctube (hp : p ∈ box 1.1) : p ∈ ctube 6 1.1 := by
  exact ⟨abs_le.mpr (by constructor <;> linarith [hp.1.1, hp.1.2]), hp.2⟩

theorem physical_jets {f : R3 → E} (h : LocallyGevrey f) :
    ∀ᶠ C in atTop, ∀ k p, p ∈ box 1.1 → JetBoundAt k 2 C⁻¹ f (volumeCoordinates p) C := by
  filter_upwards [GevreyOn.eventually_jetOn (fun p _ => h p)
    (compact_volumeCoordinates_image 6 1.1)] with C j k p hp
  exact j k _ (mem_image_of_mem _ (box_ctube hp))

theorem lift_jets {f : R3 → E} (h : LocallyGevrey f) :
    ∀ᶠ C in atTop, ∀ k, JetBoundOn k 2 C⁻¹ (f ∘ volumeCoordinates) (box 1.1) C := by
  have hb : 1.1 < π := by linarith [Real.two_le_pi]
  exact (jetOn_pull_volumeCoordinates h hb).mono fun _ hc k _ hp => hc k _ (box_ctube hp)

variable {k : ℕ} {C P Q l v : ℝ} {f : R3 → E}

theorem normed_jet {M : Motion} {L} (w : M.Warp 1 p P l v)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hf : JetBoundAt k 2 C⁻¹ f (Flux.next M L p) C) :
    JetBoundAt k 2 (C * (P * l))⁻¹ (f ∘ Flux.next M L) p C := by
  have hk : (k : WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) := by
    simp
  have hs : ContDiffAt ℝ k (M 1) p :=
    ((M.smooth.comp ((contDiff_const (c := 1)).prodMk contDiff_id)).of_le hk).contDiffAt
  refine hf.comp' (hs.const_smul L⁻¹) ?_
  unfold Flux.next
  rw [jetSeminorm_const_smul _ hs]
  have hb : (C * (P * l))⁻¹ ≤ (P * l)⁻¹ := by pay [hC, w.one_le, w.one_le_l]
  have hj := w.jetSeminorm_le w.center k (by pay [hC, w.one_le, w.one_le_l]) hb
  pay [hj, hL, hC, w.one_le, w.one_le_l]

end Jets
variable {s : Seed} {T : TwoBridgeRealization s} {t : Twin} {n : ℕ} {U : Set R3} {p : R3}

/-- Endpoints as seen through a gauge, truncated by a mask. -/
def view (t : Twin) (mask f : R3 → ℝ) (j : ℕ) (p : R3) :=
  mask (volumeCoordinates p) * f
    (Flux.next (rollPlain t.M t.L j) ((t.L : ℝ) ^ j) (volumeCoordinates p))

namespace Halo

variable (h : Halo T t U) {mask : R3 → ℝ} (hm : LocallyGevrey mask)
  (hs : tsupport mask ⊆ U)
include h hm hs

theorem view_jets (g : Power T n t) {f : R3 → ℝ} (hf : LocallyGevrey f) :
    ∀ᶠ P in atTop, ∀ j k p,
      JetBoundAt k 2 (1 / (P * t.K ^ j * (t.m : ℝ) ^ j)) (view t mask f j) p P := by
  obtain ⟨C, hC, maskj, circj, fj⟩ := ((eventually_ge_atTop 1).and
    ((lift_jets hm).and ((lift_jets (f := id) (fun _ => gevreyAt_id)).and (physical_jets hf)))).exists
  filter_upwards [eventually_ge_atTop (C ^ 3)] with P hP j k p
  by_cases hp : volumeCoordinates p ∈ tsupport mask
  swap
  · refine ((JetBoundAt.const 0).weaken (by pay [hP, hC])).congr ?_
    filter_upwards [continuous_volumeCoordinates.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hp)] with q hq
    simp [view, hq]
  have hu := hs hp
  have hb := (h.visible hu).start
  have w := h.warp_many g hu j 1
  have jn := normed_jet w (one_le_pow₀ g.charge.scale) hC (f := f) (by
    rw [h.placed g hu]
    exact fj k _ (h.visible (h.iter hu _)).start)
  have jc := circj k _ hb
  refine (((maskj k _ hb).shrink ?_).mul (jn.comp' jc.smooth
    ((jc.taper ?_ ?_).trans ?_))).weaken ?_
  all_goals pay [hP, hC, w.one_le, w.one_le_l]

theorem mask_jets (g : Power T n t) :
    ∀ᶠ C in atTop, ∀ k p, JetBoundAt k 2 (1 / C) (mask ∘ volumeCoordinates) p C := by
  filter_upwards [h.view_jets hm hs g (f := fun _ => 1) (fun _ => gevreyAt_const)] with C j k p
  unfold view at j
  simpa [Function.comp_def] using j 0 k p

end Halo

end

/-! ## Lighting the bridge network -/

variable {s : Seed} {T : TwoBridgeRealization s} {t : Twin} {k n : ℕ}

/-- A compactly lit subregion and surrounding halo. -/
structure Lamp (T : TwoBridgeRealization s) (t : Twin) where
  U : Set R3
  halo : Halo T t U
  heat : R3 → ℝ
  fog : R3 → ℝ
  gev : LocallyGevrey heat
  bound (p) : heat p ∈ Icc 0 1
  core {p : R3} : p ∈ T.home → heat p = 1
  supp : tsupport heat ⊆ U
  fog_gev : LocallyGevrey fog
  fog_supp : tsupport fog ⊆ U
  on {p : R3} : p ∈ tsupport heat → fog p = 1

theorem Power.lamp (g : Power T n t) : Nonempty (Lamp T t) := by
  obtain ⟨_, h⟩ := g.halo
  obtain ⟨_, hg, hk, hs, hb, hc⟩ := exists_gev_cutoff T.compact_home h.isOpen h.cover
  obtain ⟨_, fg, _, fs, _, fc⟩ := exists_gev_cutoff hk h.isOpen hs
  exact ⟨⟨_, h, _, _, hg, hb, hc.self_of_nhdsSet _, hs, fg, fs, fc.self_of_nhdsSet _⟩⟩

namespace Lamp
variable (l : Lamp T t) {p : R3}

def ward : Ward where
  warm := l.heat ∘ volumeCoordinates
  spine j p :=
    vec (view t l.fog (fun q => q 0) j p) (view t l.fog level j p)
      ((t.m : ℝ) ^ j * p 2)

theorem zone_home (hp : volumeCoordinates p ∈ T.home) : p ∈ l.ward.zone := by
  change 0 < l.heat (volumeCoordinates p)
  rw [l.core hp]
  norm_num

theorem open_zone : IsOpen l.ward.zone :=
  isOpen_lt continuous_const (l.gev.continuous.comp continuous_volumeCoordinates)

theorem zone_mem (hp : p ∈ l.ward.zone) : volumeCoordinates p ∈ tsupport l.heat :=
  subset_tsupport _ (show 0 < l.heat (volumeCoordinates p) from hp).ne'

theorem ok (hp : p ∈ l.ward.zone) : volumeCoordinates p ∈ l.U := l.supp (l.zone_mem hp)

theorem shift (j p i) :
    l.ward.spine j (p + period i) = l.ward.spine j p + (t.m : ℝ) ^ j • period i := by
  apply vec_ext <;> simp [ward, view, volumeCoordinates_add_period, mul_add]

variable (g : Power T n t)
include g

theorem exact_tip (hp : p ∈ l.ward.zone) (j) :
    l.ward.spine j p = T.tip^[n * j] p := by
  have he := level_volumeCoordinates
    (box_radius (l.halo.visible (l.halo.iter (l.ok hp) (n * j))).start)
  apply vec_ext
  · simp [ward, view, l.on (l.zone_mem hp), l.halo.placed g (l.ok hp)]
  · simp [ward, view, l.on (l.zone_mem hp), l.halo.placed g (l.ok hp), he]
  · simp [ward, g.m, pow_mul]

theorem base (hp : p ∈ l.ward.zone) : l.ward.spine 0 p = p := by
  rw [l.exact_tip g hp, mul_zero]
  rfl

theorem next (hp : p ∈ l.ward.zone) {j} (hj : 0 < j) : l.ward.spine j p ∈ l.ward.heart := by
  rw [l.exact_tip g hp]
  obtain ⟨home, b⟩ := l.halo.next (l.ok hp) (mul_pos g.pos hj)
  refine ⟨l.core home, ?_⟩
  unfold box at b
  rw [show (4 : ℝ) + 0.32 = 4.32 by norm_num] at b
  exact b

theorem spine : ∀ᶠ P in atTop, ∀ j, l.ward.Spine t j P := by
  filter_upwards [l.halo.view_jets l.fog_gev l.fog_supp g
      (f := fun q => q 0) (fun _ => by fun_prop),
    l.halo.view_jets l.fog_gev l.fog_supp g (fun _ => gAt_level)] with P hx hy j
  refine {
    jet := ?_
    shift := l.shift j
    longitude := fun _ => rfl
    horizontal := ?_
    placed := ?_
    heart := fun hj _ hp => l.next g hp hj
    base := by rintro p hp rfl; exact l.base g hp
    warp := fun _ hp => l.halo.warp_many g (l.ok hp) j }
  · intro k p i hi
    fin_cases i
    · exact hx j k p
    · exact hy j k p
    · exact (hi rfl).elim

  · intro p hp v hv
    have e : l.ward.spine j =ᶠ[𝓝 p] T.tip^[n * j] := by
      filter_upwards [l.open_zone.mem_nhds hp] with q hq using l.exact_tip g hq j
    rw [e.fderiv_eq, (l.halo.horizontal (l.ok hp) _).2 v hv, pow_mul]
    simp [Seed.a, Twin.scale, g.b, g.d, inv_pow, mul_pow]
  · intro p hp
    rw [l.exact_tip g hp, ← l.halo.placed g (l.ok hp), Flux.next,
      smul_inv_smul₀ (pow_ne_zero _ g.charge.pos.ne')]

omit g in
theorem home_room (T : TwoBridgeRealization s) (b) (hp : p ∈ ctube 1 1) :
    volumeCoordinates (Twin.location b + p) ∈ T.home := by
  obtain ⟨σ, hs, e⟩ := locations b
  exact T.room_home hs (by simpa [e])

theorem traverse : l.ward.Traverse t := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp T.traverse
  refine ⟨T.r, _, hr, fun p hp => ?_⟩
  obtain ⟨home, dir⟩ := h hp
  refine ⟨l.zone_home home, fun j => ?_⟩
  rw [g.m, ← pow_mul, l.exact_tip g (l.zone_home home)]
  constructor
  · intro hz
    have := dir (-1) (by norm_num) (n * j) (by linarith)
    rw [pole_left, sub_zero] at this
    exact ctube_mono (by norm_num) (by norm_num) this
  · intro hz
    rw [← pole_right]
    exact ctube_mono (by norm_num) (by norm_num) (dir _ abs_one _ (by rwa [one_mul]))

theorem law (h : t.Law k) : ∀ᶠ P in atTop, l.ward.Law t P := by
  obtain ⟨r, hr, mark⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h.mark
  filter_upwards [h.move.eventually_bounded h.gev ⟨_, isCompact_closedBall .., h.supp⟩,
    invSmall hr,
    l.halo.mask_jets l.gev l.supp g, l.spine g] with P hB hr hj hs
  refine ⟨hB.1, ?_, hj, fun _ => l.bound _, ?_,
    fun _ _ hp => l.core (home_room T _ hp), ?_, hs⟩
  · intro z hz
    rw [one_div] at hz
    exact mark (by simpa using hz.trans hr)
  · simp [ward, volumeCoordinates_add_period]
  · intro p hp
    have := (l.halo.visible (l.ok hp)).start
    norm_num [box] at this ⊢
    exact this

end Lamp

theorem TwoBridgeRealization.ward (T : TwoBridgeRealization s) (h : Ready s k) :
    ∃ (t : Twin) (w : Ward),
      t.Law k ∧ (∀ᶠ P in atTop, w.Law t P) ∧ w.Traverse t ∧
        ∀ p, volumeCoordinates p ∈ T.home → w.warm p = 1 := by
  obtain ⟨_, _, g⟩ := T.power h
  obtain ⟨l⟩ := g.lamp
  exact ⟨_, _, g.law h, l.law g (g.law h), l.traverse g, fun _ hp => l.core hp⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.exists_traversal
    (k : ℕ) :
    ∃ (t : Twin) (w : Ward) (P : ℝ), t.Law k ∧ w.Law t P ∧ w.Traverse t := by
  obtain ⟨s, h, hv⟩ := ready k
  obtain ⟨T⟩ := s.rig hv
  obtain ⟨_, _, ht, hw, htr, -⟩ := T.ward h
  obtain ⟨_, hw⟩ := hw.exists
  exact ⟨_, _, _, ht, hw, htr⟩

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
