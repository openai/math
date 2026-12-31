module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPastStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

/-!
# Exterior plant: escape and cooling

We verify coefficient conditions for the auxiliary machine (on its
entire extension), and the thermal bound at reference on exterior
support. The latter is the sharp redshift estimate; we even have some
exponential decay.

Two geometric facts enable the cooling. Rays trapped on this support
see the actual undamped transport coefficients, since the support
constraint at seams forces continuous-time avoidance of the inner yard.
And any bridge over the seam is off this support: chamber lifetime puts
it at nonpositive gap, and it is spatially distinct there from the tip.
Thus no bridge test limits the thermal gain.

The other input for stability is exclusion of slowly growing ancient
solutions (`empty`). This uses reference seam theory: survival along
forward chamber paths is concentrated where the data vanish, and we
obtain exact evolution agreement on the supported seam data.

Finally the ordinary Ha stability estimates verify the reactor
conditions for correction, and give the auxiliary machine guarantees;
in particular, its resolvent even under perturbation — due to true
exponential stability.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.RealArith
  SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter _root_.Set Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching.Bichar Branching.Gear SmoothBranching.Gear

/-! ## Chords of a complete ray -/

lemma ray_chord [Lor.PathCalc] {g : Met} {U : Set (V 4)} {z : Phase} {t t' : ℝ}
    (h : ∀ r, Through g U 0 z r) (hle : t ≤ t') :
    (Lor.ofSlice g).Causal U (tx t (ray g 0 z t).1) (tx t' (ray g 0 z t').1) := by
  refine Lor.Causal.of_deriv (q := fun t => tx t (ray g 0 z t).1) hle
    (fun t _ => (h t).lives.base_deriv.differentiableAt)
    (fun t _ => (h t).mem t right_mem_uIcc) fun t _ => ?_
  rw [(h t).lives.base_deriv.deriv]
  exact tang_causal (h t).lives.finish.1.sliced (h t).lives.finish.2

namespace Plant

variable {θ : Turf} {s : Plant θ}

structure Powered (s : Plant θ) [Cusp.Engine] [Tracks] [Climate] : Prop
    extends s.Root, s.Seam where
  top : High s.boiler.top 1 s.a

/-- Regularity ample for the auxiliary exterior inverses. -/
@[upar_def] def space (θ : Turf) : ℝ := θ.S + θ.B

def ps (γ : ℕ) (z : Ten ℝ) : Mat 4 4 := Reduced.psym (clipValue γ z)

lemma ps_engine (t : Field4) (x : V 4) :
    ((s.engine t).lc.uncurry x).a = ps s.guard (t x) := by
  rw [engine_lc]; rfl

lemma ps_cd [ClipAPI] (γ : ℕ) : ContDiff ℝ ∞ (ps γ) :=
  contDiff_iff_contDiffAt.mpr fun x => Reduced.psym_cd (ClipAPI.clips γ).cd.contDiffAt
    ((ClipAPI.clips γ).good x)

lemma ps_good [ClipAPI] (γ : ℕ) (z : Ten ℝ) : WJ.GoodA (ps γ z) :=
  ((ClipAPI.clips γ).good z).goodA

lemma engine_regular [ClipAPI] {t : Field4} (ht : ContDiff ℝ 1 t) :
    (Lor.ofSlice (s.engine t).g).Regular 1 univ := by
  rw [engine_metric]
  unfold Reactor.optic
  rw [Ground.uncurry_curry]
  refine Lor.regular_ofSlice (fun x _ => ?_) isOpen_univ
    ((((ps_cd s.guard).of_le (by simp)).comp ht).matrix_inv
      (fun x => (ps_good s.guard (t x)).1.det_ne)).contDiffOn
  change Sliced (ps _ _)⁻¹
  have hg := ps_good s.guard (t x)
  exact ⟨hg.1.inv, by rw [hg.1.inv_inv, hg.2]; norm_num⟩

variable [Cusp.Engine] [Tracks] [Climate]

namespace Powered

variable (h : s.Powered) {u : ℝ}
include h

lemma power_high : High (power θ) 1 s.a := h.top.of_le (Nat.le_add_right _ _)

lemma power_lb : 300000 ≤ power θ := by
  unfold power; have := h.S; omega

lemma space_lb : Machine.threshold ≤ space θ := by
  unfold Machine.threshold; upar at h.valid.tower

lemma space_room : space θ + 20 ≤ power θ := by upar at h.valid.tower

/-! ## Labels -/

lemma label_of {t : Field4}
    (hi : (Ground.Iso (power θ) univ).mem (Ground.curry t)) (ht : Tiled t)
    (hp : Function.Periodic t (tx s.P 0)) :
    Label (mute s.τ.scene) s.P (power θ) (Ground.curry t) where
  level := h.power_lb
  one := h.one
  shape := mute.shape (h.shape _)
  period := mute.periodic h.on.studio.periodic
  iso := hi
  per := tiled_curry.mpr ht
  periodic a := funext fun x => by
    simpa only [Ground.curry, ← tx_add, add_zero] using hp (tx a x)

lemma label [StencilOuterAPI] :
    Label (mute s.τ.scene) s.P (power θ) (Ground.curry s.a) :=
  h.label_of (ev_const.mp h.power_high.iso.mem) h.a_tiled h.a_echo

section

variable {c : Hy View} {t : Hy Field4}

lemma high (ht : s.Tested c t) : High (power θ) 1 t :=
  h.power_high.of_gap (ht.gap.mono σ_small.bound)

variable [LabelAPI]

lemma labels (ht : s.Tested c t) :
    Ev ((s.engine t).Established s.P (space θ)) :=
  filter_all _ => ((h.label_of ¡((h.high ht).iso.mem) ¡ht.tiled ¡ht.echo).established
    s.guard h.space_lb h.space_room).free

variable [StencilOuterAPI]

lemma established : (s.engine s.a).Established s.P (space θ) :=
  (h.label.established s.guard h.space_lb h.space_room).free

lemma reel : Reel s.P (s.engine s.a).w :=
  ⟨h.established.region, h.established.w_periodic⟩

lemma similar (ht : s.Tested c t) :
    (s.engine s.a).Similar (space θ) (s.engine t) :=
  (h.label.similar s.guard h.space_lb h.space_room
    ⟨.of_forall h.label.shape, .of_forall ⟨rfl, rfl, rfl, rfl⟩, Furnace.sheet_self ..⟩
    (ht.gap.iso_tiny σ_small) (ht.tiled.mono tiled_curry.mpr)).free

variable [ClipAPI]

lemma calm (ht : s.Tested c t) (x : Hy (V 4)) : Calm (s.engine t) x := by
  refine ⟨High.of_iso ((h.similar ht).lc_bound h.established).cake_iso (by decide) x, ?_⟩
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp (h.high ht x).val)
  obtain ⟨z, hz⟩ := exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)
  simp only [ps_engine]
  exact ⟨_, ps_good _ z, hz.map (ps_cd _).continuous.continuousAt⟩

variable [PanelAPI] [MoldStencilAPI] [MoldAPI]

omit [LabelAPI] in
lemma fits_test (ht : s.Tested c t) (hu : u ∈ levels) :
    Ev ((s.engine t).Fit (shop (wd s.N c u))) :=
  (h.runs ht hu).mono fun r =>
    ⟨r.good, r.out, r.past, fun i hi => (Nat.not_lt_zero i hi).elim⟩

omit [LabelAPI] in
lemma fits_ref (hu : u ∈ levels) :
    (s.engine s.a).Fit (shop (s.yard u)) :=
  ev_const.mp (h.fits_test h.tested_ref hu)

lemma quiet (ht : s.Tested c t) (hu : u ∈ levels) :
    ∃ C : Hy ℝ, C ≲ 1 ∧ Ev (Quiet s.P (shop (wd s.N c u)) (space θ) C (s.engine t)) := by
  obtain ⟨C, hC⟩ := (h.similar ht).regular h.established (h.fits_test ht hu)
  refine ⟨C, .const _, ?_⟩
  filter_upwards [hC, h.labels ht, h.runs ht hu] with _ e l r
  exact ⟨rfl, rfl, rfl, l.period, fun t => Cake_mem_per l.lc t trivial,
    fun _ => l.layout.good _ _, r.periodic, e⟩

end

/-! ## Transport agreement -/

lemma agrees [StencilOuterAPI] [ClipAPI] {x : V 4}
    (hx : sp x ∈ ki) (hl : x ∉ s.low) :
    (s.engine s.a).lc.uncurry x = (s.τ.scene.lc s.τ.u).uncurry x := by
  rw [engine_lc]; exact (h.a_relay hx hl).lc

lemma jet_pair [StencilOuterAPI] [ClipAPI] {x : V 4}
    (hx : sp x ∈ ki) (hl : x ∉ s.low) :
    JetPair (s.engine s.a).w (s.τ.scene.lc s.τ.u) x := by
  refine ⟨congrArg WJ.LC.a (h.agrees hx hl), ?_,
    congrArg (fun c => c.toComplex.b) (h.agrees hx hl)⟩
  apply eq_closure (h.closure_porch hx hl)
  · change ContinuousAt (fderiv ℝ (fun x => ((s.engine s.a).lc.uncurry x).a)) x
    simp only [ps_engine]
    exact (((ps_cd _).of_le (by decide)).comp h.a_cd).contDiffAt.continuousAt_fderiv
      (by decide)
  · exact (Reduced.psym_cd h.b_cd.contDiffAt (h.on.studio.good _ _ hx)).continuousAt_fderiv
      (by decide)
  · intro y hy
    apply EventuallyEq.fderiv_eq
    filter_upwards [(exterior_open _).eventually_mem hy] with z hz
    exact congrArg WJ.LC.a (h.agrees (show rad (sp z) ≤ 0.133 from le_of_lt hz.1)
      (fun hh => hz.2 (subset_closure hh)))

end Powered

/-- The sky support will use a compact footprint excluding a seam slice. -/
def margin (s : Plant θ) (u : ℝ) : Set (V 3) :=
  disk \ (tx 0 ⁻¹' (s.yard u))

namespace Powered

variable (h : s.Powered) {u : ℝ}
include h

lemma margin_compact (hu : u ∈ levels) : IsCompact (s.margin u) :=
  compact_disk.diff ((h.room hu).isOpen.preimage (continuous_const.tx continuous_id))

lemma seam_mem (n : ℤ) (x : V 3) :
    tx (n*s.P) x ∈ s.yard u ↔ tx 0 x ∈ s.yard u := by
  have p : Function.Periodic (fun t => tx t x ∈ s.yard u) s.P := by
    rw [← h.period]
    intro t
    simpa only [← tx_add, add_zero] using propext (h.poised.wedge_periodic h.built u 0 (tx t x))
  simpa [zsmul_eq_mul] using Iff.of_eq (p.zsmul n 0)

section
variable [ClipAPI] [StencilOuterAPI]

lemma basin [PanelAPI] : Basin (s.engine s.a).g disk := by
  refine basin_disk.mpr (Or.inl fun x hx => ?_)
  simpa using h.efflux.temporal x (mem_singleton_iff.mpr hx)

variable [Lor.PathTheory] [Lor.PushAPI] [MoldAPI]

lemma yard_past (hu : u ∈ levels) :
    (Lor.ofSlice (s.engine s.a).g).PastSet univ (s.yard u) :=
  Lor.pastSet_of_pastStep_closure (engine_regular (h.a_cd.of_le (by decide)))
    ((h.room hu).interior_closure h.fit.pos) (fun _ hx => (h.yard_step hu hx.2).2)

/-- All along any complete ray with this seam support. -/
lemma captive [PanelAPI] (hu : u ∈ levels) {z : Phase}
    (hz : Captive s.P (s.engine s.a).g disk (He.inflate (s.margin u)) z) (t : ℝ) :
    JetPair (s.engine s.a).w (s.τ.scene.lc s.τ.u)
      (tx t (ray (s.engine s.a).g 0 z t).1) := by
  have disk_mem (t) : sp (tx t (ray (s.engine s.a).g 0 z t).1) ∈ disk :=
    interior_subset ((hz.through t).mem t right_mem_uIcc)
  apply h.jet_pair (disk_mem t)
  intro hl
  obtain ⟨n, hn⟩ := exists_int_lt (t/s.P)
  have c := ray_chord hz.through ((lt_div_iff₀ h.pos).mp hn).le
  have hd := h.yard_past hu (c.mono (subset_univ _)) (h.low_sub hu hl)
  refine h.basin.not_inflate sdiff_subset ?_ ?_ (hz.seam n)
  · simpa only [sp_tx] using disk_mem (n * s.P)
  · exact fun hx => hx.2 ((h.seam_mem n _).mp hd)

end

/-! ## Exterior lifetime and exclusion of bridges -/

lemma lifetime [MoldAPI] {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ, ∀ x y : V 4, δ ≤ s.R.h.gap x →
      (Lor.ofSlice s.τ.I).Causal (sp ⁻¹' ki) x y → y 0 - x 0 ≤ T := by
  have approx (x : Hy (V 4)) (hx : Ev (sp x ∈ ki)) : Approx s.R s.τ.I x := by
    refine ⟨tiny_iff.mpr ((Near.const _).congr ?_), .of_forall (Reduced.decode_sym _)⟩
    exact hx.mono fun hx => by rw [h.metric _ hx, sub_self]
  obtain ⟨T, _, _, he⟩ := h.ok.lifetime (U := sp ⁻¹' ki) hd (.of_forall
    (fun hx => h.mem_chamber.mpr hx)) approx
  exact ⟨T, fun x y h c => (ev_const.mp he x y h c).2⟩

lemma loop_gap [Lor.PathCalc] [MoldAPI] {z : Phase} (hz : Loop s.P s.τ.I z 0) :
    s.R.h.gap (tx 0 z.1) ≤ 0 := by
  by_contra! hp
  obtain ⟨T, hT⟩ := h.lifetime hp
  obtain ⟨t, ht⟩ := exists_gt (max T 0)
  have c := ray_chord hz.through (max_lt_iff.mp ht).2.le
  rw [ray_self] at c
  have := hT _ _ le_rfl (c.mono (preimage_mono interior_subset))
  exact (max_lt_iff.mp ht).1.not_ge (by simpa using this)

variable {r : Rack} [ClimateAPI]

lemma gap [Lor.PathCalc] [MoldAPI] [EnclosureAPI] (hu : u ∈ levels) (hr : s.τ.Mellow r) :
    ∀ z ∈ r.bridges s.τ.I, He.sky z ∉ He.inflate (s.margin u) := by
  apply hr.warm.sky_gap sdiff_subset
  intro z hz he
  apply he.2
  apply h.low_sub hu
  refine h.built.covers _ (h.loop_gap (hr.warm.bridge hz)) (fun eq => ?_)
  apply (hr.warm.enclosure.choose_spec.laws.disjoint z hz).1
  simpa only [sp_tx, tx_zero] using! h.tip_of_zero eq

/-! ## Thermal bound -/

lemma rate (hr : s.τ.Mellow r) {j : ℝ} (hj : θ.S ≤ j) :
    1 - s.τ.rates.κ * (j - 1/2) < -10 * s.τ.γ := by
  obtain ⟨hk, hp⟩ := And.intro hr.warm.laws.positive hr.warm.laws.planned
  have hplan : s.τ.rates.κ⁻¹ + 10 * θ.α^9 < j - 1/2 := by
    have big : θ.Splan + (θ.S : ℝ)⁻¹ + 10 * θ.α^9 ≤ θ.S := by upar at h.valid.tower
    rarith [big, hj, (abs_lt.mp hp).2]
  have hi := mul_lt_mul_of_pos_right hplan hk
  rw [add_mul, inv_mul_cancel₀ hk.ne'] at hi
  unfold Take.γ
  rarith [hi]

variable [ThermostatAPI] [ThermalLaw]

lemma rated (hr : s.τ.Mellow r) :
    Rated s.P disk s.τ.I (s.τ.scene.lc s.τ.u) 1 := by
  have season : Season s.τ.scene s.P s.τ.u disk :=
    ⟨h.shape _, h.on.studio.periodic,
      h.on.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower), h.on.period, compact_disk⟩
  exact (season.rates hr.dry (congrArg Scene.paint h.on.shrink)
    hr.warm.zephyr (by upar at h.valid.tower) (by norm_num) le_rfl).1

variable [Lor.PathTheory] [Lor.PushAPI] [LabelAPI] [ClipAPI]
  [StencilOuterAPI] [MoldAPI] [PanelAPI] [MoldStencilAPI]
  [EnclosureAPI] [CoolingAPI] [He.RenewalAPI]

lemma cold (hu : u ∈ levels) {j α : ℝ} (hj : θ.S ≤ j) (ha : -10 * s.τ.γ ≤ α) :
    He.Cold s.P (s.engine s.a).w j
      (He.inflate (closure (shop (s.yard u)).out \ (shop (s.yard u)).inner 0)) α := by
  obtain ⟨r, hr⟩ := h.heat
  have hhalf : (1/2 : ℝ) ≤ θ.S := by upar at h.valid.tower
  apply (h.runs_ref hu).good.cold_panel (K := s.margin u)
  · rintro x ⟨⟨hx, hy⟩, hc⟩
    refine ⟨(mem_copies ?_ hc).mp (closure_ballI ▸ hx), fun he => hy ?_⟩
    · intro y hy
      exact (norm_le_rad y).trans_lt (lt_of_le_of_lt (show rad y ≤ 0.133 from hy) (by norm_num))
    · simpa [inner] using inner_subset (D := s.yard u) he
  · exact He.RenewalAPI.cold_of_captured h.one h.reel.regular
      (hr.warm.trim (h.rated hr) h.reel h.basin
        (He.compact_inflate (h.margin_compact hu)) (He.inflate_mono sdiff_subset)
        (fun _ hz => h.captive hu hz) (hhalf.trans hj) ((h.rate hr hj).trans_le ha)
        (Or.inr (h.gap hu hr)))

end Powered

/-! ## Seam comparison

For undriven seam evolution, data supported off the yard stay
silent there; in particular all slot playback vanishes. The chamber
evolution then also solves our projected machine with no feedback.
Thus seam evolution on the embedded data intertwines the machine
cycle.

No past data here can resist decay, by the Ward theorem (lifetime).
-/

omit [Cusp.Engine] [Tracks] [Climate] in
lemma chamber_eq : Life.chamber = sp ⁻¹' ki := by
  ext
  simp [Life.chamber, Geometry.shell, ki, rad_nonneg]

namespace Powered

variable (h : s.Powered) {u : ℝ}
include h

lemma clear : Life.Clear s.τ := ⟨h.on.toBasic, h.off⟩

lemma ward [MoldAPI] [StencilOuterAPI] [ClipAPI] (hu : u ∈ levels) :
    Life.Ward s.τ s.width (s.yard u) univ where
  pos := h.fit.pos
  roomy := h.room hu
  inside _ hx _ := by rw [chamber_eq]; exact h.wd_small (abs_level hu) hx
  step _ hx _ := (h.yard_step hu hx).1
  hears _ hx _ := subset_closure (h.low_sub hu (h.locus (Or.inl hx)))
  sees _ _ := closure_mono (h.low_sub hu) (h.closure_of_zero (h.coord_tip _))

lemma life [MoldAPI] (hu : u ∈ levels) : Life.Lifetime s.τ (s.yard u) := by
  intro D ho hD
  let K := ki \ D
  let f := fun x => s.R.h.gap (tx 0 x)
  have pos : ∀ x ∈ K, 0 < f x := fun x hx => lt_of_not_ge fun hn =>
    hx.2 (hD (closure_mono (h.low_sub hu) (h.covers hn)))
  have cont : ContinuousOn f K := by
    intro x hx
    have r := h.ok.setting.valid.radGraph_reg
    have hs : sp (tx 0 x) ≠ 0 :=
      fun e => (pos x hx).asymm (r.eventually_neg_axis trivial e).self_of_nhds
    exact ((r.cd_gap trivial hs).continuousAt.comp
      (continuous_const.tx continuous_id').continuousAt).continuousWithinAt
  have compact : IsCompact K := compact_disk.diff ho
  obtain ⟨δ, hd, low⟩ := compact.exists_forall_le' cont pos
  obtain ⟨T, hT⟩ := h.lifetime hd
  obtain ⟨N, hN⟩ := exists_nat_gt (max T 0)
  obtain ⟨hN, hN'⟩ := max_lt_iff.mp hN
  refine ⟨N, by exact_mod_cast hN', fun x y hx hy c => ?_⟩
  rw [chamber_eq] at c
  by_contra hn
  have l := low (sp x) ⟨c.left_mem, hn⟩
  dsimp only [f] at l
  rw [← hx, tx_sp] at l
  have := hT x y l c
  rw [hx, hy, sub_zero] at this
  exact hN.not_ge ((le_mul_of_one_le_right hN'.le h.one).trans this)

end Powered
end Plant

open Branching.Ground SmoothBranching.Ground

open SmoothBranching.Green in
lemma half_past {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {A : Module.End ℝ E} {r : ℝ} {x : ℤ → E}
    (hp : p.Valid) (hx : (past p r).mem x) (he : ∀ n < 0, x (n+1) = A (x n)) :
    x 0 ∈ Past p A r := by
  let y := fun n : ℤ => if n < 0 then x n else A^[n.toNat] (x 0)
  have e (n) (hn : n ≤ 0) : y n = x n := by
    rcases hn.lt_or_eq with h | rfl
    · simp [y, h]
    · simp [y]
  obtain ⟨C, hx⟩ := hx
  refine (mem_past hp).mpr ⟨y, ⟨C, ?_⟩, homogeneous_iff.mpr (fun n => ?_), e 0 le_rfl⟩
  · refine ⟨hx.1, fun n hn => ?_⟩
    rw [e n hn]; exact hx.2 n hn
  · by_cases hn : n < 0
    · rw [e _ (by omega), e _ hn.le, he n hn]
    · simp only [y, ite_eq_right hn, ite_eq_right (by omega : ¬ n+1 < 0),
        show (n+1).toNat = n.toNat + 1 by omega, Function.iterate_succ_apply']

/-! ## Small analytic adapters -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {u : Ground E}

lemma interior_times {z : V 4} (hab : a < b) (hz : z 0 ∈ Icc a b) :
    z ∈ closure {y : V 4 | y 0 ∈ Ioo a b} := by
  rw [← closure_Ioo hab.ne] at hz
  rw [← tx_sp z]
  exact MapsTo.closure (f := fun t => tx t (sp z)) (fun _ h => h)
    (continuous_id'.tx continuous_const) hz

lemma bounded_slab (hab : a < b) {f : V 4 → ℝ} (cont : ∀ z, z 0 ∈ Icc a b → ContinuousAt f z)
    (shifted : ∀ y, y 0 ∈ Ioo a b → ∀ i, f (tx (y 0) (sp y + Micro.grid i)) = f y) :
    ∃ C, ∀ z, z 0 ∈ Icc a b → f z ≤ C := by
  have hc : IsCompact (Icc a b ×ˢ cube) := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨C, hC⟩ := hc.bddAbove_image (f := fun p : ℝ × V 3 => f (tx p.1 p.2))
    (fun p hy => ((cont (tx p.1 p.2) hy.1).comp (f := fun p : ℝ × V 3 => tx p.1 p.2)
      (continuous_fst.tx continuous_snd).continuousAt).continuousWithinAt)
  refine ⟨C, fun z hz => ?_⟩
  have hz' := interior_times hab hz
  by_contra! hh
  obtain ⟨y, hy, hg⟩ := ((mem_closure_iff_frequently.mp hz').and_eventually
    ((cont z hz).eventually (lt_mem_nhds hh))).exists
  obtain ⟨i, hi⟩ := exists_grid_cube (sp y)
  have hs : f (tx (y 0) (sp y + Micro.grid i)) ≤ C :=
    hC ⟨(y 0, _), ⟨Ioo_subset_Icc_self hy, hi⟩, rfl⟩
  exact (not_lt.mpr hs) ((shifted y hy i).symm ▸ hg)

lemma iso_slab (hab : a < b) {k : ℕ} (hu : u.Class k (Icc a b)) (hp : u.Per (Icc a b)) :
    (Iso k (Icc a b)).mem u := by
  have cont (z) (hz : z 0 ∈ Icc a b) : ContinuousAt (jnorm k u.uncurry) z :=
    (hu.at hz).continuousAt_jnorm
  obtain ⟨C, hC⟩ := bounded_slab hab cont (by
    intro y hy i
    rw [show tx (y 0) (sp y + Micro.grid i) = y + shift i by
      simpa using! tx_add (y 0) 0 (sp y) (Micro.grid i), ← jnorm_comp_add_right]
    apply jnorm_congr
    filter_upwards [(continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hy)]
      with z hz
    simpa [shift, sp_add, Ground.uncurry] using hp (z 0) (Ioo_subset_Icc_self hz) (sp z) i)
  exact ⟨max C 0, (Iso_jnorm_iff (.Icc hab) hu).mpr
    ⟨le_max_right .., fun _ hz => le_max_of_le_left (hC _ hz)⟩⟩

lemma wave_slab [FiniteDimensional ℝ E] [RegAPI] (hab : a < b)
    (hu : u.Class 21 (Icc a b)) (hp : u.Per (Icc a b)) :
    (Wave 20 (Icc a b)).mem u ∧ u.dt.Per (Icc a b) ∧ u.j2.Per (Icc a b) := by
  obtain ⟨_, he⟩ := iso_slab hab hu hp
  obtain ⟨_, _, iso⟩ := Iso_tri (E := E) 20
  have h := iso he hp
  norm_num only [Nat.cast_ofNat] at h
  have hc : u.Class 1 (Icc a b) := hu.of_le (by decide)
  have hd := Tri_ws_zero (Tri_dt (j := 19) h hc (.Icc hab))
  exact ⟨⟨_, WS_valid.nonneg hd, hc, fun _ ht =>
    ⟨WS_apply (Tri_ws_zero h) ht, WS_apply hd ht⟩⟩, WS_per hd, WS_per
      (Tri_ws_zero (Tri_j2 (j := 18) h (hu.of_le (by decide)) (.Icc hab)))⟩
end

local notation "U" => Ground (Ten ℝ)
local notation "Pair" => Ground.Phase (Ten ℝ)

/-- Flatness on an open region through either end of a slab. -/
lemma flat_inner {u : U} {D : Set (V 4)} {a b : ℝ}
    (hab : a < b) (ho : IsOpen D) (hu : u.Class 2 (Icc a b))
    (hz : ∀ t ∈ Icc a b, ∀ x, tx t x ∈ D → u t x = 0) {t x}
    (ht : t ∈ Icc a b) (hx : tx t x ∈ D) :
    u.j2 t x = 0 := by
  have he : EqOn u.uncurry 0 (D ∩ {z | z 0 ∈ Ioo a b}) := by
    intro z hz'
    exact hz (z 0) (Ioo_subset_Icc_self hz'.2) (sp z) (by rw [tx_sp]; exact hz'.1)
  suffices u.j2.uncurry (tx t x) = 0 by simpa [Ground.uncurry] using this
  rw [Ground.uncurry_j2]
  rw [j2_closure (ho.inter (isOpen_Ioo.preimage (continuous_apply 0))) _
    (hu _ ht x) contDiffAt_const he]
  · exact Prod.ext (Prod.ext rfl (funext fun _ => pd_zero))
      (funext fun i => funext fun j => pds_zero (l := [i, j]))
  · exact mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp
      (interior_times hab (z := tx t x) ht)).and_eventually (ho.eventually_mem hx)).mono
      fun _ h => ⟨h.2, h.1⟩)

lemma replicate_blank {E : Type} [Zero E] {v : V 3 → E} (hp : Micro.TPer v)
    {t} {D : Set (V 4)} (h : ∀ x, tx t x ∈ D → v x = 0) :
    ∀ x ∈ replicate D t, v x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_replicate.mp hx
  rw [← hp x i]; exact h _ hi

lemma state_blank [MoldStencilAPI] {ε : ℝ} {D : Set (V 4)}
    (he : 0 < ε) (hr : Roomy ε D) {p : Pair} {j C : ℝ}
    (hp : (shop D).state j 0 p C) : Life.PairZero D 0 p := by
  rintro x hx
  have hc : x ∈ closure (replicate D 0) :=
    by
      rw [hr.closure_replicate he]
      exact mem_replicate.mpr ⟨0, by
        simpa [show Micro.grid 0 = (0 : V 3) by ext; simp [Micro.grid]]⟩
  exact ⟨EqOn.closure (fun _ hy => hp.1.1.2 _ hy) hp.2.1.continuous continuous_const hc,
    EqOn.closure (fun _ hy => hp.1.2.2 _ hy) hp.2.2.continuous continuous_const hc⟩

namespace Plant

variable {θ : Turf} {s : Plant θ}

lemma noDelay (t : Field4) : (s.engine t).NoDelay := rfl

lemma op {T : Set ℝ} {u : U} (hu : u.Class 2 T) {t} (ht : t ∈ T) (x) :
    (s.engine s.a).op u t x = ((s.engine s.a).lc t x).resid (u.j2 t x) := by
  rw [(noDelay _).op_apply hu ht,
    show (s.engine s.a).choice = .actual from rfl,
    show (s.engine s.a).k = 0 from rfl]
  simpa using! Micro.WaveChoice.op_actual (s.engine s.a).lc u t x

def lift (θ : Turf) (p : Pair) : State θ := (p, 0)

lemma lift_bound [Cusp.Engine] [Tracks] [LawAPI] (θ : Turf) {D : Set (V 4)}
    {p : Pair} {j C : ℝ} (hp : (shop D).state j 0 p C) :
    stGauge θ j (lift θ p) C :=
  LawAPI.st_iff.mpr ⟨Shop.state_erase hp, by
    rw [show State.slots (lift θ p) = 0 from rfl]
    simpa using Shop.state_valid.nonneg hp⟩

variable [Cusp.Engine] [Tracks] [Climate]

namespace Powered

variable (h : s.Powered) {u : ℝ}
include h

lemma blank [MoldStencilAPI] (hu : u ∈ levels) {p : Pair} {j C : ℝ}
    (hp : (shop (s.yard u)).state j 0 p C) :
    Life.Blank (s.yard u) 0 (lift θ p) :=
  ⟨rfl, state_blank h.fit.pos (h.room hu) hp⟩

variable [StencilOuterAPI] [ClipAPI] [LabelAPI] [RegAPI]

lemma solution (hu : u ∈ levels) {q : Song θ} (hq : s.τ.TuneOn false s.τ.slab q)
    (hz : q.drive = 0) (hs : Life.Silent s.τ (s.yard u) s.τ.slab q) :
    (s.engine s.a).Sol (shop (s.yard u)) 20 s.τ.slab 0 q.u := by
  have cd : q.u.Class 21 s.τ.slab := hq.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower)
  have hc := cd.of_le (by decide : 2 ≤ _)
  obtain ⟨wave, pd, pj⟩ := wave_slab h.pos cd hq.per
  have zero (t) (ht : t ∈ s.τ.slab) (x) (hx : tx t x ∈ s.yard u) :
      q.u t x = 0 ∧ q.u.dt t x = 0 := by
    have hb := (hs.blank _ ht).2
    rw [(hs.bare _ ht).pair] at hb
    exact hb x (subset_closure hx)
  refine ⟨wave, ?_, hc, ?_⟩
  · intro t ht
    obtain ⟨⟨cf, -⟩, cd, -⟩ := hq.fits t ht
    exact ⟨⟨cf, replicate_blank (hq.per _ ht) fun _ h => (zero _ ht _ h).1⟩,
      cd, replicate_blank (pd _ ht) fun _ h => (zero _ ht _ h).2⟩
  · intro t ht x hx
    have disk_eq y (hy : y ∈ ki) :
        ((s.engine s.a).lc t y).resid (q.u.j2 t y) = 0 := by
      by_cases hlow : tx t y ∈ s.low
      · rw [flat_inner h.pos (h.room hu).isOpen hc
          (fun _ ht _ h => (zero _ ht _ h).1) ht (h.low_sub hu hlow)]
        exact map_zero (WJ.LC.residL _ _ ((s.engine s.a).lc t y))
      have e := h.agrees (by simpa only [sp_tx] using hy) hlow
      simp only [Ground.uncurry, tx_zero, sp_tx] at e
      rw [e]
      simpa [Take.linF, Take.dF0, h.off, Song.force, hz] using! hq.eqn _ ht hy
    obtain ⟨i, hi⟩ : x ∈ copies ki := closure_ballI ▸ subset_closure hx
    have e := disk_eq _ hi
    rw [Cake_mem_per h.established.lc t trivial x i, pj t ht x i] at e
    rw [op hc ht x]; exact e

variable [PanelAPI] [MoldStencilAPI] [MoldAPI]

omit [RegAPI] in
lemma ready_engine (hu : u ∈ levels) :
    (s.engine s.a).Ready (shop (s.yard u)) (space θ) univ :=
  h.established.regular (h.fits_ref hu)

variable [Branching.Stab.StateAPI] [LawAPI] [Life.LifeAPI] [RunAPI]

lemma intertwine (hu : u ∈ levels) {p : Pair}
    (hp : ((shop (s.yard u)).state θ.bottom 0).mem p) :
    s.τ.A (lift θ p) = lift θ ((s.engine s.a).cycle (shop (s.yard u)) 0 s.P p) := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨q, hf, hz, h0, hp', hs⟩ := Life.through h.clear h.spect
    ((h.ward hu).mono (subset_univ _)) ⟨_, lift_bound _ hp⟩ (h.blank hu hp)
  have hsol := h.solution hu ((hf false).tune h.on.toBasic (by simp [Take.StageOn])) hz hs
  have he0 := (hs.bare _ (left_mem_Icc.mpr h.pos.le)).pair
  rw [h0] at he0
  have he := ((h.ready_engine hu).mono (subset_univ _)).eq_cycle
    h.pos (noDelay _).aligned hsol (x := p) he0.symm
  rw [← hp', ← he]
  exact Prod.ext (hs.bare _ (right_mem_Icc.mpr h.pos.le)).pair
    (hs.blank _ (right_mem_Icc.mpr h.pos.le)).1

open SmoothBranching.Green

/-- The machine cycle has no past above frost. -/
lemma empty [Green.Cold] [Green.Dichotomy] (hu : u ∈ levels) {j α : ℝ}
    (hj : θ.mid ≤ j) (ha : θ.frost < α) :
    Past ((shop (s.yard u)).state j 0) ((s.engine s.a).cycle (shop (s.yard u)) 0 s.P)
      (α * s.P) = ⊥ := by
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨x, ⟨C, hx⟩, hom, rfl⟩ := (mem_past Shop.state_valid).mp hp
  obtain ⟨r, _, fr, rs, sa, hg, -⟩ := h.spect.gaps le_rfl ha
  obtain ⟨_, split⟩ := h.spect.split fr hg
  let w := fun n => lift θ (x n)
  have wx (n) (hn : n ≤ 0) : stGauge θ θ.mid (w n) (C * weight (α * s.P) n) :=
    st_down (lift_bound _ (hx.2 n hn)) hj
  have wp : w 0 ∈ Past (stGauge θ θ.floor) s.τ.A (r * s.P) := by
    apply past_anti st_valid (mul_le_mul_of_nonneg_right (rs.trans sa).le h.pos.le)
    refine half_past st_valid ⟨_, hx.1, fun n hn => st_down (wx n hn)
      (by unfold Turf.floor Turf.mid; gcongr; norm_num)⟩ ?_
    intro n hn
    dsimp only [w]
    rw [homogeneous_iff.mp hom n, intertwine h hu
      ⟨_, Shop.state_of_le (hx.2 n hn.le) (h.spect.mid.1.trans hj)⟩]
  have z := Life.LifeAPI.annihilate h.clear h.spect fr hg (h.ward hu) (h.life hu)
    ⟨_, wx _ le_rfl⟩ (h.blank hu (past_end hx))
  exact congrArg State.pair ((split.projects.fixes wp).symm.trans z)

end Powered
end Plant

/-! ## Decay and resolvent from the periodic grid -/

section
open SmoothBranching.Green
variable [RunAPI] {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P j α C : ℝ}

lemma decay_grid (h : l.Stationary c P) (hg : l.Grid c P j univ α C) (hj : 20 ≤ j)
    (hc : 1 ≤ C) :
    Decay (c.state j 0) (c.state j 0) (l.monoMap c P) (α*P) C := by
  intro n
  have wp : 0 ≤ C * weight (α*P) n := mul_nonneg (zero_le_one.trans hc) (Real.exp_pos _).le
  refine ⟨wp, fun x A hx => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using! Shop.state_valid.mono hx
      (le_mul_of_one_le_left (Shop.state_valid.nonneg hx) hc)
  have hx' := Shop.state_mem_of_le ⟨_, hx⟩ hj
  refine ⟨(Shop.state_mem.mp (h.map_pow_mem hx' n)).1, ?_⟩
  simpa [weight, mul_left_comm, mul_assoc, mul_comm] using h.power_iff.mp hg.power n hn hx' hx.2

lemma invert_grid [Fast] [Ha.StateAPI]
    (h : l.Stationary c P) (hg : l.Grid c P j univ α C) (hj : 20 ≤ j)
    {r : ℝ} (hr : α * P < r) :
    Inverts P c j (Real.exp r) (Real.exp (-r) * bill (α*P) r (max C 1)) l := by
  have hd := decay_grid h (hg.mono (le_max_left C 1)) hj (le_max_right ..)
  have hf := hd.fast ⟨Shop.state_valid, Shop.state_sep, Ha.StateAPI.state_complete
    h.basic.shop hj⟩ Shop.state_valid hr
  intro z hz M y hy
  exact ⟨_, (hf.resolvent_bound hz).2 hy, hf.resolvent_right
    ⟨_, by simpa only [pow_one] using hd 1⟩ hz ⟨_, hy⟩⟩
end

/-! ## Lighting the exterior plant -/

namespace Plant.Powered

variable [Cusp.Engine] [Tracks] [Climate] {θ : Turf} {s : Plant θ}
    (h : s.Powered) {u : ℝ}
include h

@[upar_def] def aux (θ : Turf) : ℝ := θ.S + 150

lemma high22 : 22 ≤ aux θ := by upar at h.valid.tower
lemma aux_room : aux θ ≤ space θ + 1 := by upar at h.valid.tower

lemma hub_power : 600000 ≤ s.boiler.n := by
  change _ ≤ power θ; upar at h.valid.tower

lemma aux_power {k : ℕ} (hk : s.boiler.n ≤ k) : aux θ ≤ (k-100000 : ℕ) := by
  have le : θ.S + 100150 ≤ power θ := by upar at h.valid.tower
  have := le.trans hk
  unfold aux
  exact_mod_cast (by omega : θ.S + 150 ≤ k-100000)

variable [StencilOuterAPI] [ClipAPI] [PanelAPI] [MoldStencilAPI] [MoldAPI]

lemma hub {k : ℕ} (hk : k ≤ s.boiler.top) :
    Reactor.Hub s.boiler.γ s.boiler.P (s.boiler.cell s.boiler.web s.boiler.a) k where
  one := h.one
  period := ⟨(h.runs_ref top_level).periodic, h.label.period, h.label.periodic⟩
  shape := mute.shape (h.shape _)
  iso := ev_const.mp (h.top.of_le hk).iso.mem
  per := h.label.per
  equipped :=
    ⟨(h.runs_ref top_level).good, (h.runs_ref top_level).past, by
      change Reactor.Quiet _ (mute _)
      rw [Reactor.Quiet, mute.senders]
      exact fun _ he => he.elim⟩
  robust := h.robust _

variable [LabelAPI]

lemma post (hu : u ∈ levels) :
    (s.engine s.a).Post (shop (s.yard u)) s.P (space θ) :=
  h.established.post (h.fits_ref hu) (h.runs_ref hu).periodic

variable [RegAPI] [Branching.Stab.StateAPI] [LawAPI] [Life.LifeAPI] [RunAPI]
    [Green.Cold] [Green.Dichotomy]

lemma zero (hu : u ∈ levels) {α : ℝ} (ha : -3*s.τ.γ ≤ α) :
    (s.engine s.a).Zero (shop (s.yard u)) s.P (aux θ) α :=
  h.empty hu (by unfold Turf.mid aux; gcongr; norm_num)
    (h.spect.warmup.trans_le (by rarith [ha, h.spect.gamma]))

variable [StabilityAPI]

lemma stable {k : ℕ} (hk : s.boiler.n ≤ k) :
    Reactor.Stable s.boiler.γ (s.boiler.cell s.boiler.web s.boiler.a) (k-100000) := by
  have h20 : 20 ≤ aux θ := (by norm_num : (20:ℝ) ≤ 22).trans h.high22
  have nt := (((h.post top_level).zero_iff h20 h.aux_room).mp
    (h.zero top_level (α := 0) (by rarith [h.spect.gamma]))).of_le (h.aux_power hk)
  intro w hw hc hf eqn t ht
  refine Machine.noTrail_zero_iff.mp nt w ⟨hw, hf, hc, ?_⟩ ht
  intro t ht x hx
  rw [op hc ht x]
  exact (dummy.mute_deval_resid s.τ.scene s.guard (Ground.curry s.a) w t x).symm.trans
    (eqn t ht x hx)

variable [Lor.PathTheory] [Lor.PushAPI] [EnclosureAPI] [CoolingAPI]
    [He.RenewalAPI] [ThermostatAPI] [ThermalLaw] [ClimateAPI]

lemma hot : s.boiler.Hot where
  level := h.hub_power
  nice := h.quiet_rule _
  high := h.top
  working _ hl hu := ⟨h.hub_power.trans hl, h.hub hu, fun j hj =>
    let he : (θ.S : ℝ) ≤ aux θ := by unfold aux; simp
    h.cold top_level ((he.trans (h.aux_power hl)).trans (Nat.cast_le.mpr hj.1))
      (by rarith [h.spect.gamma]), h.stable hl⟩

variable [BenchLAS] [Green.Fast] [Ha.StateAPI]

lemma lit : s.Lit where
  hot := h.hot
  sleeve := h.sleeve
  hearth {c t} ht := by
    refine ⟨h.quiet ht low_level, h.calm ht, h.cap_step ht low_level,
      h.past_cap ht low_level, .of_forall (fun _ => rfl), ?_⟩
    have b := h.bend ht.close low_level
    have f := h.fits_test ht low_level
    have v := h.similar ht
    obtain ⟨β, hβ, C, g⟩ := StabilityAPI.high
      (h.post low_level) h.high22 h.aux_room
      (h.cold low_level (by unfold aux; simp) (by rarith [h.spect.gamma]))
      (h.zero low_level le_rfl)
      (v.upper h.established (filter_all _ => by rw [← ¡b.erase]; exact (¡f).erase)
        h.aux_room)
      ⟨b.erase, fun x hx y hy => b.inside x hx y (by
        simpa using (tiny_iff.mp hy).add (Near.const x))⟩
      (v.ready h.established f)
    refine ⟨Real.exp (-(-3*s.τ.γ*s.P)) *
      Green.bill (β*s.P) (-3*s.τ.γ*s.P) (max C 1), .const _, ?_⟩
    filter_upwards [g, f, h.labels ht, h.runs ht low_level] with _ grid fit lab run
    exact invert_grid (lab.post fit run.periodic).stationary grid
      (le_trans (by norm_num) h.high22) (mul_lt_mul_of_pos_right hβ h.pos)

omit h in
public theorem makeAPI : Plant.API where
  lit h hs ht := Powered.lit ⟨h, hs, ht⟩

end Plant.Powered

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.Plant.Powered.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
