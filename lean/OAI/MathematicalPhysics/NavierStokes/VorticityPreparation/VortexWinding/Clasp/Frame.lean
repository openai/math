module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Compress
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Skeleton
import OAI.Analysis.VectorCalculus.RayIntegrals


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

open Ambient

/-! ## Moving charts of a torus by ambient diffeomorphisms

We register a relation between kernels by agreement of germs up to
ambient diffeomorphism. This can be exhibited by an isotopy of
kernels on the cyclic cover. It suffices to work at the core (transverse
width zero), where an isotopy amounts to moving a transverse frame. -/

section

variable {p q : R3} {r : ℝ} {f g h : R3 → R3} {H : ℝ → R3 → R3}

/-- Ambient-equivalence of the germs on the closed tube of half-width `r`. -/
def Move (r : ℝ) (f g : R3 → R3) : Prop :=
  ∃ D, Patch chamber access D ∧ ∀ p ∈ ctube r r, D ∘ f =ᶠ[𝓝 p] g

theorem core_ctube (z) : core z ∈ ctube 0 0 := by simp [core, mem_ctube]

theorem of_ctube_zero (hp : p ∈ ctube 0 0) : ∃ z, p = core z := by
  simp [mem_ctube] at hp
  exact ⟨p 2, vec_ext hp.1 hp.2 rfl⟩

namespace Move

theorem of_eq (h : ∀ p ∈ ctube r r, f =ᶠ[𝓝 p] g) : Move r f g :=
  ⟨id, ⟨.refl, fun _ _ => .refl .., fun _ => rfl⟩, h⟩

theorem of_core (h : ∀ z, f =ᶠ[𝓝 (core z)] g) : Move 0 f g := by
  refine of_eq fun p hp => ?_
  obtain ⟨z, rfl⟩ := of_ctube_zero hp
  exact h z

@[symm] theorem symm (h : Move r f g) : Move r g f := by
  obtain ⟨D, hD, he⟩ := h
  refine ⟨_, hD.inv, fun p hp => ?_⟩
  filter_upwards [he p hp] with q hq
  rw [Function.comp_apply, ← hq]
  exact hD.left _

@[trans] theorem trans (h₁ : Move r f g) (h₂ : Move r g h) : Move r f h := by
  obtain ⟨D, hD, he⟩ := h₁
  obtain ⟨E, hE, he'⟩ := h₂
  exact ⟨_, hE.comp hD, fun p hp => ((he p hp).fun_comp E).trans (he' p hp)⟩

end Move

def startLine (x : ℝ) := vec x 0 0

theorem volumeCoordinates_line (x) : volumeCoordinates
    (startLine x) = pole x := volumeCoordinates_mark _

/-- Positive scaling on the line (in the chamber). -/
structure Marks (f : R3 → R3) (a : ℝ) : Prop where
  pos : 0 < a
  mark : ∀ x, f (startLine x) = pole (a * x)

variable {a : ℝ}

theorem line_rel (hp : -π < p 1) (h : access (volumeCoordinates p)) : Rel (startLine (p 0)) p :=
  (volumeCoordinates_eq_volumeCoordinates (show -π < 0 by linarith [Real.pi_pos]) hp).mp
    ((volumeCoordinates_line _).trans (eq_pole h).symm)

theorem Marks.eq (hf : Marks f a) (hc : TubePeriodic f)
    (hp : -π < p 1) (h : access (volumeCoordinates p)) :
    f p = pole (a * p 0) :=
  (hc (line_rel hp h)).symm.trans (hf.mark _)

theorem Marks.of_access (hf : Marks f a) (hc : TubePeriodic f)
    (hp : -π < p 1) (h : access (volumeCoordinates p)) : access (f p) := by
  rw [hf.eq hc hp h]
  exact pole_rail _

/-- To check that constraint for the access line, it's enough to check scaling
there and absence of any other intersections on the core. Indeed, near
a core point mapping into the line, the local inverse takes that line
into the source line (jointly in parameters); elsewhere it's just openness. -/
private theorem fiber_local {a : ℝ → ℝ} {t}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : -π < p 1)
    (ha : Continuous a) (hm : ∀ s ∈ Icc 0 1, Marks (H s) (a s))
    (hc : ∀ s, TubePeriodic (H s)) (hg : GevreyAt (Function.uncurry H) (t, p))
    (hj : 0 < detD (H t) p) (hf : access (H t p) → access (volumeCoordinates p)) :
    ∀ᶠ x in 𝓝 (t, p), x.1 ∈ Icc (0 : ℝ) 1 →
      (access (H x.1 x.2) ↔ access (volumeCoordinates x.2)) := by
  suffices h : ∀ᶠ x in 𝓝 (t, p), x.1 ∈ Icc (0 : ℝ) 1 →
    access (H x.1 x.2) → access (volumeCoordinates x.2) by
    filter_upwards [h, continuousAt_snd.eventually (ultimately_circ hp)] with x hx hy ht
    exact ⟨hx ht, (hm _ ht).of_access (hc _) hy⟩
  by_cases hr : access (H t p)
  swap
  · filter_upwards [hg.continuousAt.eventually (isClosed_rail.isOpen_compl.mem_nhds hr)]
      with x hx _ he using (hx he).elim
  obtain ⟨k, e⟩ := line_rel hp (hf hr)
  let z (x : ℝ × R3) := (H x.1 x.2) 0 / a x.1
  let u (x : ℝ × R3) := (x.1, startLine (z x) + period k)
  have hu : Tendsto u (𝓝 (t, p)) (𝓝 (t, p)) := by
    have hz : ContinuousAt z (t, p) := ContinuousAt.div
      ((by fun_prop : Continuous fun p : R3 => p 0).continuousAt.comp hg.continuousAt)
      (ha.comp continuous_fst).continuousAt (hm _ ht).pos.ne'
    have hl : Continuous startLine := by unfold startLine; fun_prop
    have hu : ContinuousAt u (t, p) := continuousAt_fst.prodMk
      ((hl.continuousAt.comp hz).add continuousAt_const)
    have hz0 : z (t, p) = p 0 := by
      simp [z, (hm _ ht).eq (hc _) hp (hf hr), pole, (hm _ ht).pos.ne']
    have hu0 : u (t, p) = (t, p) := by simp only [u, hz0, ← e]
    simpa only [hu0] using hu.tendsto
  obtain ⟨g, -, he, -⟩ := (gevreyAt_fst.prodMk hg).exists_inverse
    (invertible_skew hg.differentiableAt (invertible_det hj.ne'))
  filter_upwards [he, hu.eventually he] with x hx hx' hs hr'
  have e' : H x.1 (u x).2 = H x.1 x.2 := by
    have haz : a x.1 * z x = (H x.1 x.2) 0 := mul_div_cancel₀ _ (hm _ hs).pos.ne'
    rw [← hc _ (rel_add_period (startLine (z x)) k), (hm _ hs).mark _, haz]
    exact (eq_pole hr').symm
  have ex : u x = x := hx'.symm.trans ((congrArg (fun y => g (x.1, y)) e').trans hx)
  rw [← ex]
  simp only [u, volumeCoordinates_add_period, volumeCoordinates_line]
  exact pole_rail _

/-- A core with a distinguished mark. -/
structure RingCurve (c : ℝ → R3) : Prop where
  maps : ∀ z, c z ∈ chamber
  inj : ∀ ⦃z z'⦄, c z = c z' → Same z z'
  rail : ∀ z, access (c z) → access (volumeCoordinates (core z))

/-- Moving a transverse frame around a fixed curve. -/
structure Track (c : ℝ → R3) (H : ℝ → R3 → R3) : Prop where
  cyclic : ∀ t, TubePeriodic (H t)
  joint : ∀ t ∈ Icc 0 1, ∀ z, GevreyAt (Function.uncurry H) (t, core z)
  pos : ∀ t ∈ Icc 0 1, ∀ z, 0 < detD (H t) (core z)
  center : ∀ t z, H t (core z) = c z
  marks : ∃ a : ℝ → ℝ, Continuous a ∧ ∀ t ∈ Icc 0 1, Marks (H t) (a t)

variable {c : ℝ → R3}

theorem Track.move (h : Track c H) (hc : RingCurve c) : Move 0 (H 0) (H 1) := by
  refine isotopy_patch Real.pi_pos isOpen_chamber access h.cyclic ?_ ?_ ?_ ?_ ?_
  · intro t ht p hp
    obtain ⟨z, rfl⟩ := of_ctube_zero hp
    exact h.joint t ht z
  · intro t ht p hp
    obtain ⟨z, rfl⟩ := of_ctube_zero hp
    exact h.pos t ht z
  · intro t ht p hp q hq e
    obtain ⟨z, rfl⟩ := of_ctube_zero hp
    obtain ⟨w, rfl⟩ := of_ctube_zero hq
    rw [h.center, h.center] at e
    exact rel_iff.mpr ⟨rfl, rfl, hc.inj e⟩
  · intro t ht p hp
    obtain ⟨z, rfl⟩ := of_ctube_zero hp
    rw [h.center]
    exact hc.maps z
  · intro p hp
    obtain ⟨z, rfl⟩ := of_ctube_zero hp
    obtain ⟨a, ha, hm⟩ := h.marks
    have he : ∀ᶠ q in 𝓝 (core z), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
        (access (H t q) ↔ access (volumeCoordinates q)) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      exact (continuousAt_snd.prodMk continuousAt_fst).eventually
        (fiber_local ht (ctube_radius Real.pi_pos hp) ha hm h.cyclic (h.joint _ ht _) (h.pos _ ht _)
          (by rw [h.center]; exact hc.rail z))
    exact he.mono fun _ hq t ht => propext (hq t ht ht)

theorem Track.post (h : Track c H) (hf : IsDiff f)
    (hr : ∀ x, f (pole x) = pole x) :
    Track (f ∘ c) (fun t => f ∘ H t) where
  cyclic t _ _ he := congrArg f (h.cyclic t he)
  joint _ ht z := (h.joint _ ht z).post (hf.gev _)
  pos t ht z := by
    have hg : GevreyAt (H t) (core z) := (gevreyAt_const.prodMk gevreyAt_id).post (h.joint _ ht z)
    rw [detD_comp (hf.gev _) hg]
    exact mul_pos (hf.pos _) (h.pos _ ht z)
  center t z := congrArg f (h.center t z)
  marks := by
    obtain ⟨a, ha, hm⟩ := h.marks
    refine ⟨a, ha, fun t ht => ⟨(hm _ ht).pos, fun x => ?_⟩⟩
    exact (congrArg f ((hm _ ht).mark x)).trans (hr _)

/-- Tube chart which fits into our chamber together with rail compatibility. -/
structure Fits (f : R3 → R3) : Prop extends TubeChart 2 2 f where
  cyclic : TubePeriodic f
  maps : MapsTo f (ctube 1 1) chamber
  fiber : ∀ p ∈ tube 2 2, access (f p) ↔ access (volumeCoordinates p)

theorem Fits.ring (hf : Fits f) : RingCurve (f ∘ core) := by
  have h (z) : core z ∈ ctube 1 1 := ctube_mono zero_le_one zero_le_one (core_ctube z)
  exact ⟨fun z => hf.maps (h z), fun z w e =>
      (rel_iff.mp ((hf.eq _ (sub_tube (h z)) _ (sub_tube (h w))).mp e)).2.2,
    fun z => (hf.fiber _ (sub_tube (h z))).mp⟩

theorem Fits.move (hc : ∀ t, TubePeriodic (H t))
    (hh : ∀ t ∈ Icc 0 1, Fits (H t))
    (hg : GevreyOn (Function.uncurry H) (Icc 0 1 ×ˢ tube 2 2)) : Move 1 (H 0) (H 1) :=
  isotopy_patch one_lt_pi isOpen_chamber access hc
    (fun _ ht _ hp => hg _ ⟨ht, sub_tube hp⟩)
    (fun _ ht _ hp => (hh _ ht).det _ (sub_tube hp))
    (fun _ ht _ hp _ hq => ((hh _ ht).eq _ (sub_tube hp) _ (sub_tube hq)).mp)
    (fun _ ht => (hh _ ht).maps)
    (fun _ hp => (isOpen_tube.eventually_mem (sub_tube hp)).mono
      fun _ hq _ ht => propext ((hh _ ht).fiber _ hq))

theorem Shell.fits (hf : Shell f) : Fits (f ∘ volumeCoordinates) := by
  have hc : TubeChart 2 2 volumeCoordinates := volumeCoordinates_chart Real.two_le_pi
  refine ⟨⟨fun _ hp => (hc.gev _ hp).post (hf.gev _), ?_, ?_⟩, ?_,
    fun _ hp => hf.torus (volumeCoordinates_mem_room hp), fun _ _ => hf.rail_iff _⟩
  · intro p hp
    change 0 < detD _ _
    rw [detD_comp (hf.gev _) (hc.gev _ hp)]
    exact mul_pos (hf.pos _) (hc.det _ hp)
  · intro p hp q hq
    exact hf.bij.injective.eq_iff.trans (hc.eq _ hp _ hq)
  · exact fun _ _ h => congrArg f (periodic_volumeCoordinates h)

theorem Fits.squeezed (hf : Fits f) (ha : a ∈ Ioc 0 1) : Fits (f ∘ squeeze a) where
  toTubeChart := hf.toTubeChart.squeezed ha
  cyclic _ _ h := hf.cyclic (squeeze_rel _ h)
  maps _ hp := hf.maps ⟨(squeeze_abs ha _).trans hp.1, (squeeze_abs ha _).trans hp.2⟩
  fiber p hp := by
    have hq := squeeze_maps ha hp
    rw [Function.comp_apply, hf.fiber _ hq, access, access,
      volumeCoordinates_mem_rail (tube_radius Real.two_le_pi hq),
        volumeCoordinates_mem_rail (tube_radius Real.two_le_pi hp)]
    simp [squeeze, ha.1.ne']

theorem Fits.contract (hf : Fits f) (ha : a ∈ Ioc 0 1) : Move 1 f (f ∘ squeeze a) := by
  have hm : ∀ t ∈ Icc 0 1, mix t 1 a ∈ Ioc 0 1 := fun _ ht =>
    mix_mem (convex_Ioc ..) ht ⟨one_pos, le_rfl⟩ ha
  have h := Fits.move (H := fun t => f ∘ squeeze (mix t 1 a))
    (fun _ _ _ hr => hf.cyclic (squeeze_rel _ hr))
    (fun _ ht => hf.squeezed (hm _ ht))
    (fun x hx => by
      exact (show GevreyAt (fun x => squeeze (mix x.1 1 a) x.2) x by
        unfold squeeze; fun_prop).post (hf.gev _ (squeeze_maps (hm _ hx.1) hx.2)))
  simpa [show squeeze 1 = id from funext squeeze_one] using h

theorem Move.enlarge (hm : Move 0 f g) (hf : Fits f) (hg : Fits g) : Move 1 f g := by
  obtain ⟨D, hD, he⟩ := hm
  obtain ⟨a, he', ha⟩ := ((after_squeeze hf.cyclic hg.cyclic he 1).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos))).exists
  exact (hf.contract ha).trans (Move.trans ⟨D, hD, he'⟩ (hg.contract ha).symm)

variable {m : ℕ} {b t : ℝ}

theorem Packing.fits (h : Packing m a b) (ht : t ∈ Icc 0 1) :
    Fits (ribbonChart m a b t) := by
  refine ⟨h.ribbon_chart ht, fun _ _ he => ribbonChart_eq he .., ?_,
    fun _ hp => h.ribbon_rail ht hp⟩
  intro p hp
  obtain ⟨hx, hy⟩ := h.maps_ribbon ht (sub_tube hp)
  refine ⟨hx.trans (by norm_num), ?_⟩
  change |level (ribbonChart ..)| < 1
  rw [ribbonChart, level_volumeCoordinates (h.ribbon_level ht (sub_tube hp))]
  exact hy.trans (by norm_num)

theorem Packing.move (h : Packing m a b) :
    Move 1 (ribbonChart m a b 0) (ribbonChart m a b 1) :=
  Fits.move (fun _ _ _ he => ribbonChart_eq he ..) (fun _ => h.fits) h.ribbon_joint

end

/-! ## Transverse frames

To match a ribbon to its desired chart we need only match the germs on the core,
by the shrinking argument in `Move`. Here are elementary moves on such germs:

* Between positive frames with first column a positive multiple of the axial vector;
* From a reference frame (first column axial, second radial) to a tilted frame
  (tilt the first column all the way into a constant-height page, on the clasp arcs);
* Turning a frame by a periodic real phase, hence zero net twist. -/

section

variable {c : ℝ → R3} {f g : R3 → R3} {a b : ℝ}

/-- A chart on the ring germ that carries the first column along the axis. -/
structure Axial (c : ℝ → R3) (a : ℝ) (f : R3 → R3) : Prop where
  speed : 0 < a
  cyclic : TubePeriodic f
  gev : ∀ z, GevreyAt f (core z)
  pos : ∀ z, 0 < detD f (core z)
  line : ∀ x z, f (vec x 0 z) = c z + (a * x) • ax

theorem Axial.center (h : Axial c a f) (z) : f (core z) = c z := by simp [core, h.line]

private theorem axial_pos {z} (ha : 0 < a) (hf : GevreyAt f (core z))
    (line : ∀ x z, f (vec x 0 z) = c z + (a * x) • ax) :
    0 < detD f (core z) ↔ 0 < vol ax (fderiv ℝ f (core z) (vec 0 1 0)) (deriv c z) := by
  have hz : HasDerivAt core (vec 0 0 1) z :=
    hasDerivAt_vec (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_id' _)
  have e : c = f ∘ core := funext fun z => by simp [core, line]
  have x : fderiv ℝ f (core z) ax = a • ax := along_affine hf (.of_forall fun t => by
    rw [show core z + t • ax = vec t 0 z by apply vec_ext <;> simp [core, ax]]
    simp [core, line, smul_smul, mul_comm])
  rw [detD, det_cols, x, e, (hf.hasFDerivAt.comp_hasDerivAt _ hz).deriv,
    vol_smul_first, mul_pos_iff_of_pos_left ha]

theorem Axial.blend (hf : Axial c a f) (hg : Axial c b g) (hc : c 0 = pole 0) :
    Track c (fun t p => (1 - t) • f p + t • g p) := by
  let H (t : ℝ) p := (1 - t) • f p + t • g p
  have joint t z : GevreyAt (Function.uncurry H) (t, core z) :=
    ((gevreyAt_const.sub gevreyAt_fst).smul (gevreyAt_snd.post (hf.gev z))).add
      (gevreyAt_fst.smul (gevreyAt_snd.post (hg.gev z)))
  have line t x z : H t (vec x 0 z) = c z + (mix t a b * x) • ax := by
    simp only [H, hf.line, hg.line, mix]; module
  have center t z : H t (core z) = c z := by simp [core, line]
  change Track c H
  refine ⟨?_, fun t _ => joint t, ?_, center, ?_⟩
  · intro t p q he
    simp only [H, hf.cyclic he, hg.cyclic he]
  · intro t ht z
    have h : GevreyAt (H t) (core z) := (gevreyAt_const.prodMk gevreyAt_id).post (joint t z)
    rw [axial_pos (mix_pos ht hf.speed hg.speed) h (line t)]
    have e := (((hf.gev z).hasFDerivAt.fun_const_smul (1 - t)).fun_add
      ((hg.gev z).hasFDerivAt.fun_const_smul t)).fderiv
    change fderiv ℝ (H t) _ = _ at e
    rw [e, add_apply, smul_apply, smul_apply, vol_add_second, vol_smul_second, vol_smul_second]
    exact mix_pos ht ((axial_pos hf.speed (hf.gev z) hf.line).mp (hf.pos z))
      ((axial_pos hg.speed (hg.gev z) hg.line).mp (hg.pos z))
  · refine ⟨fun t => mix t a b, by unfold mix; fun_prop,
      fun t ht => ⟨mix_pos ht hf.speed hg.speed, fun x => ?_⟩⟩
    rw [startLine, line, hc]
    apply vec_ext <;> simp [pole, ax]

def framed (c : ℝ → R3) (F : ℝ → R3 × R3) (p : R3) : R3 :=
  c (p 2) + (p 0 • (F (p 2)).1 + p 1 • (F (p 2)).2)

variable {F : ℝ → R3 × R3}

@[simp] theorem framed_core (c F z) : framed c F (core z) = c z := by simp [framed, core]

theorem jac_framed {z} (h : GevreyAt (framed c F) (core z)) (hc : DifferentiableAt ℝ c z) :
    detD (framed c F) (core z) = vol (F z).1 (F z).2 (deriv c z) := by
  apply det_lines h.differentiableAt
  · simpa [framed] using hasDerivAt_add_smul (0 : ℝ) (c z) (F z).1
  · simpa [framed] using hasDerivAt_add_smul (0 : ℝ) (c z) (F z).2
  · simpa [framed] using hc.hasDerivAt

/-- The framing deformation about either curve; pair of transverse vectors.
The first tilts into the constant-height slice on collars. The second is radial.
Then rotate inputs through `t * τ` turns. -/
def framePair (α τ : ℝ → ℝ) (t z : ℝ) : R3 × R3 :=
  turn (t * τ z)
    ((1 - t * tilt z ^ 2) • ax + (t * tilt z) • w (α z), v (α z))

structure Polar (c : ℝ → R3) (α : ℝ → ℝ) : Prop where
  gev : LocallyGevrey c
  angle : LocallyGevrey α
  periodic : ∀ {x y}, Same x y → c x = c y ∧ Same (α x) (α y)
  mark : c 0 = pole 0
  ax_pos : ∀ z, 0 < vol ax (v (α z)) (deriv c z)
  tilt_pos : ∀ z, tilt z ≠ 0 → 0 < tilt z * vol (w (α z)) (v (α z)) (deriv c z)

structure Twist (τ : ℝ → ℝ) : Prop where
  gev : LocallyGevrey τ
  periodic : ∀ {x y}, Same x y → τ x = τ y
  zero : τ 0 = 0

variable {α τ : ℝ → ℝ}

theorem Polar.vol_pos (h : Polar c α) (τ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) (z) :
    0 < vol (framePair α τ t z).1 (framePair α τ t z).2 (deriv c z) := by
  rw [framePair, turn_vol]
  dsimp only
  rw [vol_add_first, vol_smul_first, vol_smul_first, mul_assoc t]
  rcases ht.1.eq_or_lt with he | ht'
  · simpa [← he] using h.ax_pos z
  by_cases he : tilt z = 0
  · simpa [he] using h.ax_pos z
  refine add_pos_of_nonneg_of_pos (mul_nonneg ?_ (h.ax_pos z).le)
    (mul_pos ht' (h.tilt_pos z he))
  have hz : tilt z ^ 2 ≤ 1 := by nlinarith [abs_tilt z, abs_nonneg (tilt z), sq_abs (tilt z)]
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg _) ht.2).trans hz)

@[fun_prop] theorem gAt_v {z} : GevreyAt v z := by unfold v; fun_prop

@[fun_prop] theorem gAt_w {z} : GevreyAt w z := by unfold w; fun_prop

theorem Polar.track (h : Polar c α) (hτ : Twist τ) :
    Track c (fun t => framed c (framePair α τ t)) := by
  let H t := framed c (framePair α τ t)
  have joint (t z) : GevreyAt (Function.uncurry H) (t, core z) := by
    have hc := h.gev z
    have ha := h.angle z
    have hb := hτ.gev z
    change GevreyAt (fun x : ℝ × R3 => framed c (framePair α τ x.1) x.2) _
    unfold framed
    fun_prop
  refine ⟨?_, fun t _ => joint t, ?_, fun _ _ => framed_core .., ?_⟩
  · intro t p q hr
    obtain ⟨hx, hy, hz⟩ := rel_iff.mp hr
    obtain ⟨hc, ha⟩ := h.periodic hz
    simp only [framed, hx, hy, hc, framePair, hτ.periodic hz, Same.tilt_eq hz, ha.v_eq, ha.w_eq]
  · intro t ht z
    have hg : GevreyAt (framed c (framePair α τ t)) (core z) :=
      (gevreyAt_const.prodMk gevreyAt_id).post (joint t z)
    rw [jac_framed hg (h.gev z).differentiableAt]
    exact h.vol_pos τ ht z
  · refine ⟨fun _ => 1, continuous_const, fun t _ => ⟨one_pos, fun x => ?_⟩⟩
    apply vec_ext <;> simp [framed, startLine, framePair, hτ.zero, h.mark, pole, ax]

theorem Axial.to_frame (hf : Axial c a f) (hc : Polar c α) (hτ : Twist τ)
    (hg : IsDiff g) (hm : ∀ x, g (pole x) = pole x) (hr : RingCurve (g ∘ c)) :
    Move 0 (g ∘ f) (g ∘ framed c (framePair α τ 1)) := by
  have ht := hc.track hτ
  refine Move.trans ?_ ((ht.post hg hm).move hr)
  have h0 : Axial c 1 (framed c (framePair α τ 0)) :=
    ⟨one_pos, ht.cyclic _, fun z => (gevreyAt_const.prodMk gevreyAt_id).post
      (ht.joint _ (left_mem_Icc.mpr zero_le_one) z),
      ht.pos _ (left_mem_Icc.mpr zero_le_one), by simp [framed, framePair]⟩
  simpa using (((hf.blend h0 hc.mark).post hg hm).move hr)

/-- On a curve given by radius and angle, positive angle speed suffices for
positive axial frames. The choice of height makes the tilted frames positive too. -/
theorem polar_mk {r : ℝ → ℝ}
    (hr : LocallyGevrey r) (ha : LocallyGevrey α)
    (hp : ∀ {x y}, Same x y → r x = r y ∧ Same (α x) (α y))
    (hr0 : r 0 = 1) (ha0 : α 0 = 0)
    (hr' : ∀ z, 0 < r z) (ha' : ∀ z, 0 < deriv α z) :
    Polar (fun z => height z • ax + r z • v (α z)) α := by
  have hd (z) := ((((hasDerivAt_sn z).const_mul (-0.05)).smul_const ax).add
    ((hr z).differentiableAt.hasDerivAt.smul
      (hasDerivAt_v (ha z).differentiableAt.hasDerivAt))).deriv
  change ∀ z, deriv (fun z => height z • ax + r z • v (α z)) z = _ at hd
  refine ⟨fun z => (gAt_height.smul gevreyAt_const).add ((hr z).smul ((ha z).post gAt_v)),
    ha, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨he, he'⟩ := hp h
    rw [h.height_eq, he, he'.v_eq]
    exact ⟨rfl, he'⟩
  · simp [hr0, ha0, v, pole]
  · intro z
    have := hr' z
    have := ha' z
    simp [-neg_smul, hd, vol_add_last, vol_smul_last, vol_polar]
    positivity
  · intro z hz
    simp [-neg_smul, hd, vol_add_last, vol_smul_last]
    rw [vol_swap, ← vol_cycle, vol_polar]
    linear_combination mul_pos (show 0 < 0.05 * (2 * π) by positivity) (tilt_sign hz)

theorem polar_base : Polar base id := by
  unfold base
  simpa using polar_mk (r := fun _ => 1) (α := id) (fun _ => gevreyAt_const) (fun _ => gevreyAt_id)
    (fun h => ⟨rfl, h⟩) rfl rfl (fun _ => one_pos) (by simp)

theorem polar_clasp (m) : Polar (clasp m) (phase m) :=
  polar_mk (fun _ => gAt_radial) (fun _ => gAt_phase _) (fun h => ⟨h.radial_eq, h.phase_eq m⟩)
    radial_zero (phase_zero m) radial_pos (deriv_phase_pos m)

theorem twist_twist (m) : Twist (twist m) :=
  ⟨fun _ => gAt_twist m, fun h => h.twist_eq m, twist_zero m⟩

theorem twist_const : Twist (fun _ => 0) := ⟨fun _ => gevreyAt_const, fun _ => rfl, rfl⟩

def claspPair (m : ℕ) := framePair (phase m) (fun _ => 0) 1

theorem same_frame (m) : framePair id (twist m) 1 = claspPair m := by
  funext z
  simp only [claspPair, framePair, one_mul, turn_zero, id_eq]
  by_cases hz : coord z ∈ active
  · obtain ⟨σ, hσ⟩ := branch z
    have hp := hσ.phase_twist m
    rw [hσ.tilt_eq (active_collar hz), sign_sq hσ.sign,
      ← hp.v_eq, ← hp.w_eq, sub_eq_add_neg z, v_add, w_add]
    rcases sign_cases hσ.sign with rfl | rfl <;> simp [turn] <;> exact add_comm ..
  · obtain ⟨hp, ht⟩ := off_active m hz
    simp [turn, ← hp.v_eq, ← hp.w_eq, ← ht.sin, ← ht.cos]

theorem pair_collar (m) {z} (hz : coord z ∈ collar) :
    (claspPair m z).1 0 = 0 ∧ (claspPair m z).2 0 = 0 := by
  obtain ⟨σ, hσ⟩ := branch z
  simp [claspPair, framePair, hσ.tilt_eq hz, sign_sq hσ.sign, v, w]

/-- These *framed charts* (after the necessary twists to use common vectors)
match through the page diffeomorphism, as germs about the core.
Off the strips, that change of variables leaves everything unchanged;
on the strips both frame vectors are in the slicing plane. -/
theorem frame_through (m z) :
    unpage m ∘ framed base (claspPair m) =ᶠ[𝓝 (core z)] framed (clasp m) (claspPair m) := by
  let q (p : R3) := p 0 • (claspPair m (p 2)).1 + p 1 • (claspPair m (p 2)).2
  have hq : GevreyAt q (core z) := by unfold q; fun_prop
  have hp : Tendsto (fun p : R3 => p 2) (𝓝 (core z)) (𝓝 z) :=
    (show Continuous (fun p : R3 => p 2) by fun_prop).continuousAt
  have hb : Tendsto (fun p => base (p 2) + q p) (𝓝 (core z)) (𝓝 (base z)) := by
    simpa only [show q (core z) = 0 by simp [q, core], add_zero, Function.comp_apply] using
      ((polar_base.gev z).continuousAt.tendsto.comp hp).add hq.continuousAt
  have he : ∀ᶠ p in 𝓝 (core z), page m (clasp m (p 2) + q p) = base (p 2) + q p := by
    by_cases hz : coord z ∈ strip
    · have hc := strip_collar hz
      have hs : ∀ᶠ p in 𝓝 (core z), |q p 1| < 0.1 :=
        hq.continuousAt.eventually ((isOpen_lt
          (by fun_prop : Continuous fun p : R3 => |p 1|) continuous_const).mem_nhds
          (by norm_num [q, core]))
      filter_upwards [hs, hp.eventually ((continuousAt_coord (abs_of_mem_collar hc)).eventually
        (isOpen_Ioo.eventually_mem hc))] with p hs' hp'
      obtain ⟨h1, h2⟩ := pair_collar m hp'
      exact page_translate hp' m (by simp [q, h1, h2]) hs'.le
    · filter_upwards [hb.eventually (page_off hz m), hp.eventually (eventually_coord_not_strip hz)]
        with p he hp
      rw [clasp_off hp]
      exact he
  filter_upwards [he, hb.eventually (ball_quiet (quiet_base z))] with p he hq
  exact unpage_eq m hq he

/-- Through the clasp: the two axial choices give equivalent germs on the
same curve after a change of variables. -/
theorem through_clasp {m} {D}
    (hf : Axial base a f) (hg : Axial (clasp m) b g)
    (hD : IsDiff D) (hm : ∀ x, D (pole x) = pole x)
    (hr : RingCurve (D ∘ clasp m)) :
    Move 0 (D ∘ unpage m ∘ f) (D ∘ g) := by
  have hu x : (D ∘ unpage m) (pole x) = pole x := by
    rw [Function.comp_apply, unpage_pole, hm]
  have he : (D ∘ unpage m) ∘ base = D ∘ clasp m :=
    funext fun z => congrArg D (unpage_base m z)
  have h := hf.to_frame polar_base (twist_twist m)
    (hD.comp (unpage_good m).toIsDiff) hu (by rwa [he])
  rw [same_frame] at h
  exact h.trans ((Move.of_core fun z => (frame_through m z).fun_comp D).trans
    (hg.to_frame (polar_clasp m) twist_const hD hm hr).symm)

end

/-! ## Matching the packed ribbon on the room -/

open Compression

variable {m : ℕ} {ε a b δ : ℝ}

theorem widen_clasp_line (h : Tiny ε) (m a b x z) :
    widen ε (clasp m z + (a * x) • ax) = ribbonChart m a b 0 (vec x 0 z) := by
  let y := π * (radial z ^ 2 - 1)
  have hy : -π < y := by
    unfold y
    have := mul_pos Real.pi_pos (pow_pos (radial_pos z) 2)
    linarith
  have hr : radius y = radial z := by
    rw [radius, show 1 + y / π = radial z ^ 2 by unfold y; field_simp; ring,
      Real.sqrt_sq (radial_pos z).le]
  have e : clasp m z + (a * x) • ax = volumeCoordinates (vec (a * x + height z) y (phase m z)) := by
    rw [clasp, volumeCoordinates_repr, hr, add_smul]
    abel
  rw [e, h.widen_volumeCoordinates hy (show 0.01 ≤ radius y from hr.symm ▸
    le_trans (by norm_num) (radial_mem z).1)]
  simp [ribbonChart, ribbon_start, show 0.005 * y = depth z by unfold y depth; ring]

theorem core_in (z) : core z ∈ tube 2 2 := by norm_num [core, mem_tube]

theorem Tiny.axial_base (h : Tiny ε) :
    Axial base ε ((shear ∘ narrow ε) ∘ volumeCoordinates) := by
  have hc := volumeCoordinates_chart (a := 2) Real.two_le_pi
  have hg := shear_good.comp h.narrow_good
  refine ⟨h.1, ?_, fun z => (hc.gev _ (core_in z)).post (hg.gev _), ?_, ?_⟩
  · rintro p q ⟨k, rfl⟩
    exact congrArg (shear ∘ narrow ε) (volumeCoordinates_add_period p k).symm
  · intro z
    rw [detD_comp (hg.gev _) (hc.gev _ (core_in z))]
    exact mul_pos (hg.pos _) (hc.det _ (core_in z))
  · intro x z
    rw [Function.comp_apply, Function.comp_apply, h.narrow_volumeCoordinates (by norm_num)]
    apply vec_ext <;> simp [shear, volumeCoordinates_repr, ax, v, height]
    ring

theorem Packing.through (h : Packing m a b) (hε : Tiny ε) :
    Move 0 (sandwich (skeleton m) ε ∘ volumeCoordinates) (ribbonChart m a b 0) := by
  let D := Function.invFun (widen ε)
  let E := ribbonChart m a b 0
  have he : Fits E := h.fits (left_mem_Icc.mpr zero_le_one)
  have hw := hε.widen_good.toIsDiff
  have hd : IsDiff D := hw.inv
  have hg : Axial (clasp m) a (D ∘ E) := by
    refine ⟨h.pos_x, fun _ _ hr => congrArg D (he.cyclic hr),
      fun z => (he.gev _ (core_in z)).post (hd.gev _), ?_, ?_⟩
    · intro z
      rw [detD_comp (hd.gev _) (he.gev _ (core_in z))]
      exact mul_pos (hd.pos _) (he.det _ (core_in z))
    · intro x z
      rw [Function.comp_apply, show E (vec x 0 z) = _ from
        (widen_clasp_line hε m a b x z).symm]
      exact hw.left _
  have eq : widen ε ∘ (D ∘ E) = ribbonChart m a b 0 := funext fun p => hw.right (E p)
  have hr : RingCurve (widen ε ∘ clasp m) := by
    rw [← show (D ∘ E) ∘ core = clasp m from funext hg.center, ← Function.comp_assoc, eq]
    exact he.ring
  rw [← eq]
  exact through_clasp hε.axial_base hg hw
    (fun x => by simpa [widen] using hε.widen_params.compress_pole (c := 1) x) hr

/-- Disk embedding carrying a prescription on the room and leaving a little room. -/
structure Winds (R f : R3 → R3) : Prop extends Good f where
  maps : ∀ p ∈ disk, |f p 0| < 1 ∧ level (f p) < 1
  eq : ∀ p ∈ ctube 1 1, f ∘ volumeCoordinates =ᶠ[𝓝 p] volumeCoordinates ∘ R
  continuous : Continuous R
  winds : MapsTo R (ctube 1 1) (ctube (1 / 2) (1 / 2))

/-- Returning sheets of thin width and simultaneously the exact room chart.
Use ambient equivalence on the core (with the spanning disk map straightened
at crossings first), enlargement to the whole room and the ribbon isotopy. -/
theorem Packing.winds (h : Packing m a b) {D} (hD : Spacing D) :
    ∃ g, Span g (0.05 * (D / turns m)) ∧
      ∀ᶠ ε in 𝓝[>] 0, ∃ f, Thin g ε f ∧ Winds (ribbon m a b 1) f := by
  obtain ⟨g, hg, hs, he⟩ := (skeleton_span hD m).straighten (skeleton_transverse m)
  refine ⟨g, hg, ?_⟩
  filter_upwards [eventually_tiny, hg.thin hs] with ε hε ht
  have hm : Move 0 (sandwich g ε ∘ volumeCoordinates)
    (sandwich (skeleton m) ε ∘ volumeCoordinates) := by
    apply Move.of_core
    intro z
    have hc : Tendsto (narrow ε ∘ volumeCoordinates) (𝓝 (core z)) (𝓝 (v z)) := by
      simpa only [volumeCoordinates_core, hε.narrow_v] using
        (hε.narrow_good.gev _).continuousAt.tendsto.comp
          (continuous_volumeCoordinates.continuousAt (x := core z))
    exact ((he z).comp_tendsto hc).fun_comp (widen ε)
  obtain ⟨A, hA, hR⟩ := ((hm.trans (h.through hε)).enlarge ht.fits
    (h.fits (left_mem_Icc.mpr zero_le_one))).trans h.move
  have hf := ht.post hA
  refine ⟨_, hf, hf.toGood, hf.maps, hR, continuous_iff_continuousAt.mpr
    (fun _ => (gAt_ribbon gevreyAt_const gevreyAt_id).continuousAt), fun p hp => ?_⟩
  have h1 := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  exact tube_subset_ctube (h.maps_ribbon h1 (sub_tube hp))

/-- Also carrying a prescription in the cavity. -/
structure CompleteStep (R L f : R3 → R3) : Prop extends Winds R f where
  bar : ∀ p ∈ disk, level (f p) ≤ -1 → ∀ᶠ q in 𝓝 p, f q - f p = L (q - p)

variable {R S L M f g : R3 → R3} {p : R3}

theorem Winds.gap (h : Winds R f) (hp : p ∈ room) : -(1 / 2) ≤ level (f p) := by
  rw [room_eq_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hy := (abs_le.mp (h.winds hq).2).1
  rw [show f (volumeCoordinates q) = volumeCoordinates (R q) from (h.eq q hq).self_of_nhds,
    level_volumeCoordinates (ctube_radius (by linarith [Real.two_le_pi]) (h.winds hq))]
  exact hy

theorem Winds.disk (h : Winds R f) : MapsTo f disk disk :=
  fun _ hp => ⟨(h.maps _ hp).1.le, (h.maps _ hp).2.le⟩

theorem CompleteStep.comp (hg : CompleteStep S M g) (hf : CompleteStep R L f) :
    CompleteStep (S ∘ R) (M ∘ L) (g ∘ f) := by
  have hr : MapsTo R (ctube 1 1) (ctube 1 1) :=
    hf.winds.mono_right (ctube_mono (by norm_num) (by norm_num))
  refine ⟨⟨hg.toGood.comp hf.toGood, fun _ hp => hg.maps _ (hf.disk hp),
    fun p hp => ((hf.eq _ hp).fun_comp g).trans
      ((hg.eq _ (hr hp)).comp_tendsto hf.continuous.continuousAt),
    hg.continuous.comp hf.continuous, hg.winds.comp hr⟩, ?_⟩
  intro p hp hy
  have h : level (f p) ≤ -1 := by
    by_contra! hn
    have := hg.gap ⟨(hf.disk hp).1, abs_le.mpr ⟨hn.le, (hf.disk hp).2⟩⟩
    rw [Function.comp_apply] at hy
    linarith
  filter_upwards [hf.bar _ hp h, (hf.gev _).continuousAt.eventually (hg.bar _ (hf.disk hp) hy)]
    with q he he'
  exact he'.trans (congrArg M he)

end VorticityPreparation.VortexWinding.Clasp

end

end OAI.MathematicalPhysics.NavierStokes
