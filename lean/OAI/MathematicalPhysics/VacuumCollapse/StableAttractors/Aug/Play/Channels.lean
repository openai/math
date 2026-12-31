module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Channel placement for augmented plays

Small geometry toolkit:

* the allowed lab region for sensors and actuators (`inside`),
  characterized also in aligned coordinates;
* canonical compact patch in that region;
* positive buffer and its persistence under perturbative frame
  motion;
* access to the `Seamed`, `Studio` and `PanelAt` settings API for
  applications to the echo law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Metric Cyl

variable {c : Source.Config} {p q : Play c} {k : ℕ∞} {x : X 4} {I : Set ℝ} {d : ℝ}

/-! ## Geometry -/

theorem phi_small (hv : (p.pose (x 0)).Valid) (hx : x ∈ tube 1) :
    p.phi x ∈ tube 1 := /-impl-/
  (Source.chart_mem_tube hv (by norm_num)).mpr hx

theorem lab_small (hv : p.Valid) (hp : ∀ t ∈ I, (p.pose t).Valid) :
    p.lab I ⊆ tube 1 := /-impl-/ by
  rintro _ ⟨x, hx, rfl⟩
  exact phi_small (hp _ hx.2) (hv.small hx.1)

theorem lab_interior_of_psi (hp : ∀ t ∈ I, (p.pose t).Valid)
    (hc : ContinuousAt p.psi x) (hx : p.psi x ∈ interior (p.slab I)) :
    x ∈ interior (p.lab I) := /-impl-/
  mem_interior_iff_mem_nhds.mpr <|
    mem_of_superset (hc.preimage_mem_nhds <| mem_interior_iff_mem_nhds.mp hx) fun _ hy =>
      ⟨_, hy, Source.chart_unchart (hp _ hy.2)⟩

theorem inside_time (hx : x ∈ p.inside) : x 0 ∈ Ioo 0 (0+p.L) := /-impl-/ by
  rw [zero_add, ← interior_Icc]
  exact (isOpenMap_eval 0).mapsTo_interior
    (fun _ h => ((Charts.lab _).mp h).2) hx.1

theorem inside_domain (hx : x ∈ p.inside) : x ∈ interior p.domain := /-impl-/
  interior_mono (fun _ h => ((Charts.lab _).mp h).1) hx.1

-- begin internal

private theorem inside_of (hp : ∀ t ∈ p.block, (p.pose t).Valid)
    (hc : ContinuousAt p.psi x)
    (hx : x 0 ∈ Ioo 0 (0+p.L) ∧ p.psi x ∈ interior p.D ∧ X.tail (p.psi x) ≠ focus) :
    x ∈ p.inside := by
  obtain ⟨ht, hd, hn⟩ := hx
  constructor
  · apply lab_interior_of_psi hp hc
    rw [zero_add, ← interior_Icc] at ht
    exact mem_interior_iff_mem_nhds.mpr <|
      inter_mem (mem_interior_iff_mem_nhds.mp hd)
        ((continuousAt_apply 0 (p.psi x)).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
  · rintro ⟨t, hb, rfl⟩
    have e : p.psi (p.ray t) = X.cons t focus := Source.unchart_chart (hp _ hb)
    exact hn (by rw [e, X.tail_cons])

-- end internal

theorem Charts.inside_iff (h : p.Charts k) : x ∈ p.inside ↔
    x 0 ∈ Ioo 0 (0+p.L) ∧ p.psi x ∈ interior p.D ∧ X.tail (p.psi x) ≠ focus := /-impl-/ by
  refine ⟨fun hx => ⟨inside_time hx, ?_, ?_⟩,
    inside_of (fun t _ => h.pose_valid t) (h.psi_reg x).continuousAt⟩
  · exact h.homeo.symm.isOpenMap.mapsTo_interior
      (fun _ hy => h.mem_domain.mp hy) (inside_domain hx)
  · intro he
    refine hx.2 ⟨x 0, ((lab _).mp (interior_subset hx.1)).2, ?_⟩
    rw [ray, ← he, ← p.psi_time x, X.cons_tail, h.phi_psi]

/-! ## Consequences of settings validity -/

namespace Settings

variable (h : p.Settings)
include h

theorem delay_zero : p.par.Channels ⊤ p.inside 0 := /-impl-/
  let ⟨_, hd, a⟩ := h.channels
  a.delay hd.le

theorem patch_subset : p.par.patch ⊆ p.inside := /-impl-/
  h.delay_zero.patch_subset

theorem patch_compact : IsCompact p.par.patch := /-impl-/
  h.delay_zero.patch_compact

theorem of_patch (he : q.toStage = p.toStage) (hs : p.par.patch ⊆ q.inside) :
    q.Settings := /-impl-/
  { periodic := by rw [he]; exact h.periodic
    base := by rw [he]; exact h.base
    scale := by rw [he]; exact h.scale
    noScale := by rw [he]; exact h.noScale
    channels := by
      obtain ⟨_, hd, a⟩ := h.channels
      rw [he]
      exact ⟨_, hd, a.of_patch hs⟩ }

variable (hv : p.Valid)
include hv

theorem seamed : ∃ d > 0, p.par.Seamed ⊤ p.inside d 0 p.L := /-impl-/
  let ⟨_, hd, a⟩ := h.channels
  ⟨_, hd, hv.pos, fun _ => inside_time, a, by simp [ER.Settings.ScaleEnds, h.noScale]⟩

theorem seamed_patch : ∃ d > 0, p.par.Seamed ⊤ p.par.patch d 0 p.L := /-impl-/
  let ⟨_, hd, a⟩ := h.seamed hv
  ⟨_, hd, a.pos, fun _ hx => inside_time (h.patch_subset hx), a.channels.on_patch, a.ends⟩

variable (hc : p.Charts k)
include hc

theorem studio : p.par.Studio 0 p.L p.par.patch := /-impl-/
  ⟨hv.pos, h.periodic, h.base, h.noScale, ⟨_, h.delay_zero.on_patch⟩,
    fun _ hx => inside_time (h.patch_subset hx),
    fun _ hx => hc.domain_subset hv (interior_subset (inside_domain (h.patch_subset hx)))⟩

variable (hd : 0 ≤ d) (ha : p.par.Channels ⊤ p.inside d)
include hd ha

/-- Use any intermediate domain invariant under echo for fixed-panel estimates.
Separation of the patch from the ray lets one keep this domain off the ray. -/
theorem panel_on {W : Set (X 4)} (hW : W ⊆ p.domain) (hs : p.par.patch ⊆ W)
    (he : ∀ x, x + X.cons ((1:ℤ)*p.L) 0 ∈ W ↔ x ∈ W) :
    ER.PanelAt p.par 0 p.L d W := /-impl-/
  ⟨hv.pos, hd, h.periodic, h.base, h.noScale,
    ha.of_patch (fun _ hx => ⟨hs hx, inside_time (h.patch_subset hx)⟩),
    fun x => propext (by simpa only [Int.cast_one, one_mul] using he x),
    hW.trans (hc.domain_subset hv)⟩

theorem to_panel : ER.PanelAt p.par 0 p.L d p.domain := /-impl-/
  h.panel_on hv hc hd ha Subset.rfl
    (fun _ hx => interior_subset (inside_domain (h.patch_subset hx)))
    fun _ => hc.domain_shift hv 1

theorem to_panel_interior : ER.PanelAt p.par 0 p.L d (interior p.domain) := /-impl-/ by
  apply h.panel_on hv hc hd ha interior_subset (fun _ hx => inside_domain (h.patch_subset hx))
  let e := Homeomorph.addRight (X.cons ((1:ℤ)*p.L) (0 : X 3))
  have he : e ⁻¹' p.domain = p.domain := Set.ext fun _ => hc.domain_shift hv 1
  exact Set.ext_iff.mp ((e.preimage_interior _).trans (congrArg interior he))

end Settings

/-! ## Buffers -/

/-- Uniform delay and placement margin. -/
@[expose] protected def Buffer (p : Play c) (d : ℝ) : Prop :=
  p.par.Channels ⊤ {x | closedBall x d ⊆ p.inside} d

theorem Settings.buffer (h : p.Settings) (hc : p.Charts k) :
    ∃ d > 0, p.Buffer d := /-impl-/ by
  have ho : IsOpen p.inside :=
    isOpen_interior.sdiff (isCompact_Icc.image
      (continuous_iff_continuousAt.mpr fun t => (hc.ray_reg t).continuousAt)).isClosed
  obtain ⟨r, hr, hsub⟩ := h.patch_compact.exists_cthickening_subset_open ho h.patch_subset
  obtain ⟨d, hd, a⟩ := h.channels
  exact ⟨min d r, lt_min hd hr, (a.delay (min_le_left ..)).of_patch fun _ hx =>
    (closedBall_subset_closedBall (min_le_right ..)).trans
      ((closedBall_subset_cthickening hx r).trans hsub)⟩

namespace Buffer

variable (h : p.Buffer d)
include h

protected theorem inside (hd : 0 ≤ d) : p.par.Channels ⊤ p.inside d := /-impl-/
  h.enlarge fun _ hx => hx (mem_closedBall_self hd)

theorem away (hx : x ∈ p.par.patch) (t : ℝ) : d < dist (p.ray t) x := /-impl-/ by
  by_contra! hb
  have hi := h.patch_subset hx (mem_closedBall.mpr hb)
  have ht := inside_time hi
  rw [ray_time, zero_add] at ht
  exact hi.2 ⟨_, Ioo_subset_Icc_self ht, rfl⟩

/-- Persist on nearby plays. Both frames agree on time; the allowed
region is defined in aligned coordinates; going to the second frame
and back via the first moves at most half a buffer. -/
theorem transfer (hd : 0 ≤ d) (he : q.toStage = p.toStage) (hp : p.Charts k)
    (hv : ∀ t ∈ q.block, (q.pose t).Valid)
    (hc : ∀ y : X 4, y 0 ∈ q.block → ContinuousAt q.psi y)
    (close : ∀ x : X 4, x 0 ∈ q.block → dist (p.phi x) (q.phi x) ≤ d/2) :
    q.Buffer (d/2) := /-impl-/ by
  unfold Play.Buffer
  rw [he]
  refine h.weaken le_rfl ?_ (half_le_self hd)
  intro x hx y hy
  have hb : y 0 ∈ q.block := by
    have ht := inside_time (hx (closedBall_subset_closedBall (half_le_self hd) hy))
    rw [zero_add] at ht
    rw [he]
    exact Ioo_subset_Icc_self ht
  have hz := close (q.psi y) hb
  rw [show q.phi (q.psi y) = y from Source.chart_unchart (hv _ hb)] at hz
  have hi := hp.inside_iff.mp (hx (mem_closedBall.mpr <|
    (dist_triangle _ _ _).trans ((add_le_add hz hy).trans_eq (add_halves d))))
  rw [hp.psi_phi] at hi
  exact inside_of hv (hc _ hb) (by rw [he]; exact hi)

end Buffer

theorem Settings.of_buffer (h : p.Settings) (he : q.toStage = p.toStage)
    (hd : 0 ≤ d) (hb : q.Buffer d) : q.Settings := /-impl-/
  h.of_patch he (by rw [← he]; exact (hb.inside hd).patch_subset)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
