module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.NebMax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix

/-!
At smooth points a holomorphic family of gates sends W disks to W disks.
Apply the maximum principle of C with zero barrier. At internal points of
the disk, smoothness lets us replace the pulse there by the wave at the
standard part. This also gives continuity as needed on the circle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World

open CAT RS H.Row _root_.Filter Filter Set Topology

namespace Neb

variable {S : World} {X G : Type} [Finite X] [Nonempty X] [Finite G] [Nonempty G]
variable {H : Subgroup (X → MatU G)}


theorem stable_smooth :
    W.Stable {z : S.Mix X G | z.Smooth H} := by
  refine .of_solve closed_smooth mixClosed_smooth ?_
  intro _ _ _ _ _ _ ι _ _ K x hx z ε hε
  choose s hs h using fun i => hx i ε hε
  refine ⟨⋂ i, s i, iInter_mem.mpr hs, fun p hp => ?_⟩
  rw [(preserves_pulse p).map_solve]
  exact W.solve_close K (fun i => h i p (fun m j => mem_iInter.mp (hp m j) i)) z

omit [Nonempty G] in
private theorem spin_entry (u : MatU G) (a b c d : G) :
    u.center.mat a b * u⁻¹.center.mat c d =
      u.mat a b * u⁻¹.mat c d := by
  simp [MatU.center, MatU.dilation_inv, Complex.exp_neg]
  field_simp

omit [Nonempty G] in
private theorem spin_disk {e : Env} {A : Slot} [Live A] {r : Reindex A (e.reg G)}
    {g : (ℕ → W.disk) → Gate e A A} {u : (ℕ → W.disk) → ℕ → MatU G}
    (hg : ∀ z, (g z).HasPattern r (u z))
    (hu : ∀ i a b, DiskEntry i (fun z => (u z i).mat a b)) :
    SpinDisk g := by
  classical
  let := Fintype.ofFinite G
  rintro i ⟨a,c⟩ ⟨b,d⟩
  change DiskEntry i (fun z => (g z).mat i a b * (g z).symm.mat i c d)
  simp only [fun z => (hg z).entry, fun z => (hg z).inv.entry, ← Finset.prod_mul_distrib, spin_entry]
  exact DiskEntry.prod _ (fun _ => (hu i _ _).mul
    (DiskEntry.inverse (hu i) (fun _ => by rw [← MatU.mat_mul, inv_mul_cancel, MatU.mat_one]) ..))

private theorem disk_deep (z : ℕ → ℕ → W.disk) {s : Set ℂ}
    (hs : s ∈ 𝓝[W.disk] (S.diskLim z)) :
    ∀ᶠ m in deep, ∀ᶠ i in S.e.u, (z m i : ℂ) ∈ s := by
  have t (m : ℕ) : Tendsto (fun i => (z m i : ℂ)) S.e.u (𝓝[W.disk] (S.innerLim (z m))) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.innerLim_tendsto _, Eventually.of_forall fun i => (z m i).2⟩
  exact ((S.diskLim_within z).eventually (eventually_eventually_nhdsWithin.mpr hs)).mono
    fun m hm => t m hm

private theorem disk_gates {f : ℂ → X → MatU G} (hf : MapsTo f W.disk H)
    (hc : ContinuousOn f W.disk)
    (hol : ∀ a i j, HolOn (fun z => (f z a).mat i j) W.inner) :
    ∃ g : (ℕ → W.disk) → Gate S.e (S.fullReg X * S.fullReg G) (S.fullReg X * S.fullReg G),
      SpinDisk g ∧ ∀ z : ℕ → ℕ → W.disk, ∀ x : S.Mix X G, x.Smooth H →
        x.val.act (fun m => g (z m)) = (x.wave (f (S.diskLim z))).val := by
  have ca (a) := (continuous_apply a).comp_continuousOn hc
  obtain ⟨B,-,hb⟩ := MatU.bound_of_compact (isCompact_iUnion
    (fun a => (isCompact_closedBall ..).image_of_continuousOn (ca a)))
  let pulse (z : ℕ → ℕ → W.disk) : Pulse X G :=
    ⟨fun m i => f (z m i), B, fun m i a =>
      hb _ (mem_iUnion.mpr ⟨a, _, (z m i).property, rfl⟩)⟩
  let p (z) := pulse (fun _ => z)
  refine ⟨fun z => (p z).gate S.e 0, spin_disk (fun z => (p z).pattern S.e 0) ?_,
    fun z x hx => ?_⟩
  · classical
    rintro i ⟨a,j⟩ ⟨b,k⟩
    simp only [MatU.block_apply]
    split
    · refine ⟨_, ?_, hol a j k, fun _ => rfl⟩
      exact ((show Continuous (fun m : Matrix G G ℂ => m j k) by fun_prop).comp
        MatU.continuous_mat).comp_continuousOn (ca a)
    · exact DiskEntry.const _
  · have gate_eq : (fun m => (p (z m)).gate S.e 0) = (pulse z).gate S.e :=
      funext fun m => ((p (z m)).pattern S.e 0).unique ((pulse z).pattern S.e m)
    have hz := S.diskLim_disk z
    rw [gate_eq, ← val_pulse, hx.pulse_eq (hf hz) (p:=pulse z)
      (fun _ hs => disk_deep z (((hc _ hz).tendsto_nhdsWithin hf) hs))]

theorem isDisk_wave {x : ℂ → S.Mix X G} {f : ℂ → X → MatU G} (hx : W.IsDisk x)
    (hs : ∀ z ∈ W.disk, (x z).Smooth H) (hf : MapsTo f W.disk H)
    (hc : ContinuousOn f W.disk)
    (hol : ∀ a i j, HolOn (fun z => (f z a).mat i j) W.inner) :
    W.IsDisk (fun z => (x z).wave (f z)) := by
  let y (z) := (x z).wave (f z)
  have cy : ContinuousOn y W.disk := fun z hz =>
    (hs z hz).tendsto (hf hz) ((hc _ hz).tendsto_nhdsWithin hf) (hx.1 _ hz)
  have c : ContinuousOn y W.edge := cy.mono Metric.sphere_subset_closedBall
  have hy := W.extend_isDisk c
  obtain ⟨g,hg,eq⟩ := disk_gates (S:=S) hf hc hol
  have m := maximum (fun _ => g) (fun _ => hg) hx hy continuousOn_const harmOn_const
    (fun _ _ => le_rfl)
  simp only [fun z => eq z _ (hs _ (S.diskLim_disk z)), edist_val, ENNReal.ofReal_zero,
    nonpos_iff_eq_zero, edist_eq_zero] at m
  refine hy.congr fun z hz => ?_
  have := m (fun w hw => (W.extend_edge c (S.diskLim_edge hw)).symm)
    (fun _ _ => ⟨z,hz⟩)
  simpa using this

/-- A holomorphic family of gates, locally on any surface. -/
theorem at_wave {R : Type} [TopologicalSpace R] [Surface R]
    {x : R → S.Mix X G} {f : R → X → MatU G} {z : R}
    (hx : W.At x z)
    (hs : ∀ᶠ w in 𝓝 z, (x w).Smooth H)
    (hf : ∀ᶠ w in 𝓝 z, f w ∈ H)
    (hol : ∀ a i j, HolAt (fun w => (f w a).mat i j) z) :
    W.At (fun w => (x w).wave (f w)) z := by
  let s := {w | W.At x w ∧ (x w).Smooth H ∧ f w ∈ H ∧
    ∀ a i j, HolAt (fun w' => (f w' a).mat i j) w}
  have h : s ∈ 𝓝 z := hx.eventually.and (hs.and (hf.and (eventually_all.mpr fun a =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hol a i j).eventually)))
  have cf : ContinuousOn f s := by
    refine continuousOn_pi.mpr fun a => ?_
    rw [_root_.continuousOn_iff_continuous_domRestrict, MatU.continuous_iff]
    apply continuous_matrix
    intro i j
    exact (_root_.continuousOn_iff_continuous_domRestrict (f:=fun w => (f w a).mat i j) (s:=s)).mp
      (fun w hw => (hw.2.2.2 a i j).continuousAt.continuousWithinAt)
  refine W.at_of_center h (fun w hw => hw.2.1.tendsto hw.2.2.1
    ((cf w hw).tendsto_nhdsWithin fun _ hu => hu.2.2.1)
    hw.1.continuousAt.continuousWithinAt) ?_
  intro p hp hps
  have hw u (hu : u ∈ W.disk) : W.At (x ∘ p) u :=
    (hps hu).1.comp (hp u hu)
  have hd : W.IsDisk (x ∘ p) :=
    ⟨fun u hu => (hw u hu).continuousAt.continuousWithinAt,
      fun _ hu => hw _ (Metric.ball_subset_closedBall hu)⟩
  refine (isDisk_wave hd (fun _ hu => (hps hu).2.1)
    (f:=f ∘ p) (fun _ hu => (hps hu).2.2.1)
    (cf.comp hp.continuousOn hps) ?_).center
  intro a i j u hu
  have hd' := Metric.ball_subset_closedBall hu
  exact ((hps hd').2.2.2 a i j).comp (hp _ hd')

end Neb
end BSD.Ad.World

/-! ## Effects of smoothness on cost -/

namespace BSD.Ad.World
open RS CAT Set

variable {S : World} {X G : Type}
variable [Finite X] [Nonempty X] [Finite G] [Nonempty G]
variable {H : Subgroup (X → MatU G)}

namespace Sky

open Neb

theorem stable_smooth_fog (t : ℝ) :
    W.Stable {x : S.Sky X | (x.fog G t).Smooth H} := by
  have h := stable_smooth (H:=H) (S:=S)
  refine ⟨h.closed.preimage (isometry_fog G t).continuous, ⟨?_⟩, ?_⟩
  · intro s hs x y hx hy
    simp only [_root_.Set.mem_ofPred_eq] at *
    rw [(isometry_fog G t).catMix]
    exact h.mix.mix_mem hs hx hy
  · intro b hb hm
    rw [_root_.Set.mem_ofPred_eq, (preserves_fog G t).map_center hb]
    exact h.center_mem ((isometry_fog G t).continuous.comp_continuousOn hb)
      (fun _ hz => hm hz)

theorem subAt_cost {x : S.Sky X} {t : ℝ} (hs : (x.fog G t).Smooth H)
    {f : ℂ → X → MatU G} (hf : ∀ z, f z ∈ H)
    (hol : ∀ a i j, Differentiable ℂ (fun z => (f z a).mat i j))
    (z : ℂ) : SubAt (fun w => x.cost t (f w)) z :=
  (W.at_const _ z).dist
    (at_wave (W.at_const _ z) (Filter.Eventually.of_forall fun _ => hs)
      (Filter.Eventually.of_forall hf)
      (fun a i j => holAt_complex.mpr ((hol a i j).analyticAt z)))

theorem cost_mean_of_smooth {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge)
    {t : ℝ} (hs : ∀ z ∈ W.edge, ((b z).fog G t).Smooth H)
    {f : ℂ → X → MatU G} (hf : MapsTo f W.disk H)
    (hol : ∀ a i j, DifferentiableOn ℂ (fun z => (f z a).mat i j) W.disk)
    {p : ℂ → ℝ} (hc : CircleIntegrable p 0 1)
    (hp : ∀ z ∈ W.edge, (b z).cost t (f z) ≤ p z) :
    (W.center b).cost t (f 0) ≤ Real.circleAverage p 0 1 := by
  have de := W.extend_isDisk hb
  let d (z) := (W.extend b z).fog G t
  have hd : W.IsDisk d := (preserves_fog G t).disk de
  have sm := (stable_smooth_fog (H:=H) t).extend_mem hb (fun z => hs z)
  have he : W.IsDisk (fun z => (d z).wave (f z)) := by
    refine isDisk_wave hd (fun _ hz => sm hz) hf ?_ ?_
    · refine continuousOn_pi.mpr fun a => ?_
      rw [_root_.continuousOn_iff_continuous_domRestrict, MatU.continuous_iff]
      exact continuous_matrix fun i j =>
        _root_.continuousOn_iff_continuous_domRestrict.mp (hol a i j).continuousOn
    · exact fun a i j _ hz => holAt_complex.mpr ((hol a i j).analyticAt
        (Metric.closedBall_mem_nhds_of_mem hz))
  have h := W.center_dist hd.boundary he.boundary
  rw [hd.center, he.center] at h
  refine h.trans (Real.circleAverage_mono
    (ContinuousOn.circleIntegrable zero_le_one (fun z hz => (hd.boundary z hz).dist (he.boundary z hz))) hc ?_)
  rw [abs_one]
  intro z hz
  dsimp [d]
  rw [W.extend_edge hb hz]
  exact hp z hz

theorem test_mean_of_smooth {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge)
    (hs : ∀ z ∈ W.edge, ∀ (P : Type) [Finite P] [Nonempty P],
      ((b z).fog _ 1).Smooth (special X P))
    {q : ℂ → X → ℂ} (hq : ∀ a, DifferentiableOn ℂ (fun z => q z a) W.disk)
    {p : ℂ → ℝ} (hc : CircleIntegrable p 0 1)
    (hp : ∀ z ∈ W.edge, (b z).test (q z) ≤ p z) :
    (W.center b).test (q 0) ≤ Real.circleAverage p 0 1 := by
  classical
  refine test_le_of fun P _ _ w hw =>
    cost_mean_of_smooth hb (fun z hz => hs z hz P)
      (f:=fun z => S.tone (modulate (q z) w)) ?_ ?_ hc
      (fun z hz => ((b z).phase_le_test (q z) w hw).trans (hp z hz))
  · exact fun z _ => ⟨_, funext (tone_modulate S (q z) w), fun _ _ => MatU.det_spin _⟩
  · intro a i j
    by_cases hij : i = j
    · subst j
      simp [tone, modulate]
      fun_prop
    · simp [tone, hij]

/-- Smoothness gives continuity of all ghost phases (append a bit). -/
theorem continuous_phase_of_smooth {x : S.Sky X}
    (hs : (x.fog _ 1).Smooth (chambers X G)) :
    Continuous (fun e : X → G → ℂ => x.phase e) := by
  let f (e : X → G → ℂ) := S.tone (fun a (b : G × Fin 2) => e a b.1)
  rw [show (fun e : X → G → ℂ => x.phase e) = (fun e => x.cost 1 (f e))
    from funext fun e => (x.phase_fst e).symm]
  have cf : Continuous f := by unfold f tone; fun_prop
  unfold cost
  refine continuous_const.dist (hs.continuousOn.comp_continuous cf ?_)
  intro e
  refine ⟨fun a b => MatU.diag (fun _ => expU (S.k * e a b)), ?_⟩
  simp only [f, MatU.block_diag]
  rfl

end Sky
end BSD.Ad.World

end OAI.NumberTheory.BirchSwinnertonDyer
