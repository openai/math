module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Recenter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Infinitesimal goodness
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Tiny

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Lor
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open SmoothBranching.Cone.Extensions SmoothBranching.Extensions

local notation "μ" => Cone.minkowski 4

/-- Correct an almost-frame exactly; continuous near Minkowski. -/
def P (g : Cone 4) := Spin.repair g.g 1

structure Ready (g : Cone 4) : Prop where
  cont : ContinuousAt P g
  det : (P g).det ≠ 0
  cone : ∃ r > 0, g.pull (P g) = (μ).scale r
  error (x : X) : ‖x‖ ≤ 1 → ‖(P g)⁻¹ *ᵥ x - x‖ < 1 / 16

attribute [local irreducible] Spin.repair

lemma ready : ∀ᶠ g in 𝓝 μ, Ready g := by
  have hg := Cone.good_minkowski 4
  have ht := Cone.minkowski_time_single_zero 4
  have b : Spin.Camera (μ).g 1 := by
    rw [← Spin.frame_pilot]
    exact Spin.pilotPair_pos.camera (sliced_eta 4) ht
  have c {g : Cone 4} (r : Spin.RepairOK g.g 1) : ContinuousAt P g :=
    (r.cd (n := 0)).continuousAt.tendsto.comp
      (Cone.continuous_g.continuousAt.prodMk_nhds continuousAt_const)
  have t : Tendsto P (𝓝 μ) (𝓝 1) := by
    have h : P μ = 1 := b.repair_eq
    rw [← h]
    exact c b.repairOK
  have e : ∀ᶠ g in 𝓝 μ, ∀ x ∈ Metric.closedBall (0 : X) 1, ‖(P g)⁻¹ *ᵥ x - x‖ < 1/16 := by
    refine (isCompact_closedBall ..).eventually_all fun x _ => ?_
    have a := (t.matrix_inv (by rw [det_one]; exact one_ne_zero)).comp
      (tendsto_fst (g := 𝓝 x))
    exact ((a.matrix_mulVec tendsto_snd).sub tendsto_snd).norm.eventually
      (gt_mem_nhds (by rw [inv_one, one_mulVec, sub_self, norm_zero]; norm_num))
  obtain ⟨x, hx⟩ := hg.exists_time
  have X := t.matrix_mulVec (tendsto_const_nhds (x := x))
  rw [one_mulVec] at X
  have a := tendsto_id.eventually_good hg
  filter_upwards [a, b.repairOK.eventually (Cone.continuous_g.tendsto μ)
    tendsto_const_nhds (a.mono fun _ h => h.isSymm), tendsto_id.eventually_time X hg hx, e]
    with g h r ht e
  have k : Spin.Camera g.g (P g) := r.camera
  have s := pow_pos (Spin.size_pos k.time) 2
  exact ⟨c r, k.det.ne', ⟨_,s,(h.pull k.det.ne').eq_of_time (hg.scale s) k.pull ht hx⟩,
    fun y hy => e y (mem_closedBall_zero_iff.mpr hy)⟩

variable {c : Cell} {p : X}

lemma short [GeoAPI] [GeoConvergenceAPI] (r : c.Regular) (hp : p ∈ c.U)
    {ι : Type} {L : Filter ι} {x y : ι → X} (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 p))
    {a : ι → ℝ} {v : X} (t : Tendsto (fun i => a i • (y i - x i)) L (𝓝 v)) :
    (∀ᶠ i in L, c.device.exp (x i) (c.device.log (x i) (y i)) = y i) ∧
      Tendsto (fun i => a i • c.device.log (x i) (y i)) L (𝓝 v) := by
  let w : Window := ⟨fun _ => 0, fun _ => 1, c.g⟩
  have z (i : ℕ) : w.shift i = 0 := by simp [w, Window.shift]
  have eq : w.localize c = fun _ => c.g := by
    funext i x
    rw [Window.localize_apply, z]
    simp [w]
  have u := r.1.isOpen.eventually_mem hp
  have g : w.Good c (pure 0) p := by
    refine ⟨.of_forall fun _ => one_pos, ?_, ?_⟩
    · simpa only [z, zero_add] using tendsto_snd.eventually u
    · rw [eq]
      exact u.mono fun _ h => ⟨((r.1.contDiffAt h).of_le (by decide)).tendsCAt, r.2 _ h⟩
  obtain ⟨_,s⟩ := Gallery.get r g
  have n : Tendsto (fun _ => 0) L (pure (0 : ℕ)) := tendsto_const_pure
  have h := (n.prodMk (hx.prodMk_nhds hy)).eventually s.short
  simp only [z, zero_add] at h
  refine ⟨h.mono fun _ => And.left, (s.log_slope s.base n hx hy t).congr' ?_⟩
  filter_upwards [h] with i hi
  rw [hi.2]

public lemma tiny [GeoAPI] [GeoConvergenceAPI] (r : c.Regular) :
    ∀ᶠ g in 𝓝 μ, ∀ (z : Zoom), z.In c → ∀ y ∈ z.U, z.h.cone y = g →
      ∃ r > 0, ∀ᶠ x in 𝓝 y, ∀ t ∈ Ioc 0 r, Good c c.device z.f x t := by
  filter_upwards [ready.eventually_nhds]
  rintro _ hg z i y hy rfl
  have d : ContDiffAt ℝ 1 z.f y :=
    (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp (i.2.iso.cdAt_one hy)
  let B x := jacmat z.f x * P (z.h.cone x)
  have u := i.2.isOpen.mem_nhds hy
  have cone := (goodOn_flat.mp i.1).2.continuousAt u
  have R := hg.self_of_nhds
  have cb : ContinuousAt B y := (d.jacmat (r := 0) (by decide)).continuousAt.tendsto.matrix_mul
    (R.cont.tendsto.comp cone.tendsto)
  have db : (B y).det ≠ 0 := by
    rw [show B y = _ * _ from rfl, det_mul]
    exact mul_ne_zero (i.2.det y hy) R.det
  let L := 𝓝 y ×ˢ 𝓝[>] (0 : ℝ)
  have all : ∀ᶠ z' in L, ∀ w ∈ Metric.closedBall (0 : X) 1,
      let x := z'.1; let t := z'.2; let p := z.f x; let q := z.f (x + t • w)
      c.device.exp p (c.device.log p q) = q ∧
      ‖(t • B x)⁻¹ *ᵥ c.device.log p q - w‖ ≤ c.device.δ := by
    refine (isCompact_closedBall ..).eventually_all fun w hw => ?_
    have x : Tendsto (fun q => q.1.1) (L ×ˢ 𝓝 w) (𝓝 y) := tendsto_fst.comp tendsto_fst
    have t : Tendsto (fun q => q.1.2) (L ×ˢ 𝓝 w) (𝓝[≠] 0) :=
      (tendsto_snd.comp tendsto_fst).mono_right (nhdsGT_le_nhdsNE _)
    have v := d.tendsCAt.tendsto_slope x tendsto_snd t
    rw [← jacmat_mulVec] at v
    have x' := x.add ((t.mono_right nhdsWithin_le_nhds).smul tendsto_snd)
    rw [zero_smul, add_zero] at x'
    have dc := d.continuousAt.tendsto
    obtain ⟨h, k⟩ := short r (i.2.mapsTo hy) (dc.comp x) (dc.comp x') v
    have k := ((cb.tendsto.comp x).matrix_inv db).matrix_mulVec k
    have eq : (B y)⁻¹ *ᵥ jacmat z.f y *ᵥ w = (P (z.h.cone y))⁻¹ *ᵥ w := by
      have j : (jacmat z.f y).det ≠ 0 := i.2.det y hy
      rw [show B y = _ * _ from rfl, Matrix.mul_inv_rev, mulVec_mulVec, mul_assoc,
        nonsing_inv_mul _ j.isUnit, mul_one]
    rw [eq] at k
    have ε := R.error w (mem_closedBall_zero_iff.mp hw)
    filter_upwards [h, (k.sub tendsto_snd).norm.eventually (gt_mem_nhds ε)] with q h k
    exact ⟨h, by rw [Coord.inv_smul, smul_mulVec, ← mulVec_smul]; exact k.le⟩
  have height : Tendsto (fun p => ‖p.2 • B p.1‖) L (𝓝 0) := by
    simpa using ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul
      (cb.tendsto.comp tendsto_fst) : Tendsto _ L _).norm
  have g : ∀ᶠ q in L, Good c c.device z.f q.1 q.2 := by
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [all, tendsto_fst u, tendsto_fst.eventually (cone.eventually hg),
      tendsto_snd.eventually pos, height.eventually (gt_mem_nhds zero_lt_one)]
      with ⟨x,t⟩ all hx h ht height
    obtain ⟨a, ha, e⟩ := i.2.cone x hx
    obtain ⟨b, hb, f⟩ := h.cone
    refine ⟨⟨z.f x, t • B x, Real.sqrt (t ^ 2 * (a*b))⟩, rfl,
      ⟨Real.sqrt_pos.mpr ?_, ?_, ?_, height.le⟩, fun w hw => all w (mem_closedBall_zero_iff.mpr hw)⟩
    · positivity
    · dsimp [B]
      rw [det_smul, det_mul]
      exact mul_ne_zero (pow_ne_zero _ ht.ne') (mul_ne_zero (i.2.det x hx) h.det)
    · dsimp [B]
      rw [c.pull_smul _ ht, Cone.pull_mul, jacmat_eq_jac, e, Cone.pull_scale, f,
        Cone.scale_scale, Cone.scale_scale, Real.sq_sqrt (by positivity), mul_assoc]
  obtain ⟨A,a,K,k,h⟩ := mem_prod_iff.mp g
  obtain ⟨t,p,m⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp k
  exact ⟨t, p, (eventually_mem_set.mpr a).mono fun x hx r hr => @h (x,r) ⟨hx, m hr⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Tiny
