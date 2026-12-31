module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cyl.Base

open scoped Names

open_stabilization_methods

/-!
A ray trapped in an I disk stays in the inner disk.
Uniform positive radial speed on a collar, by periodicity.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Cyl SmoothBranching.Cyl.Base

open SmoothBranching.Bichar SmoothBranching.Geometry _root_.Set _root_.Filter
open scoped Topology Matrix.Norms.Elementwise

private def speed (g : Met) (t : ℝ) (x p : V 3) :=
  dir x ⬝ᵥ Bichar.vel (g (tx t x)) p

variable {g : Fabric} {p : ℕ}

private lemma nonzero {x : V 3} (hx : rad x ∈ Icc 0.112 0.14) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)

private lemma speed_pos (h : Base g) {x q : V 3}
    (t : ℝ) (hx : rad x ∈ Icc 0.112 0.14) (hq : q ≠ 0) :
    0 < speed (gi g) t x q := by
  have hz : rad (sp (tx t x)) ∈ Icc 0.112 0.14 := by simpa
  have hs := h.sliced_i hz.2
  have hh := h.rad_i hz _ (tang_causal hs hq) (fun e => one_ne_zero (congrFun e 0))
  have hf : HasFDerivAt (fun z => rad (sp z))
      ((fderiv ℝ rad (sp (tx t x))).comp (spCLM 3)) (tx t x) :=
    (differentiableAt_rad (nonzero hz)).hasFDerivAt.comp _ (spCLM 3).hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, sp_tx, fderiv_rad (nonzero hx)] at hh
  exact hh

private lemma contVel {Z : Type} [TopologicalSpace Z] {x : Z} {f : Z → Mat 4 4} {q : Z → V 3}
    (hf : ContinuousAt f x) (hq : ContinuousAt q x)
    (hs : Sliced (f x)) (hne : q x ≠ 0) :
    ContinuousAt (fun y => Bichar.vel (f y) (q y)) x := by
  exact (cd_vel (n := 1) hs hne).continuousAt.comp (f := fun y => (f y, q y))
    (hf.prodMk_nhds hq)

private lemma speed_floor (h : Base g) (cd : ContDiffOn ℝ 2 g X)
    (hp : 0 < p) (he : Echo p g) :
    ∃ c > 0, ∀ t x q, rad x ∈ Icc 0.112 0.14 → q ≠ 0 →
      c ≤ speed (gi g) t x q := by
  let K := {x : V 3 | rad x ∈ Icc 0.112 0.14}
  let Z := K ×ˢ {q : V 3 | rad q = 1}
  let T := Icc 0 (0 + Cyl.shift p)
  have hk : IsCompact K :=
    (isCompact_rad_le _).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2)
  have hz : IsCompact (T ×ˢ Z) := isCompact_Icc.prod (hk.prod (isCompact_rad_eq _))
  have ne (q : V 3) (hq : rad q = 1) : q ≠ 0 :=
    rad_pos_iff.mp (by rw [hq]; exact one_pos)
  have hc : ContinuousOn (fun v => speed (gi g) v.1 v.2.1 v.2.2) (T ×ˢ Z) := by
    rintro ⟨t, x, q⟩ ⟨_, hx, hq⟩
    have hs := h.sliced_i (x := tx t x) (by simpa using hx.2)
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.dotProduct ?_ ?_
    · exact (contDiffAt_dir (k := 1) (nonzero hx)).continuousAt.comp
        (f := fun v : ℝ × V 3 × V 3 => v.2.1)
        (continuous_fst.comp continuous_snd).continuousAt
    · apply contVel
      · exact (((contDiff_back (by decide) cd _).continuous.comp
          ((txCLE 3).continuous.comp (continuous_fst.prodMk
            (continuous_fst.comp continuous_snd))))).continuousAt
      · exact (continuous_snd.comp continuous_snd).continuousAt
      · exact hs
      · exact ne q hq
  obtain ⟨c, hpos, hf⟩ := hz.exists_forall_le' hc fun v hv =>
    speed_pos h _ hv.2.1 (ne _ hv.2.2)
  refine ⟨c, hpos, fun t x q hx hq => ?_⟩
  have per : Function.Periodic (fun t => speed (gi g) t x (dir q)) (Cyl.shift p) := by
    intro t
    have be : gi g (tx (t + Cyl.shift p) x) = gi g (tx t x) := by
      simpa only [← tx_add, add_zero] using he.back .i (tx t x)
    simp only [speed, be]
  have im := per.image_Icc (shift_pos (Int.natCast_pos.mpr hp)) 0
  obtain ⟨u, hu, heq⟩ := im.symm.subset (mem_range_self t)
  have b := hf (u, x, dir q) ⟨hu, hx, rad_dir hq⟩
  dsimp only at heq b
  rwa [heq, speed, show dir q = (rad q)⁻¹ • q from rfl,
    vel_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hq))] at b

public lemma trapped_inner [DiskPastAPI] (h : Base g) (cd : ContDiffOn ℝ 2 g X)
    (hp : 0 < p) (he : Echo p g) {s : ℝ} {a : Phase}
    (hl : ∀ u, Lives (gi g) s a u)
    (hr : ∀ u, rad (ray (gi g) s a u).1 ≤ 0.14)
    (t : ℝ) : rad (ray (gi g) s a t).1 ≤ 0.112 := by
  let e := ray (gi g) s a
  let r := fun u => rad (e u).1
  by_contra bad
  have band (u) (hu : t ≤ u) : r u ∈ Icc 0.112 0.14 := by
    refine ⟨le_of_not_gt fun hus => bad ?_, hr u⟩
    let through := (h.setup_i cd (by norm_num)).disk_past
      (s := u) (e := e u) hus.le (hl u).finish.2 hu
    have hb := through.finish.2
    rw [sp_tx, show e u = ray _ _ _ _ from rfl, (hl u).comp (hl t)] at hb
    exact hb
  obtain ⟨c, hc, law⟩ := speed_floor h cd hp he
  have der (u) (hu : t ≤ u) :
      HasDerivAt r (speed (gi g) u (e u).1 (e u).2) u := by
    rw [speed, ← fderiv_rad (nonzero (band u hu))]
    exact (differentiableAt_rad (nonzero (band u hu))).hasFDerivAt.comp_hasDerivAt _ (hl u).deriv.fst
  have cont : ContinuousOn r (Ici t) :=
    fun u hu => (der u hu).continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ r (interior (Ici t)) :=
    fun u hu => (der u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have mvt := (convex_Ici t).mul_sub_le_image_sub_of_le_deriv cont diff (C := c) (by
    intro u hu
    rw [(der u (interior_subset hu)).deriv]
    exact law _ _ _ (band u (interior_subset hu)) (hl u).finish.2)
  have hh : t ≤ t + c⁻¹ := le_add_of_nonneg_right (inv_pos.mpr hc).le
  have hb := mvt t self_mem_Ici _ (mem_Ici.mpr hh) hh
  rw [add_sub_cancel_left, mul_inv_cancel₀ hc.ne'] at hb
  have gap := hb.trans (sub_le_self _ (rad_nonneg _))
  exact (by norm_num : ¬(1 : ℝ) ≤ 0.14) (gap.trans (hr _))

public lemma arena_resize [DiskPastAPI] (h : Base g) (cd : ContDiffOn ℝ 3 g X)
    (hp : 0 < p) (he : Echo p g)
    {a : Sheet} {P ξ R R' : ℝ} (ha : a.Arena (gi g) P R ξ)
    (hb : ∀ s x, a.r s x < 0.112)
    (hr : 0.112 ≤ R) (hr' : R' ∈ Icc 0.112 0.14) :
    a.Arena (gi g) P R' ξ := by
  have cd₂ := cd.of_le (show 2 ≤ _ from by decide)
  refine ⟨{ ha.setting with
    inside := fun s x => ⟨(ha.setting.inside s x).1, (hb s x).trans_le hr'.1⟩
    setup := h.setup_i cd₂ hr'
    cd := fun _ _ => (contDiff_back (by decide) cd _).contDiffAt
  }, ha.gentle, ?_⟩
  intro s e ht
  have hl := h.trapped_inner cd₂ hp he (fun t => (ht t).lives)
    (fun t => by simpa using (ht t).finish.2.trans hr'.2)
  refine ha.only s e fun t => ⟨(ht t).lives, fun u _ => ?_⟩
  exact ⟨(ht u).finish.1, by simpa using (hl u).trans hr⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cyl.Base
