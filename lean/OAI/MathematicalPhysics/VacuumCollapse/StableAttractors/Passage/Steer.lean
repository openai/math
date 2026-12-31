module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Helm
import Mathlib.Topology.MetricSpace.Thickening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvGronwall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Perturbing horizontal paths

We use ODEs only at an early enough slice that the paths in question
are wandering around a nonfocal phase. This file has no switching;
all the path ODEs are within a single slice.

For the comparison we push the solution through the (near-value-identity)
correction. On a fixed tube the corrected velocities converge,
including when tested at actual solution points. Consequently we can
use a standard Grönwall argument, and do not have to invert the correction.

Output: `Glaze.steer`. Unlike the spacetime trajectories being studied
with this tool, our arcs are artificial: their derivative is a fast
*variation* of a launch, not a physical velocity. See `Escape`, `Helm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open Cyl
open Ray Filter Topology

section Observe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near this reference point, a near-identity observer sees the correct velocity. -/
private def Sees (V : E → E) (v R : ℋ (E → E)) (D : ℋ (Set E)) (y : E) :=
  CAt 1 V y ∧ ∀ z : ℋ E, Cv z y →
    Ev (z ∈ D ∧ CAt 1 v z ∧ DifferentiableAt ℝ R z) ∧
    Cv (R z) y ∧ Cv (fderiv ℝ R z (v z)) (V y)

variable {V : E → E} {v R : ℋ (E → E)} {D : ℋ (Set E)} {p : ℝ → E}

private lemma compare
    {T : Set E} (hc : IsCompact T) (hs : ∀ y ∈ T, Sees V v R D y)
    (hp : ∀ t ∈ line, p t ∈ T ∧ HasDerivAt p (V (p t)) t)
    {f : ℋ (ℝ → E)} {b : ℋ ℝ} (hb : Ev (b ∈ line)) (hi : Cv (f 0) (p 0))
    (hf : Ev (∀ t ∈ Icc 0 b, f t ∈ T ∧ HasDerivAt f (v (f t)) t)) :
    Cv (f b - p b) 0 := by
  have hl : LocallyLipschitzOn T V := by
    intro y hy
    obtain ⟨K, _, hu, h⟩ := (hs y hy).1.exists_lipschitzOnWith
    exact ⟨K, _, mem_nhdsWithin_of_mem_nhds hu, h⟩
  obtain ⟨K, hl⟩ := hl.exists_lipschitzOnWith_of_compact hc
  let F : ℋ (ℝ → E) := fun t => R (f t) - p t
  have h0 : Cv (F 0) 0 := by
    rw [← sub_self (p 0)]
    exact ((hs _ (hp _ left_line).1).2 _ hi).2.1.subC cv_const
  have hF : Cv (F b) 0 := by
    refine cv_gronwall (K := K) hb h0 (fun t ht δ hδ => ?_)
    have psol := (hb.and ht).mono fun ⟨hb, ht⟩ => hp t ⟨ht.1, ht.2.trans hb.2⟩
    have fsol := (hf.and ht).mono fun ⟨hf, ht⟩ => hf t ht
    obtain ⟨x, hx, cx⟩ := exists_cv_mem hc (psol.mono fun h => h.1)
    obtain ⟨y, hy, cy⟩ := exists_cv_mem hc (fsol.mono fun h => h.1)
    obtain ⟨hd, cr, cv⟩ := (hs _ hy).2 _ cy
    have slope := (cv.subC (cx.post (hs _ hx).1.continuousAt)).normC
    have bound := ((Cv.constC (K : ℝ)).mulC (cr.subC cx).normC).addC (Cv.constC δ)
    have cost := slope.ltC bound ((hl.norm_sub_le hy hx).trans_lt (lt_add_of_pos_right _ hδ))
    evt [psol, fsol, hd, cost] with hp hf hd cost
    exact ⟨_, (hd.2.2.hasFDerivAt.comp_hasDerivAt _ hf.2).sub hp.2, cost.le⟩
  obtain ⟨y, hy, cy⟩ := exists_cv_mem hc ((hf.and hb).mono fun ⟨hf, hb⟩ => (hf b ⟨hb.1, le_rfl⟩).1)
  apply hF.nearC
  simp only [F, sub_sub_sub_cancel_right]
  simpa only [sub_self] using cy.subC ((hs _ hy).2 _ cy).2.1

/-- Path stability for velocity convergence through an observer `R`.
Take a compact tube on which observation is safe; use Grönwall on the
*observed* error to rule out a first exit of the *unobserved* path. -/
private lemma observe [FiniteDimensional ℝ E]
    (hs : ∀ t ∈ line, ∀ᶠ y in 𝓝 (p t), Sees V v R D y)
    (hp : ∀ t ∈ line, HasDerivAt p (V (p t)) t)
    {x : ℋ E} (cx : Cv x (p 0)) :
    ∃ f : ℋ (ℝ → E),
      Ev (f 0 = x ∧ ∀ t ∈ line, f t ∈ D ∧ HasDerivAt f (v (f t)) t) ∧
      ∀ t : ℋ ℝ, Ev (t ∈ line) → Cv (f t - p t) 0 := by
  -- Compact tube T, width δ, within which observation works.
  have cp : ContinuousOn p line :=
    fun _ h => (hp _ h).continuousAt.continuousWithinAt
  have hc := isCompact_Icc.image_of_continuousOn cp
  have hsub : p '' line ⊆ interior {y | Sees V v R D y} := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hs t ht)
  obtain ⟨δ, hd, hT⟩ := hc.exists_cthickening_subset_open isOpen_interior hsub
  let T := Metric.cthickening δ (p '' line)
  have safe : ∀ y ∈ T, Sees V v R D y := fun _ h => hT.trans interior_subset h
  have mem {t y} (ht : t ∈ line) (hy : ‖y - p t‖ ≤ δ) : y ∈ T :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ ht) (by rwa [dist_eq_norm])
  have base {t} (ht : t ∈ line) := mem ht (y := p t) (by simp [hd.le])
  have reg : Ev (∀ y ∈ T, y ∈ D ∧ CAt 1 v y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    obtain ⟨z, hz, cy⟩ := exists_cv_mem hc.cthickening hy
    exact ((safe _ hz).2 y cy).1.mono fun h => ⟨h.1, h.2.1⟩
  -- If we have solved the actual equation through b, in T,
  -- we have the desired error estimate there.
  let f : ℋ (ℝ → E) := fun t => Ode.flow (fun _ => v) 0 t x
  have ci : Cv (f 0) (p 0) := cx.congr_ev (.all Ode.flow_self.symm)
  have error (b : ℋ ℝ) (hb : Ev (b ∈ line))
      (h : Ev (∀ t ∈ Icc 0 b, f t ∈ T ∧ HasDerivAt f (v (f t)) t)) : Cv (f b - p b) 0 :=
    compare hc.cthickening safe (fun _ ht => ⟨base ht, hp _ ht⟩) hb ci h
  -- In particular bootstrap: if solved through b with error ≤ δ,
  -- the error at b is < δ. Hence we can solve through 1 in T.
  have he : uIcc (0 : ℝ) 1 = line := uIcc_of_le zero_le_one
  have hz : ‖(0 : E)‖ < δ := norm_zero.trans_lt hd
  obtain ⟨hf, hb⟩ := Ode.flows_tube (v := fun _ => v) (w := fun _ => δ)
    (.all continuousOn_const) (.all (he.symm ▸ cp))
    (((cx.subC cv_const).normC.lt_constC (by rw [sub_self]; exact hz)).mono fun h => h.le)
    (by
      intro t ht y hy
      evt [reg, he ▸ ht, hy] with r ht hy
      exact Ode.regular_of_contDiffAt ((r y (mem ht hy)).2.comp (t, y) contDiffAt_snd)
        (by simp))
    (by
      intro b hb ho h
      rw [he] at hb
      refine (error b hb ?_).normC.lt_constC hz
      evt [hb, ho, h] with hb ho h
      intro t ht
      exact ⟨mem ⟨ht.1, ht.2.trans hb.2⟩ (h _ (Icc_subset_uIcc ht)),
        (ho.mono (Icc_subset_uIcc ht)).hasDerivAt⟩)
  rw [he] at hb
  have sol : Ev (∀ t ∈ line, f t ∈ T ∧ HasDerivAt f (v (f t)) t) := by
    evt [hf, hb] with hf hb
    exact fun t ht => ⟨mem ht (hb t ht), (hf.mono (Icc_subset_uIcc ht)).hasDerivAt⟩
  refine ⟨f, ?_, ?_⟩
  · evt [reg, sol] with r s
    exact ⟨Ode.flow_self, fun t ht => ⟨(r _ (s t ht).1).1, (s t ht).2⟩⟩
  · intro b hb
    apply error b hb
    evt [sol, hb] with s hb
    exact fun t ht => s t ⟨ht.1, ht.2.trans hb.2⟩

end Observe

/-- Observe through a map of directions and then restore frequency. -/
private def restore (f : Phase 3 → Phase 3) (z : Phase 3) :=
  dil (freq z) (f z)

private lemma Helm.restore_drive
    {g : GField} {h : Horizon} {u : ℝ} {z : Phase 3}
    (p : Helm g h u z) (x : X 3) (k : ℝ)
    {f : Phase 3 → Phase 3} {f' : Phase 3 →L[ℝ] Phase 3} (hf : HasFDerivAt f f' z) :
    let v := drive g h u x k z
    DifferentiableAt ℝ (restore f) z ∧
    fderiv ℝ (restore f) z v = dil (freq z) (f' v) := by
  intro v
  have d := hf.fst.prodMk (((freq_reg p.ne).diff (by simp)).hasFDerivAt.smul hf.snd)
  refine ⟨d.differentiableAt, (DFunLike.congr_fun d.fderiv v).trans (Prod.ext rfl ?_)⟩
  change freq z • (f' v).2 + fderiv ℝ freq z v • (f z).2 = freq z • (f' v).2
  have e : z.2 ⬝ᵥ v.2 = 0 := (p.hoist_spec _).2.2
  rw [freq_der p.ne, e, mul_zero, zero_smul, add_zero]

private lemma Helm.drive_dir
    {g : GField} {h : Horizon} {u : ℝ} {z : Phase 3}
    (p : Helm g h u z) (x : X 3) (k : ℝ) :
    drive g h u x k z = dil (freq z) (drive g h u x k (dir z)) := by
  have e := (p.restore_drive x k ((dir_reg p.ne).diff (by simp)).hasFDerivAt).2
  obtain ⟨he, hv, -⟩ := p.hoist_spec (rudder x k z)
  unfold drive at e ⊢
  rw [show restore dir = id by exact funext dil_dir, fderiv_id,
    p.d_fast hv, he] at e
  rw [rudder_dir]
  exact e

namespace Glaze
variable {g₀ : Pair} {h₀ : Side → Horizon} {g : ℋ Pair} {h : ℋ (Side → Horizon)}
  {c : ℋ (Side → Corr)} {B : ℋ ℝ} {D : Set (ℝ × Phase 3)}
  (a : Glaze g₀ h₀ g h c B D)
  {u₀ : ℝ} {u : ℋ ℝ} (ct : Cv (u - B) u₀)
  {x₀ : X 3} {x : ℋ (X 3)} (cx : Cv x x₀)
  {k₀ : ℝ} {k : ℋ ℝ} (ck : Cv k k₀)
include a ct cx ck

omit cx ck in
private lemma sight {z₀ : Phase 3} {z : ℋ (Phase 3)} (cz : Cv z z₀) (hx : len z₀.1 < 1)
    (p : Safe D (g₀ .inner) (h₀ .inner) u₀ z₀) :
    Sight D (g₀ .inner) (h₀ .inner) (g .inner) (h .inner) (c .inner) B u₀ z₀ u z :=
  ⟨a.view, a.inner, p, ct, cz.dirC p.ne, (cz.fstC.lenC.lt_constC hx).mono fun h => h.le,
    cz.sndC.neC p.ne⟩

private lemma sees (y : Phase 3) (hy : len y.1 < 0.5)
    (p : Safe D (g₀ .inner) (h₀ .inner) u₀ y) :
    Sees (drive (g₀ .inner) (h₀ .inner) u₀ x₀ k₀)
      (drive (g .inner) (h .inner) u x k)
      (restore (fun z => Corr.act (c .inner) (u, z)))
      {z | len z.1 < 0.5 ∧ Helm (g .inner) (h .inner) u z} y := by
  refine ⟨p.drive_reg _ _, ?_⟩
  intro z cz
  have s := a.sight ct cz (hy.trans (by norm_num)) p
  let R : ℋ (Phase 3 → Phase 3) := restore (fun z => Corr.act (c .inner) (u, z))
  let v : ℋ (Phase 3) := drive (g .inner) (h .inner) u x k z
  have d : Ev (DifferentiableAt ℝ R z ∧
      fderiv ℝ R z v = dil (freq z) (turn (c .inner) u z v)) := by
    evt [s.helm, a.reg .inner] with h r
    exact h.restore_drive x k ((r.reg u h.ball h.ne).diff1.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right u z))
  refine ⟨?_, ?_, ?_⟩
  · evt [s.helm, cz.fstC.lenC.lt_constC hy, d] with h hz d
    exact ⟨⟨hz, h⟩, h.drive_reg _ _, d.1⟩
  · rw [← dil_dir y]
    exact cz.freqC.dilC s.act
  · rw [p.toHelm.drive_dir]
    exact (cz.freqC.dilC (s.turn_drive cx ck)).congr_ev (d.mono fun h => h.2.symm)

/-- Perturb the arc in a new world; also allows a small perturbation of
the controls. We ask that comparison cover the past of nearby launches. -/
lemma steer {pole₀ : ℝ → Phase 3} {pole : ℋ (ℝ → Phase 3)} {p : ℝ → Phase 3}
    (arc : RudderArc g₀ h₀ pole₀ u₀ x₀ k₀ p)
    (cs : Cv (dir (pole u)) (dir (pole₀ u₀)))
    (room : ∀ t ∈ line, ∀ᶠ y in 𝓝 (p t),
      ∀ r ≤ u₀, (r, dflow (g₀ .inner) u₀ r (dir y)) ∈ D) :
    ∃ f : ℋ (ℝ → Phase 3), Ev (RudderArc g h pole u x k f) ∧
      ∀ t : ℋ ℝ, Ev (t ∈ line) → Cv (f t - p t) 0 := by
  have near (t) (ht : t ∈ line) : ∀ᶠ y in 𝓝 (p t),
      len y.1 < 0.5 ∧ Helm (g₀ .inner) (h₀ .inner) u₀ y := by
    refine eventually_of_follows fun z cz => Ev.and_iff.mpr ⟨?_, ?_⟩
    · exact Cv.lt_constC (Cv.lenC (Cv.fstC cz)) (arc.inside _ ht).1
    · exact (a.base.fixed.sight (Cv.zero_centerC u₀) cz
        (arc.lt ht) ⟨arc.helm a.base ht, fun _ _ => trivial⟩).helm
  obtain ⟨f, hf, cf⟩ := observe
    (fun t ht => ((room t ht).and (near t ht)).mono fun y h =>
      a.sees ct cx ck y h.2.1 ⟨h.2.2, h.1⟩)
    (fun _ ht => (arc.der_eq a.base ht) ▸ arc.der ht)
    (arc.start.symm ▸ cs)
  refine ⟨f, ?_, cf⟩
  evt [hf] with h
  refine ⟨h.1, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨ha, b⟩, -⟩ := h.2 t ht
    exact ⟨ha, b.ne, b.proj⟩
  · obtain ⟨⟨-, b⟩, d⟩ := h.2 t ht
    dsimp only
    rw [d.deriv]
    obtain ⟨he, hv, ht⟩ := b.hoist_spec (rudder x k (f t))
    exact ⟨d, hv, ht, he⟩

end Glaze

lemma RudderArc.perturb
    {g : Pair} {h : Side → Horizon} {pole : ℝ → Phase 3} {u : ℝ}
    {x₀ : X 3} {x : ℋ (X 3)} {k₀ : ℝ} {k : ℋ ℝ} {p : ℝ → Phase 3}
    (arc : RudderArc g h pole u x₀ k₀ p) (w : World g h) (cx : Cv x x₀) (ck : Cv k k₀) :
    ∃ f : ℋ (ℝ → Phase 3), Ev (RudderArc g h pole u x k f) ∧
      ∀ t : ℋ ℝ, Ev (t ∈ line) → Cv (f t - p t) 0 :=
  w.fixed.steer (Cv.zero_centerC u) cx ck arc cv_const
    (fun _ _ => Eventually.of_forall fun _ _ _ => trivial)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
