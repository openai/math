module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Epoch working radius

* `exists_workGraph`: draw a smooth radial graph for the work
  boundary by finding the first root on each spoke (positive
  derivative in positive-radius direction at the target
  gives smoothness, no further roots in the tube).
* `work_graph_bd`: subpower derivative bounds for this graph, by
  implicit differentiation; use the graph equation `Spoke.edge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Accelerate

noncomputable section

open Extensions
open scoped Dominance

open Cyl hiding radial
open Wedge Set _root_.Filter Topology

/-! ## Smooth work graphs and subpower estimates -/

namespace Spoke

def along (x : X 4) (t : ℝ) := X.cons (x 0) (t • ang (X.tail x))

variable {x : X 4} {t : ℝ}

theorem radius (hx : 0 < rad x) (ht : 0 ≤ t) : rad (along x t) = t := by
  simp [along, rad, len_smul, len_ang (len_pos.mp hx), abs_of_nonneg ht]

theorem angle (x) (ht : 0 < t) : ang (X.tail (along x t)) = ang (X.tail x) := by
  simp [along, ang_smul ht]

theorem self (x : X 4) : along x (rad x) = x := by simp [along, rad]

theorem speed (x t) :
    HasDerivAt (along x) (X.cons 0 (ang (X.tail x))) t :=
  (hasDerivAt_const t (x 0)).xcons (by
    simpa using (hasDerivAt_id' t).smul_const (ang (X.tail x)))

variable [Epoch] [Cur] (a : ℝ)

def wall (x : X 4) (t : ℝ) := radial (along x t) - a*rimDelta

theorem deriv (h : COn ⊤ radial univ) (x : X 4) (ht : 0 < t) :
    HasDerivAt (wall a x) (fderiv ℝ radial (along x t) (Cyl.radial (along x t))) t := by
  rw [Cyl.radial, angle x ht]
  exact (((h _ trivial).diff le_top).along_path (speed x t) rfl).sub_const _

variable {a}

-- For any such graph the defining function must hit its target on the boundary.

theorem edge {g : Horizon} (h : WorkGraph a g) (r : COn ⊤ radial univ) (hx : 0 < rad x) :
    wall a x (g x) = 0 := by
  have p := h.range x
  have i : g x ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) p.1, lt_trans p.2 (by norm_num)⟩
  have m (t : ℝ) (ht : t ∈ Ioo 0 1) : wall a x t ≤ 0 ↔ t ≤ g x := by
    have e : g (along x t) = g x := by rw [h.const, angle x ht.1]; exact (h.const x).symm
    have := h.mem (along x t)
    simpa [work, tube, gap, radius hx ht.1.le, ht.2.le, e, wall] using this
  refine le_antisymm ((m _ i).mpr le_rfl) ?_
  apply ge_of_tendsto ((deriv _ r _ i.1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (g x))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds i.1 i.2), self_mem_nhdsWithin] with t ht hg
  exact (not_le.mp ((m t ht).not.mpr (not_le.mpr hg))).le

end Spoke

-- A zero gives a full sublevel description on (0,1] by positive
-- slope at every zero.

theorem wall_sign {f f' : ℝ → ℝ}
    (der : ∀ u, 0 < u → HasDerivAt f (f' u) u)
    (rise : ∀ u ∈ Ioc (0 : ℝ) 1, f u = 0 → 0 < f' u)
    {t s} (ht : t ∈ Ioc 0 1) (z : f t = 0) (hs : s ∈ Ioc 0 1) :
    f s ≤ 0 ↔ s ≤ t := by
  have ahead {a b} (pa : 0 < a) (lt : a < b) (pb : b ≤ 1) : 0 ≤ f a → 0 < f b :=
    OneWay.deriv_up lt (fun _ p => der _ (pa.trans_le p.1))
      (fun _ p => rise _ ⟨pa.trans_le p.1, p.2.trans pb⟩)
  rcases lt_trichotomy s t with h|rfl|h
  · exact iff_of_true (le_of_not_gt fun p => z.symm.not_lt (ahead hs.1 h ht.2 p.le)) h.le
  · exact iff_of_true z.le le_rfl
  · exact iff_of_false (ahead ht.1 h hs.2 z.ge).not_ge h.not_ge

open Spoke

set_option backward.isDefEq.respectTransparency.types false in
public theorem exists_workGraph [Epoch] [Cur] {a : ℝ} (h : COn ⊤ radial univ)
    (pe : Periodic radial Δ)
    (lo : ∀ x, rad x ≤ 0.23 → radial x < a*rimDelta)
    (hi : ∀ x, rad x = 0.27 → a*rimDelta < radial x)
    (rise : ∀ x ∈ tube 1, radial x = a*rimDelta →
      0 < fderiv ℝ radial x (Cyl.radial x)) :
    ∃ g, WorkGraph a g := by
  classical
  let g : Horizon := fun x => if 0 < rad x then firstZero 0 (wall a x) else 0.25

  -- The first root and transversality, for nonzero radius.
  have ct (x) : Continuous (wall a x) :=
    continuous_iff_continuousAt.mpr fun _ =>
      ((h _ trivial).continuousAt.comp (Spoke.speed ..).continuousAt).sub continuousAt_const
  have l (x) : wall a x 0 < 0 := sub_neg.mpr (lo _ (by norm_num [rad, along]))
  have result (x) (hx : 0 < rad x) :
      FirstZero 0 (wall a x) (g x) ∧ g x ∈ Ioo 0.23 0.27 := by
    have u : 0 < wall a x 0.27 := sub_pos.mpr (hi _ (radius hx (by norm_num)))
    obtain ⟨t, p, z⟩ := exists_firstZero_ivt (by norm_num) (ct x).continuousOn (l x) u.le
    rw [show g x = t by simpa [g, hx] using z.eq]
    refine ⟨z, lt_of_not_ge (fun he => ?_), p.lt_of_ne (by rintro rfl; exact u.ne' z.zero)⟩
    exact (lo _ ((radius hx z.lt.le).le.trans he)).ne (sub_eq_zero.mp z.zero)
  have bounds (x) : g x ∈ Ioo 0.23 0.27 := by
    by_cases hx : 0 < rad x
    · exact (result x hx).2
    norm_num [g, hx]
  have rise' (x) (hx : 0 < rad x) (t) (p : t ∈ Ioc 0 1) (s : wall a x t = 0) :
      0 < fderiv ℝ radial (along x t) (Cyl.radial (along x t)) :=
    rise _ ((radius hx p.1.le).le.trans p.2) (sub_eq_zero.mp s)

  refine ⟨g, ?_, ?_, bounds, ?_, ?_⟩
  · intro x
    have e : wall a (X.cons (x 0) (ang (X.tail x))) = wall a x :=
      funext fun _ => by simp [wall, along]
    by_cases hx : X.tail x = 0
    · simp [g, hx, rad]
    simp [g, e, rad, len_ang hx, len_pos.mpr hx]
  · -- Smoothness: the root varies smoothly by the implicit function theorem.
    intro x hx
    obtain ⟨z, b⟩ := result x hx
    have reg (t : ℝ) : CAt ⊤ (Function.uncurry (wall a)) (x, t) := by
      have d : CAt ⊤ (fun p => ang (X.tail p.1)) (x, t) :=
        (contDiffAt_ang (len_pos.mp hx)).comp (x, t) contDiffAt_fst.xtail
      have f : CAt ⊤ (Function.uncurry along) (x, t) :=
        ((Axes.coord (E := X 4) 0).contDiff.comp contDiff_fst).contDiffAt.xcons
          (contDiffAt_snd.smul d)
      exact ((h _ trivial).comp _ f).sub contDiffAt_const
    have p := rise' x hx (g x) ⟨z.lt, b.2.le.trans (by norm_num)⟩ z.zero
    have e := (Spoke.deriv a h x z.lt).unique ((reg _).diff le_top).along_right
    refine (z.stable (a := fun _ => 0) continuousAt_const (fun t _ => (reg t).continuousAt)
      (by decide) (reg _) (e ▸ p.ne')).1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact ite_eq_left hy
  · intro x
    have e : wall a (x + X.cons Δ 0) = wall a x := by
      ext
      simp only [wall, show ∀ t, along (x+X.cons Δ 0) t = along x t + X.cons Δ 0
        from fun _ => by simp [along, ←X.cons_add], pe _]
    simp [g, e, rad]
  · -- Sublevel description by no re-crossing
    intro x
    simp only [work, tube, gap, mem_ofPred, sub_nonpos]
    by_cases hx : 0 < rad x
    · have iff (p : rad x ≤ 1) : radial x ≤ a*rimDelta ↔ rad x ≤ g x := by
        obtain ⟨z, b⟩ := result x hx
        simpa [wall, Spoke.self] using wall_sign (fun _ => Spoke.deriv a h x)
          (rise' x hx) ⟨z.lt, b.2.le.trans (by norm_num)⟩ z.zero ⟨hx, p⟩
      constructor
      · exact fun m => (iff m.1).mp m.2
      · intro p
        have i := (p.trans (bounds x).2.le).trans (by norm_num : (0.27 : ℝ) ≤ 1)
        exact ⟨i, (iff i).mpr p⟩
    · have t := (not_lt.mp hx).trans (by norm_num : (0 : ℝ) ≤ 0.23)
      exact iff_of_true ⟨t.trans (by norm_num), (lo x t).le⟩ (t.trans (bounds x).1.le)

open Gauge

-- All derivatives by radial homogeneity: freeze the dilation bringing us to
-- the unit sphere, then use smoothness there. The cutoff means this dilation
-- costs bounded factors.

theorem sym_along {x : ℋ (X 4)} (hx : Ev (0.01 ≤ rad x)) {t : ℋ ℝ} (ht : K.g.Dom t 1) :
    K.g.Drift ⊤ (Function.uncurry along) (x, t) 1 1 := by
  have pos : Ev (0 < rad x) := hx.mono fun h => lt_of_lt_of_le (by norm_num) h
  obtain ⟨θ, pθ, cθ⟩ := exists_cv_mem (isCompact_shell 3) (pos.mono fun p => ang_mem (len_pos.mp p))
  have i : K.g.Drift ⊤ (fun p => p) (x, t) 1 1 := Drift.id
  let f : ℋ (X 4 × ℝ → X 3) := fun p => (rad x)⁻¹ • X.tail p.1
  have d : K.g.Drift ⊤ f (x, t) 1 1 := by
    refine Drift.of_linear ((rad x)⁻¹ • (X.tailL 3).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (fun j => ?_)
    simp only [smul_apply, Pi.one_apply]
    exact Dom.smul (by dominance only [hx, (show (0 : ℝ) < 0.01 by norm_num)]) (by dominance only)
  have h : Cv (f (x, t)) θ := cθ
  have a := CvJet.fixed (k := ⊤) (contDiffAt_ang (ne_zero_of_mem_shell pθ)) h
  have s : K.g.Sym ⊤ (fun p => ang (X.tail p.1)) (x, t) 1 1 := by
    refine (a.sym.of_ordinary.comp (f := f) (x := (x, t)) d.fits_one).congr ?_
    evt [pos]
    exact Eventually.of_forall fun _ => (ang_smul (inv_pos.mpr pos) _).symm
  refine Drift.pi (Fin.cases (i.fst.apply 0) fun j => ?_)
  simpa using! (((i.snd.sym ht).smul s).apply j).drift

public theorem work_graph_bd [Epoch] (h : Rims) {a : ℋ ℝ} (ha : Ev (a ∈ levels))
    {g : ℋ Horizon} (hg : Ev (WorkGraph a g))
    (n : ℕ) {x : ℋ (X 4)} (hx : Ev (0.01 ≤ rad x)) :
    K.Bd 0 (tape n g x) := by
  obtain ⟨C, pc, r⟩ := h.point_pos
  have pos : Ev (0 < rad x) := hx.mono fun p => lt_of_lt_of_le (by norm_num) p
  have t : K.g.Dom (g x) 1 := by
    have p : Ev (0 < g x) := hg.mono fun w => lt_trans (by norm_num) (w.range x).1
    have b := hg.mono fun w => (w.range x).2
    dominance only [p, b]

  have hg' : K.g.Drift ⊤ g x 1 1 := by
    have sy : K.g.Sym ⊤ radial (along x (g x)) 1 1 :=
      .of_one_cost (UCAt.of_ev (r.mono fun r => r.reg _ trivial))
        (fun w _ _ => Scale.Bd.zero_iff.mp (h.derivatives w _))
    have d : K.g.Drift ⊤ (Function.uncurry (wall a)) (x, g x)
        (Sum.elim 1 fun _ => 1) ((1 : ℝ)⁻¹) := by
      simp only [inv_one]
      have c := sy.drift.comp (f := Function.uncurry along) (x := (x, g x))
        (sym_along hx t).fits_one
      exact (c.sub (Drift.const (a*rimDelta))).cost
        (by intro i; cases i <;> exact Dom.refl)

    suffices K.g.Drift ⊤ g x 1 ((1 : ℝ)⁻¹) by simpa using this
    refine d.implicit (Ev.all one_ne_zero) (UCAt.of_ev ?_) ?_ (fun v => ?_)
    · evt [pos, hg]; exact hg.reg x pos
    · evt [pos, hg, r]
      filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds pos)]
        with y p using edge hg r.reg p

    -- Transversal derivative bounded below
    let s : ℋ ℝ := fderiv ℝ radial (along x (g x)) (Cyl.radial (along x (g x)))
    have b : Ev (C⁻¹ ≤ s) := by
      evt [ha, hg, r, pos]
      have p := hg.range x
      have y : along x (g x) ∈ tube 1 :=
        (radius pos (le_trans (by norm_num) p.1.le)).le.trans (p.2.le.trans (by norm_num))
      exact r.slope _ y ((mul_le_mul_of_nonneg_right ha.1 r.delta.le).trans
        (sub_eq_zero.mp (edge hg r.reg pos)).symm.le)
    have i : K.g.Dom v ‖v*s‖ := by dominance only [b, pc]
    refine i.congr_right ?_
    evt [hg, r]
    have dj := Spoke.deriv a r.reg x (lt_trans (by norm_num) (hg.range x).1)
    change _ = ‖fderiv ℝ (wall a x) (g x) v‖
    rw [dj.hasFDerivAt.fderiv]
    rfl

  exact Scale.Bd.zero_iff.mpr (.pi (fun w => (hg'.sym t).bound_one w.val le_top trivial))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
