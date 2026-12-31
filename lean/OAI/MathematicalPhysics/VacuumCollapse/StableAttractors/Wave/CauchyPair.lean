module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKPost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

-- internal

/-!
# Conversion between spatial-pair and spacetime solutions

In particular, going from pairs to spacetime requires ambient
extension across the slab ends. We verify CK hypotheses by
providing the interior jet through order 2.

To commute time and space derivatives (`mixed`), bundle the spatial
fields. Inside, differentiability in time then lifts to `Fld`:
the continuous candidate derivative passes all point probes. Spatial
derivatives at a point are just applications of continuous linear maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

noncomputable section

section
namespace Cauchy

variable {a b : ℝ}

/-- Uniform cones for the time slab. -/
public theorem slab_cones (hab : a < b) :
    ∃ δ, CKCones (slab (Icc a b)) univ δ δ := /-impl-/ by
  obtain ⟨r, hr, h⟩ := (lipDomain_Icc hab).commonCones isCompact_Icc.isBounded
  suffices hc : CommonCones {slab (Icc a b)} r from
    ⟨_, (hc.mono (min_le_left _ 1)).ckCones (lt_min hr one_pos) (min_le_right ..)⟩
  have c : Continuous (fun y : X 4 => y 0) := continuous_apply _
  intro x
  obtain ⟨v, hv, hi⟩ := h (x 0)
  refine ⟨fun _ => v, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => hv), ?_⟩
  rintro _ rfl y hy hd w hw t ht
  exact preimage_interior_subset_interior_preimage c
    (hi _ rfl (y 0) (c.closure_preimage_subset _ hy) ((dist_le_pi_dist y x 0).trans hd)
      (w 0) ((dist_le_pi_dist w (fun _ => v) 0).trans hw) t ht)

-- begin internal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Local CK criterion -/

section
variable {s : Set (X 4)} {k : ℕ} {f : X 4 → E}

/-- Local bounds on interior jets. -/
structure Ready (k : ℕ) (f : X 4 → E) (s : Set (X 4)) : Prop where
  cont : ContinuousOn f s
  localBd : ∀ K ⊆ s, IsCompact K → ∀ᶠ M in atTop, CKBd k f K M

theorem Ready.base (h : ContinuousOn f s) : Ready 0 f s := by
  refine ⟨h, fun K hs hK => ?_⟩
  obtain ⟨A, hb⟩ := hK.exists_bound_of_continuousOn (h.mono hs)
  have sub := closure_minimal interior_subset hK.isClosed
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop A] with M hp hm
  exact CKBd.base hp (h.mono (sub.trans hs)) (fun z hz => (hb z (interior_subset hz)).trans hm)

theorem Ready.step (h : ContinuousOn f s) (g : Fin 4 → X 4 → E)
    (hg : ∀ i, Ready k (g i) s)
    (hd : ∀ i z, z ∈ interior s → HasLineDerivAt ℝ f (g i z) z (axis (X 4) i)) :
    Ready (k+1) f s := by
  refine ⟨h, fun K hs hK => ?_⟩
  filter_upwards [(Ready.base h).localBd _ hs hK,
    eventually_all.mpr fun i => (hg i).localBd _ hs hK] with M hf hg
  exact CKBd.succ hf.nonneg hf.continuousOn (fun z hz => hf.norm_apply_le (subset_closure hz))
    g hg (fun i z hz => hd i z (interior_mono hs hz))

theorem Ready.ck (h : Ready k f s) (hs : IsClosed s) (x) : CKAt k f s x :=
  ⟨_, Metric.closedBall_mem_nhds _ zero_lt_one,
    (h.localBd _ inter_subset_left ((isCompact_closedBall _ _).inter_left hs)).exists⟩

end

/-! ## Joining spatial slices -/

def patch (u : ℝ → X 3 → E) (z : X 4) := u (z 0) z.tail

def dx (u : ℝ → X 3 → E) (i : Fin 3) (t : ℝ) : X 3 → E := pd i (u t)

variable {u v : ℝ → X 3 → E}

theorem Ready.extend [CompleteSpace E] (hab : a < b) {k : ℕ}
    (h : Ready k (patch u) (slab (Icc a b))) :
    ∃ f, COn k f (slab (Icc a b)) ∧ EqOn (slice f) u (Icc a b) := by
  obtain ⟨_, cones⟩ := slab_cones hab
  have hs : IsClosed (slab (Icc a b)) := isClosed_Icc.preimage (continuous_apply _)
  refine ⟨_, fun z _ => cones.ckExtend_cAt (fun _ => h.ck hs z)
    (h.cont.mono (fun _ hx => interior_subset hx.1)), ?_⟩
  intro t ht
  funext x
  refine (cones.ckExtend_eqOn (patch u)
    (subset_closure (show X.cons t x ∈ slab _ from ht))).trans ?_
  simp only [patch, X.cons_zero, X.tail_cons]

/-- Within-slab time derivative. -/
def Dt (I : Set ℝ) (u v : ℝ → X 3 → E) : Prop :=
  ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => u s x) (v t x) I t

variable {I : Set ℝ}

lemma Dt.congr (h : Dt I u v) {u' v'} (hu : EqOn u u' I) (hv : EqOn v v' I) : Dt I u' v' :=
  fun _ ht x => hv ht ▸ (h _ ht x).congr_of_mem (fun _ hz => congrFun (hu hz).symm x) ht

theorem Dt.eq (h : Dt I u v) (hI : UniqueDiffOn ℝ I)
    {f : X 4 → E} (hf : COn 1 f (slab I)) (he : EqOn (slice f) u I) :
    EqOn (slice (pd 0 f)) v I := by
  intro t ht
  funext x
  exact (hI t ht).eq_deriv _ (hasDerivAt_slice (hf (X.cons t x) ht).diff1).hasDerivWithinAt
    ((h.congr he.symm (fun _ _ => rfl)) t ht x)

lemma Dt.interior (h : Dt I u v) : Dt (interior I) u v :=
  fun _ ht x => (h _ (interior_subset ht) x).mono interior_subset

open Torus

variable [FiniteDimensional ℝ E]

theorem mixed (hu : HPath 3 I u) (hv : HPath 3 I v) (ht : Dt (interior I) u v) (i : Fin 3) :
    Dt (interior I) (dx u i) (dx v i) := by
  let U r := Fld.bundle (3 : ℕ) (u r)
  let V r := Fld.bundle (3 : ℕ) (v r)
  have eu : EqOn u (fun r => (U r).val) (interior I) := fun _ h => hu.eq_field (interior_subset h)
  have ev : EqOn v (fun r => (V r).val) (interior I) := fun _ h => hv.eq_field (interior_subset h)
  refine Dt.congr ?_ (eu.symm.comp_left (g := pd i)) (ev.symm.comp_left (g := pd i))
  intro t h x
  have hd : HasDerivAt U (V t) t := by
    have hs : (↑(3 : ℕ) : ℝ) / 2 < ↑(3 : ℕ) := by norm_num
    have := Fact.mk hs
    refine hasDerivAt_of_probes (Fld.eval hs) (fun _ _ => Fld.ext) ?_ ?_
    · filter_upwards [isOpen_interior.eventually_mem h] with r hr
      exact hv.field.continuousAt (mem_interior_iff_mem_nhds.mp hr)
    · filter_upwards [isOpen_interior.eventually_mem h] with r hr y
      exact ((ht.congr eu ev) _ hr y).hasDerivAt (isOpen_interior.mem_nhds hr)
  let L := (Fld.eval (E := E) (by norm_num) x).comp (fldPartial le_rfl i)
  exact (L.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt

theorem patch_step (hu : HPath 3 I u) (ht : Dt (interior I) u v) {k : ℕ}
    (hv : Ready k (patch v) (slab I)) (hx : ∀ i, Ready k (patch (dx u i)) (slab I)) :
    Ready (k+1) (patch u) (slab I) := by
  have eq (z : X 4) (s : ℝ) (t : ℝ) (p : X 3) :
      patch u (z + s • X.cons t p) = u (z 0 + s * t) (z.tail + s • p) := by
    simp only [patch, Pi.add_apply, Pi.smul_apply, X.cons_zero, smul_eq_mul,
      X.tail_add, X.tail_smul, X.tail_cons]
  refine Ready.step (hu.continuousOn (by decide))
    (Fin.cases (patch v) (fun i => patch (dx u i))) (Fin.cases hv hx) (Fin.cases ?_ ?_)
  · intro z hz
    have h : z 0 ∈ interior I :=
      (isOpenMap_eval _).interior_preimage_subset_preimage_interior hz
    change HasLineDerivAt ℝ (patch u) (v (z 0) z.tail) z _
    rw [axis_zero, hasLineDerivAt_iff_isLittleO_nhds_zero]
    simp only [eq, mul_one, smul_zero, add_zero]
    exact hasDerivAt_iff_isLittleO_nhds_zero.mp
      ((ht _ h _).hasDerivAt (isOpen_interior.mem_nhds h))
  intro i z hz
  have hz' : z ∈ slab I := interior_subset hz
  have hk : (↑(3 : ℕ) : ℝ) / 2 + ↑(1 : ℕ) < ↑(3 : ℕ) := by norm_num
  have hd := ((hu.has _ hz').contDiff hk).differentiable (by simp) z.tail
  change HasLineDerivAt ℝ (patch u) (pd i (u (z 0)) z.tail) z _
  simpa only [HasLineDerivAt, pd, axis_succ, eq, mul_zero, add_zero] using
    hd.hasFDerivAt.hasLineDerivAt (axis (X 3) i)

theorem patch_one (hu : HPath 3 I u) (ht : Dt (interior I) u v)
    (hv : ContinuousOn (patch v) (slab I)) :
    Ready 1 (patch u) (slab I) :=
  patch_step hu ht (.base hv) (fun i => .base ((hu.pd le_rfl i).continuousOn (by decide)))

theorem patch_two (hu : HPath 4 I u) (ht : Dt I u v) (hv : HPath 3 I v)
    {w : X 4 → E} (ht' : Dt I v (slice w)) (hw : ContinuousOn w (slab I)) :
    Ready 2 (patch u) (slab I) := by
  have hu' := hu.lower (by decide : 3 ≤ 4)
  refine patch_step hu' ht.interior (patch_one hv ht'.interior ?_) ?_
  · exact hw.congr (fun z _ => congrArg w (X.cons_tail z))
  · exact fun i => patch_one (hu.pd (by decide) i) (mixed hu' hv ht.interior i)
      ((hv.pd le_rfl i).continuousOn (by decide))

-- end internal

end Cauchy
end

/-! ## Conversion theorems -/

public section

open Wave.Cauchy -- internal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {y : ℝ → YData E} {a b : ℝ} {n : ℕ}

/-- If displacement evolves by velocity, lift to data of a C¹
field on the slab (including endpoints). -/
theorem YPath.lift_one (hab : a < b) (hn : 3 ≤ n) (hy : YPath n (Icc a b) y)
    (hu : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => (y s).1 x) ((y t).2 x) (Icc a b) t) :
    ∃ u, COn 1 u (slab (Icc a b)) ∧ EqOn (ydata u) y (Icc a b) := /-impl-/ by
  change Dt _ (fun t => (y t).1) (fun t => (y t).2) at hu
  have h := patch_one (hy.fst.lower hn) hu.interior (hy.snd.continuousOn (by omega))
  obtain ⟨f, hf, he⟩ := h.extend hab
  exact ⟨f, hf, fun _ hz => Prod.ext (he hz) (hu.eq (uniqueDiffOn_Icc hab) hf he hz)⟩

/-- If velocity in addition has a continuous derivative, lift to a C² field. -/
theorem YPath.lift_two (hab : a < b) (hn : 4 ≤ n) (hy : YPath n (Icc a b) y)
    {w : X 4 → E} (hc : ContinuousOn w (slab (Icc a b)))
    (hu : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => (y s).1 x) ((y t).2 x) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => (y s).2 x)
      (w (X.cons t x)) (Icc a b) t) :
    ∃ u, COn 2 u (slab (Icc a b)) ∧ EqOn (ydata u) y (Icc a b) ∧
      EqOn (pds [0, 0] u) w (slab (Icc a b)) := /-impl-/ by
  change Dt _ (fun t => (y t).1) (fun t => (y t).2) at hu
  change Dt _ (fun t => (y t).2) (slice w) at hv
  have h := patch_two (hy.fst.lower hn) hu (hy.snd.lower (by omega)) hv hc
  obtain ⟨f, hf, he⟩ := h.extend hab
  have he' := hu.eq (uniqueDiffOn_Icc hab) (hf.lower (by decide)) he
  refine ⟨f, hf, fun _ hz => Prod.ext (he hz) (he' hz), ?_⟩
  intro z hz
  rw [← X.cons_tail z]
  exact congrFun (hv.eq (uniqueDiffOn_Icc hab) (hf.pd _ (by decide)) he' hz) z.tail

end

variable {ι : Type} [Fintype ι]
variable {n : ℕ} {I : Set ℝ} {Q : QEq ι} {f u : X 4 → ι → ℝ}

/-- Agreement of spatial acceleration with spacetime acceleration. -/
theorem QSym.spatial_ydata (Q : QEq ι) {t : ℝ} {x : X 3}
    (h : CAt 2 u (X.cons t x)) :
    Q.spatial t (ydata u t) x = Q.acc u (X.cons t x) := /-impl-/ by
  rw [Q.spatial_eq, WP.spatial_ydata _ h, jet_ydata (h.diff (by decide))]
  rfl

theorem QSol.pairEq (hu : QSol n I Q f u) {t : ℝ} (ht : t ∈ I) (x : X 3) :
    Q.pairEq f (ydata u) I t x := /-impl-/ by
  have hd := hu.smooth (X.cons t x) ht
  refine ⟨(hasDerivAt_slice (hd.diff (by decide))).hasDerivWithinAt, ?_⟩
  rw [Q.spatial_ydata hd, slice, ← hu.eqn _ ht]
  exact (hasDerivAt_slice (hd.pd 0 (by decide)).diff1).hasDerivWithinAt

/-- From a pair path on a slab, obtain a classical solution with those data.
Continuity of the right side is sufficient. -/
theorem exists_qSol_of_pairEq {a b : ℝ} (hab : a < b) (hn : 4 ≤ n)
    {y : ℝ → YData (ι → ℝ)} (hy : YPath n (Icc a b) y)
    (he : ∀ t ∈ Icc a b, ∀ x, Q.pairEq f y (Icc a b) t x)
    (hc : ContinuousOn
      (fun z : X 4 => Q.spatial (z 0) (y (z 0)) z.tail + f z) (slab (Icc a b))) :
    ∃ u, QSol n (Icc a b) Q f u ∧ EqOn (ydata u) y (Icc a b) := /-impl-/ by
  obtain ⟨u, hu, hy', hw⟩ := hy.lift_two hab hn hc
    (fun t ht x => (he t ht x).1)
    (fun t ht x => by rw [X.cons_zero, X.tail_cons]; exact (he t ht x).2)
  refine ⟨u, ⟨hu, fun z hz => ?_, hy.congr hy'⟩, hy'⟩
  rw [hw hz]
  dsimp only
  rw [← hy' hz, Q.spatial_ydata (hu (X.cons (z 0) z.tail) (by rwa [X.cons_tail])), X.cons_tail]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
