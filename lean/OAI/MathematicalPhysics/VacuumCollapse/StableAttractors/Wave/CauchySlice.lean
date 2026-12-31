module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice

/-!
# Slicing classical fields

* Spatial and time differentiations of slices; notably
  `WP.spatial_ydata`, consistency of the principal RHS.
* Basic operations on `JetBound` (including `slice`, restriction
  to one time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

public section
noncomputable section

open Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t : ℝ} {x : X 3} {u : X 4 → E}

/-! Specializations in slice notation at dimension 3. -/

theorem cAt_cons {k : ℕ∞} (t : ℝ) (x : X 3) : CAt k (X.cons t) x :=
  contDiffAt_const.xcons contDiffAt_id

theorem cAt_slice {k : ℕ∞} (h : CAt k u (X.cons t x)) : CAt k (slice u t) x :=
  h.slice

theorem axis_zero : axis (X 4) 0 = X.cons 1 (0 : X 3) :=
  X.axis_zero

theorem axis_succ (i : Fin 3) : axis (X 4) i.succ = X.cons 0 (axis (X 3) i) :=
  X.axis_succ i

theorem hasDerivAt_slice (h : DifferentiableAt ℝ u (X.cons t x)) :
    HasDerivAt (fun s => slice u s x) (pd 0 u (X.cons t x)) t :=
  h.along_time

theorem pd_cons (i : Fin 3) (t : ℝ) (x : X 3) :
    pd i (X.cons t) x = axis (X 4) i.succ :=
  pd_xcons t i x

theorem pd_slice (i : Fin 3) (h : DifferentiableAt ℝ u (X.cons t x)) :
    pd i (slice u t) x = pd i.succ u (X.cons t x) :=
  StableAttractors.pd_slice i h

theorem pds_slice (w : List (Fin 3)) (h : CAt w.length u (X.cons t x)) :
    pds w (slice u t) x = pds (w.map Fin.succ) u (X.cons t x) :=
  pds_axes Fin.succ (fun y => (cAt_cons t y).diff1) (fun y i => pd_cons i t y) w h

theorem YData.jet_congr {y z : YData E}
    (h : y.1 =ᶠ[𝓝 x] z.1) (h' : y.2 x = z.2 x) :
    y.jet x = z.jet x := by
  funext i
  cases i with
  | none => exact h.eq_of_nhds
  | some i => exact Fin.cases h' (fun j => pd_congr j h) i

theorem WP.spatial_congr (p : WP) {y z : YData E}
    (h : y.1 =ᶠ[𝓝 x] z.1) (h' : y.2 =ᶠ[𝓝 x] z.2) :
    p.spatial y x = p.spatial z x := by
  simp only [spatial, pds_congr _ h, pd_congr _ h']

theorem jet_ydata (h : DifferentiableAt ℝ u (X.cons t x)) :
    (ydata u t).jet x = jet u (pd 0 u) (X.cons t x) := by
  funext i
  cases i with
  | none => rfl
  | some i => exact Fin.cases rfl (fun j => pd_slice j h) i

theorem WP.spatial_ydata (p : WP) (h : CAt 2 u (X.cons t x)) :
    p.spatial (ydata u t) x = p.acc u (X.cons t x) := by
  have h' := (h.pd 0 (by decide : (1 : ℕ∞) + 1 ≤ 2)).diff1
  simp only [spatial, ydata, fun i j => pds_slice [i, j] h, pd_slice _ h']
  rfl

variable {ι : Type} [Fintype ι]

theorem slot_slice {f : X 4 → ι → ℝ} {t x} (h : CAt 2 f (X.cons t x)) :
    (ydata f t).slots x = slots f (pd 0 f) (X.cons t x) := by
  rw [YData.slots, slots, jet_ydata (h.diff (by decide))]
  congr 1
  funext i j
  cases j using Fin.cases with
  | zero => exact pd_slice _ ((h.pd 0 (by decide)).diff1)
  | succ k => exact pds_slice [i, k] h

theorem Coeff.spatial_ydata (a : Coeff ι) {u : X 4 → ι → E}
    (h : CAt 2 u (X.cons t x)) :
    a.spatial (ydata u t) x = a.acc u (X.cons t x) := by
  rw [spatial, WP.spatial_ydata _ h, jet_ydata (h.diff (by decide))]
  rfl

theorem QSym.spatial_eq (Q : QEq ι) (t : ℝ) (y : YData (ι → ℝ)) (x : X 3) :
    Q.spatial t y x = (Q.wp (X.cons t x, y.1 x)).spatial y x +
      Q.low (X.cons t x, y.jet x) := rfl

theorem QSym.spatial_congr (Q : QEq ι) (t : ℝ) {y z : YData (ι → ℝ)}
    (h : y.1 =ᶠ[𝓝 x] z.1) (h' : y.2 =ᶠ[𝓝 x] z.2) :
    Q.spatial t y x = Q.spatial t z x := by
  rw [spatial_eq, spatial_eq, h.eq_of_nhds, WP.spatial_congr _ h h',
    YData.jet_congr h h'.eq_of_nhds]

/-! ## Pointwise estimates -/

namespace JetBound

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {f g : E → F} {p : E} {M : ℝ}

theorem norm_le (h : JetBound n f p M) : ‖f p‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le _)

theorem nonneg (h : JetBound n f p M) : 0 ≤ M := (norm_nonneg _).trans h.norm_le

theorem mono (h : JetBound n f p M) {M'} (hl : M ≤ M') : JetBound n f p M' :=
  ⟨h.smooth, fun k hk => (h.bound k hk).trans hl⟩

theorem lower (h : JetBound n f p M) {m} (hle : m ≤ n) : JetBound m f p M :=
  ⟨h.smooth.lower (Nat.cast_le.mpr hle), fun k hk => h.bound k (hk.trans hle)⟩

theorem congr (h : JetBound n f p M) (he : g =ᶠ[𝓝 p] f) : JetBound n g p M := by
  refine ⟨h.smooth.congr he, fun k hk => ?_⟩
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact h.bound k hk

theorem translate {d : E} (h : JetBound n f (p + d) M) :
    JetBound n (fun z => f (z + d)) p M := by
  refine ⟨h.smooth.comp p (contDiffAt_id.add contDiffAt_const), fun k hk => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact h.bound k hk

theorem clm (h : JetBound n f p M) (L : F →L[ℝ] G) :
    JetBound n (L ∘ f) p (‖L‖ * M) := by
  refine ⟨h.smooth.clm L, fun k hk => ?_⟩
  rw [L.iteratedFDeriv_comp_left h.smooth (by exact_mod_cast hk)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (h.bound k hk) (norm_nonneg _))

theorem fderiv (h : JetBound n f p M) {m} (hm : m + 1 ≤ n) :
    JetBound m (_root_.fderiv ℝ f) p M := by
  refine ⟨h.smooth.fderiv_c (by exact_mod_cast hm), fun k hk => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ ((Nat.add_le_add_right hk 1).trans hm)

theorem ifd_precomp (L : G →L[ℝ] E) {q : G} (h : CAt n f (L q)) :
    iteratedFDeriv ℝ n (f ∘ L) q =
      (iteratedFDeriv ℝ n f (L q)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, ho, hq⟩ := mem_nhds_iff.mp h.ev_nat
  have hf : ContDiffOn ℝ n f s :=
    fun _ hz => (show CAt n f _ from hs hz).contDiffWithinAt
  have ho' := ho.preimage L.continuous
  have hq' : q ∈ L ⁻¹' s := hq
  simpa only [iteratedFDerivWithin_of_isOpen n ho' hq', iteratedFDerivWithin_of_isOpen n ho hq]
    using L.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn ho'.uniqueDiffOn hq le_rfl

theorem precomp {L : G →L[ℝ] E} {q : G} (h : JetBound n f (L q) M) (hL : ‖L‖ ≤ 1) :
    JetBound n (f ∘ L) q M := by
  refine ⟨h.smooth.comp q L.contDiff.contDiffAt, fun k hk => ?_⟩
  rw [ifd_precomp L (h.lower hk).smooth]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.bound _ hk)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)

theorem slice (h : JetBound n u (X.cons t x) M) : JetBound n (slice u t) x M := by
  let L : X 3 →L[ℝ] X 4 := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (X 3))
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun z => ?_
    change ‖X.cons 0 z‖ ≤ _
    simp [X.norm_cons]
  have hf (z : X 3) : X.cons t z = L z + X.cons t 0 := by
    change _ = X.cons 0 z + X.cons _ _
    rw [← X.cons_add, zero_add, add_zero]
  rw [hf x] at h
  exact (h.translate.precomp hL).congr (.of_forall fun z => congrArg u (hf z))

theorem pd {d : ℕ} {f : X d → E} {p : X d} (h : JetBound n f p M)
    (i : Fin d) {m} (hm : m + 1 ≤ n) :
    JetBound m (pd i f) p M := by
  let L := ContinuousLinearMap.apply ℝ E (axis (X d) i)
  refine ((h.fderiv hm).clm L).mono (mul_le_of_le_one_left h.nonneg ?_)
  refine L.opNorm_le_bound zero_le_one fun A => ?_
  refine (A.le_opNorm _).trans ?_
  simp [axis_pi, Pi.norm_single]

theorem pds {d : ℕ} {f : X d → E} {p : X d} (h : JetBound n f p M)
    (w : List (Fin d)) {m} (hm : m + w.length ≤ n) : JetBound m (pds w f) p M := by
  induction w generalizing m with
  | nil => exact h.lower hm
  | cons i w ih =>
    exact (ih (m := m+1) (by rw [List.length_cons] at hm; omega)).pd _ le_rfl

end JetBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
