module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKPost
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI

/-!
# Compactness and restriction in CKSpace
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology Accelerate FastAdditive

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set E} {j k : ℕ}

/-- Interior derivative bounds with one spare order give a CK extension
to the boundary, without assuming a boundary trace. -/
theorem LipDomain.ckBd_extend [Finite ι] [CompleteSpace F] {f : E → F} {r : ℝ}
    (hs : LipDomain s) (hr : 0 ≤ r)
    (hi : COn (k+1 : ℕ) f (interior s))
    (hb : ∀ w : List ι, w.length ≤ k+1 → ∀ y ∈ interior s, ‖pds w f y‖ ≤ r) :
    ∃ g, EqOn g f (interior s) ∧ CKBd k g s r := by
  have hd y (hy : y ∈ interior s) := (hi y hy).diff (by exact_mod_cast Nat.succ_pos k)
  have he : EqOn (extendFrom (interior s) f) f (interior s) :=
    fun y hy => extendFrom_eq (subset_closure hy) (hd y hy).continuousAt.continuousWithinAt
  refine ⟨_, he, hs.ckBd_of_succ hr (continuousOn_extendFrom Subset.rfl ?_) ?_ ?_⟩
  · intro x hx
    obtain ⟨v, hv⟩ := hs x (closure_mono interior_subset hx)
    exact cone_limit hv hx univ_mem (fun y hy => hd y hy.1)
      (fun i y hy => hb [i] (Nat.succ_pos k) y hy.1)
  · exact fun y hy => (hi y hy).congr (he.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy))
  · intro w hw y hy
    rw [pds_congr w (he.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy))]
    exact hb w hw y hy

namespace CKSpace

/-- Restriction (and/or lowering the order) as a CLM. -/
@[expose] def restrict (hj : j ≤ k) (ht : t ⊆ s) : CKSpace k s F →L[ℝ] CKSpace j t F :=
  crop [] hj (interior_mono ht)

theorem val_restrict (hj : j ≤ k) (ht : t ⊆ s) (f : CKSpace k s F) {x : E}
    (hx : x ∈ closure (interior t)) : (restrict hj ht f).val x = f.val x :=
  crop_val f [] hj (interior_mono ht) hx

theorem norm_restrict_le (hj : j ≤ k) (ht : t ⊆ s) : ‖restrict (F := F) hj ht‖ ≤ 1 :=
  norm_crop [] hj (interior_mono ht)

theorem norm_restrict_apply_le (hj : j ≤ k) (ht : t ⊆ s) (f : CKSpace k s F) :
    ‖restrict hj ht f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using (restrict hj ht).le_of_opNorm_le (norm_restrict_le hj ht) f

variable [Finite ι]

theorem jet_restrict (hj : j ≤ k) (ht : t ⊆ s) (f : CKSpace k s F) (w : List ι)
    (hw : w.length ≤ j) {x : E} (hx : x ∈ closure (interior t)) :
    (restrict hj ht f).jet w x = f.jet w x := by
  have he : EqOn ((restrict hj ht f).jet w) (f.jet w) (interior t) := by
    intro y hy
    rw [jet_eq_pds _ w hw hy, jet_eq_pds _ w (hw.trans hj) (interior_mono ht hy)]
    exact pds_congr _ ((isOpen_interior.eventually_mem hy).mono
      fun _ hz => val_restrict hj ht f (subset_closure hz))
  exact he.of_subset_closure ((restrict hj ht f).good.continuousOn w)
    ((f.good.continuousOn w).mono (closure_mono (interior_mono ht))) subset_closure Subset.rfl hx

/-- Near any point there is a sample capturing all lower-order jets
of bounded CK fields to accuracy ε. -/
private theorem sample (hs : LipDomain s) (x) (hx : x ∈ closure s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ interior s, ∀ᶠ y in 𝓝 x, y ∈ interior s →
      ∀ f : CKSpace k s F, ‖f‖ ≤ 1 → ∀ w : List ι, w.length < k →
        dist (f.jet w y) (f.jet w z) ≤ ε := by
  obtain ⟨v, hv⟩ := hs x hx
  obtain ⟨z, hz, close⟩ := cone_sample (F := F) hv hx univ_mem hε 1
  refine ⟨z, hz, close.mono fun y hyp hy f hf w hw => ?_⟩
  rw [f.jet_eq_pds w hw.le hy, f.jet_eq_pds w hw.le hz]
  exact (hyp hy (pds w f.val)
    (fun _ ha => ((f.cOn _ ha.1).pds (l := 1) w (by rw [add_comm]; exact_mod_cast hw)).diff1)
    (fun i _ ha => (f.ckBd.bound (i :: w) hw _ ha.1).trans hf)).le

variable [ProperSpace F]

private theorem tb_image (hj : j < k) (ht : t ⊆ s) (hs : LipDomain s)
    (hc : IsCompact (closure (interior t))) :
    TotallyBounded (restrict (F := F) hj.le ht '' Metric.closedBall 0 1) := by
  classical
  refine Metric.totallyBounded_of_finite_discretization fun ε hε => ?_
  let r := ε/5
  have hr : 0 < r := div_pos hε (by norm_num)
  let C := closure (interior t)
  have sub : C ⊆ closure s := closure_mono (interior_subset.trans ht)
  choose z _hz hu using fun x : C =>
    sample (k := k) (F := F) hs x (sub x.2) hr
  obtain ⟨T, hT⟩ := hc.elim_nhds_subcover' _
    (fun x hx => eventually_iff.mp (hu ⟨x, hx⟩))
  obtain ⟨P, _, hP, hnet⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : F) 1).totallyBounded r hr
  let S := restrict (F := F) hj.le ht '' Metric.closedBall 0 1
  choose f hf he using fun u : S =>
    show ∃ g ∈ Metric.closedBall 0 1, restrict hj.le ht g = u.val from u.2
  have hfn u : ‖f u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hf u)
  let W := {w : List ι | w.length ≤ j}
  have exists_label (u : S) (x : T) (w : W) :
      ∃ p : P, dist ((f u).jet w (z x)) p.val < r := by
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp (hnet (mem_closedBall_zero_iff.mpr
      (((f u).bound w (z x)).trans (hfn u))))
    exact ⟨⟨p, hp⟩, h⟩
  choose label hlabel using exists_label
  let : Fintype W := (finite_words _ _).fintype
  let := hP.fintype
  refine ⟨_, inferInstance, label, fun u v huv => ?_⟩
  rw [dist_eq_norm, ← he u, ← he v]
  have : (r+r)+(r+r) < ε := by dsimp [r]; linarith only [hε]
  refine lt_of_le_of_lt (norm_le_of_interior _ (by positivity) ?_) this
  intro w hw y hy
  rw [jet_sub, Pi.sub_apply, Pi.sub_apply, jet_restrict _ _ _ w hw (subset_closure hy),
    jet_restrict _ _ _ w hw (subset_closure hy), ← dist_eq_norm]
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hT (subset_closure hy))
  have close (a : S) : dist ((f a).jet w y) (label a ⟨x, hx⟩ ⟨w, hw⟩).val ≤ r+r :=
    (dist_triangle ..).trans (add_le_add
      (hxy (interior_mono ht hy) (f a) (hfn a) w (hw.trans_lt hj))
      (hlabel a ⟨x, hx⟩ ⟨w, hw⟩).le)
  exact (dist_triangle_right ..).trans (add_le_add (close u) (by rw [huv]; exact close v))

/-- CK compactness, by discretizing using interior cone samples.
Finite-dimensional target (or proper). -/
theorem compact_restrict (hj : j < k) (ht : t ⊆ s) (hs : LipDomain s)
    (hc : IsCompact (closure (interior t))) :
    IsCompactOperator (restrict (F := F) hj.le ht) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall
    (restrict hj.le ht).toLinearMap zero_lt_one).mpr
    ((tb_image hj ht hs hc).closure.isCompact_of_isClosed isClosed_closure)

end CKSpace

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
