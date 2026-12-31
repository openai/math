module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# A microsupported standard calculus

We track internal support through the standard algebra. Two conveniences:
it behaves *exactly*, even when the region is not a fixed closed cone;
it transfers automatically to lower orders when there's cancellation
(`PZone.of_std`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace LightFocusing.Beam
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget} {m l : ℝ} {s t : Hy (Set (PS 3))}
variable {T U : Hy (FOp 3 I J)} {S : Hy (FOp 3 J K)}
variable {a : Hy (MSym 3 I J)} {d : Hy (MSym 3 J K)}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.StdOp.pzone (h : StdOp b m T) : PZone b m univ T :=
  fun r => let ⟨a, ha, e⟩ := h r; ⟨a, ha, .of_forall (fun _ => trivial), e⟩

namespace PZone

lemma std (h : PZone b m s T) : StdOp b m T :=
  fun r => let ⟨a, ha, _, e⟩ := h r; ⟨a, ha, e⟩

lemma mono_set (h : PZone b m s T) (hst : Ev (s ⊆ t)) : PZone b m t T := by
  intro r
  obtain ⟨a, ha, hsa, e⟩ := h r
  refine ⟨a, ha, ?_, e⟩
  filter_upwards [hsa, hst] using fun _ ha hab => ha.trans hab

lemma cong_order (h : PZone b m s T) (he : m = l) : PZone b l s T := he ▸ h

lemma of_smoothing (h : ∀ r, OrdOp b r T) : PZone b m s T :=
  fun r => ⟨0, .zero, .of_forall (by intro; simp), by simpa using h r⟩

lemma zero : PZone b m s (0 : Hy (FOp 3 I J)) := .of_smoothing fun _ => .zero

lemma add (h : PZone b m s T) (g : PZone b m s U) : PZone b m s (T + U) := by
  intro r
  obtain ⟨a, ha, hsa, e⟩ := h r
  obtain ⟨c, hc, hsc, f⟩ := g r
  refine ⟨_, ha.add hc, ?_, by simpa only [map_add, add_sub_add_comm] using e.add f⟩
  filter_upwards [hsa, hsc] with i hs ht
  exact (tsupport_add a c).trans (union_subset hs ht)

lemma neg (h : PZone b m s T) : PZone b m s (-T) := by
  intro r
  obtain ⟨a, ha, hs, e⟩ := h r
  exact ⟨_, ha.neg, by simpa using hs, by simpa only [map_neg, neg_sub_neg, neg_sub] using e.neg⟩

lemma sub (h : PZone b m s T) (g : PZone b m s U) : PZone b m s (T - U) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sub_trans {V : Hy (FOp 3 I J)} (h : PZone b m s (T - U)) (g : PZone b m s (U - V)) :
    PZone b m s (T - V) := by simpa using h.add g

lemma sub_symm (h : PZone b m s (T - U)) : PZone b m s (U - T) := by simpa using h.neg

lemma of_sub (h : PZone b m s U) (e : PZone b m s (T - U)) : PZone b m s T := by
  simpa using e.add h

lemma congr_fits (h : PZone b m s T) (e : ∀ p, Ev (∀ x, Fits (vsob p) x → T x = U x)) :
    PZone b m s U :=
  h.of_sub (.sub_symm (.of_smoothing fun _ => .diff_fits e))

lemma congr (h : PZone b m s T) (e : Ev (T = U)) : PZone b m s U :=
  h.congr_fits fun _ => e.mono fun e x _ => by rw [e]

lemma of_approx (h : ∀ r, ∃ U : Hy (FOp 3 I J), PZone b m s U ∧ OrdOp b r (T - U)) :
    PZone b m s T := by
  intro r
  obtain ⟨U, hU, e⟩ := h r
  obtain ⟨a, ha, hs, f⟩ := hU r
  exact ⟨a, ha, hs, e.sub_trans f⟩

lemma qt_left (ha : Symb b 1 0 m a) (hs : Ev (tsupport a ⊆ s)) : PZone b m s (qt 0 a) :=
  fun _ => ⟨_, ha, hs, by simp only [sub_self]; exact .zero⟩

lemma vmul {f : Hy (V 3 → Matrix J I ℂ)}
    (h : Symb b 1 0 m (fun z => f z.1)) (hs : Ev (Prod.fst ⁻¹' tsupport f ⊆ s)) :
    PZone b m s (vmulOp f) := by
  refine (qt_left h ?_).congr (.of_forall (qt_position ..))
  filter_upwards [hs] with i hs
  exact (tsupport_comp_subset_preimage f continuous_fst).trans hs

variable [QTAPI]

lemma ord (h : PZone b m s T) : OrdOp b m T := h.std.ord

/-! ## Cancellation -/

lemma of_std (h : PZone b m s T) (h' : StdOp b l T) : PZone b l s T := by
  intro r
  obtain ⟨a, ha, hs, e⟩ := h (min r (l - 1))
  obtain ⟨c, hc, f⟩ := h' (min r (l - 1))
  refine ⟨a, ?_, hs, e.mono_order (min_le_left ..)⟩
  have he := (ha.mono_order (le_max_left m l)).sub (hc.mono_order (le_max_right m l))
  have he' := he.of_ord_left (by simpa only [map_sub] using e.sub_symm.sub_trans f)
    (lt_of_le_of_lt (min_le_right ..) (sub_one_lt l))
  simpa using he'.add hc

lemma smoothing (h : PZone b m s T)
    (hs : ∀ z : Hy (PS 3), 1 ≺[b] brk z.2 → ¬Ev (z ∈ s)) (r : ℝ) :
    OrdOp b r T := by
  obtain ⟨a, ha, ht, e⟩ := h r
  have he : Symb b 1 0 r a := by
    refine ha.change_high (SymOn.zero.congr_high fun z hz => ?_)
    filter_upwards [ht, ev_not.mpr (hs z hz)] with i ht hz
    exact (image_eq_zero_of_notMem_tsupport (mt (@ht _) hz)).symm
  simpa using e.add (he.std 0).ord

end PZone

/-! ## Composition -/

lemma tsupport_pzs {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List (PhaseDir n)) (f : PS n → E) :
    tsupport (pzs l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Subset.rfl
  | cons i l ih => exact (tsupport_fderiv_apply_subset ℝ (phaseVec i)).trans ih

lemma tsupport_mix {n : ℕ} (σ : Mix) (j : ℕ) (f : MSym n J K) (g : MSym n I J) :
    tsupport (mixTerm σ j f g) ⊆ tsupport f ∩ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  intro z hz
  by_contra hn
  apply hz
  rw [mixTerm_eq]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => smul_eq_zero_of_right _ ?_)
  rcases not_and_or.mp hn with h | h
  · rw [image_eq_zero_of_notMem_tsupport (mt (@tsupport_pzs _ _ _ _ u.left f z) h),
      Matrix.zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@tsupport_pzs _ _ _ _ u.right g z) h),
      Matrix.mul_zero]

lemma tsupport_sum_subset {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    {f : ι → X → E} {p : Finset ι} {s : Set X}
    (h : ∀ i ∈ p, tsupport (f i) ⊆ s) : tsupport (∑ i ∈ p, f i) ⊆ s := by
  classical
  induction p using Finset.induction_on with
  | empty => simp
  | insert i p hi ih =>
    simp only [Finset.sum_insert hi]
    exact (tsupport_add ..).trans (union_subset (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

namespace PZone
variable [QTAPI]

private lemma blend (hd : Symb b 1 0 m d) (hs : Ev (tsupport d ⊆ s))
    (ha : Symb b 1 0 l a) (ht : Ev (tsupport a ⊆ t)) (x y z r) :
    ∃ c : Hy (MSym 3 I K), Symb b 1 0 (m+l) c ∧ Ev (tsupport c ⊆ s ∩ t) ∧
      OrdOp b r ((qt x d ∘ₗ qt y a) - qt z c) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (m + l - r)
  refine ⟨_, ?_, ?_, (QTAPI.qt_comp hd ha .standard x y z N).mono_order (by linarith)⟩
  · exact .sum fun j _ => (hd.mixTerm ha _ j).mono_order (by simp)
  · filter_upwards [hs, ht] with i hs ht
    exact tsupport_sum_subset fun j _ =>
      (tsupport_mix ..).trans (inter_subset_inter hs ht)

private lemma change (ha : Symb b 1 0 m a) (hs : Ev (tsupport a ⊆ s)) (x y r) :
    ∃ c : Hy (MSym 3 I J), Symb b 1 0 m c ∧ Ev (tsupport c ⊆ s) ∧
      OrdOp b r (qt x a - qt y c) := by
  classical
  simpa [qt_one] using blend (t := univ) ha hs
    .matrix_one (.of_forall (fun _ => trivial)) x 0 y r

lemma expand (h : PZone b m s T) (x r) :
    ∃ a : Hy (MSym 3 I J), Symb b 1 0 m a ∧ Ev (tsupport a ⊆ s) ∧ OrdOp b r (T - qt x a) := by
  obtain ⟨a, ha, hs, e⟩ := h r
  obtain ⟨c, hc, hs, f⟩ := change ha hs 0 x r
  exact ⟨c, hc, hs, e.sub_trans f⟩

lemma comp (h : PZone b m s S) (g : PZone b l t T) :
    PZone b (m+l) (s ∩ t) (S ∘ₗ T) := by
  refine .of_approx fun r => ?_
  obtain ⟨d, hd, hs, e⟩ := h (r-l)
  obtain ⟨a, ha, ht, f⟩ := g (r-m)
  exact ⟨_, blend hd hs ha ht 0 0 0,
    h.ord.comp_sub_comp (ha.qt_order .standard 0) e f (by simp) (by simp)⟩

lemma adj (h : PZone b m s T) : PZone b m s (Micro.adj T) := by
  intro r
  obtain ⟨a, ha, hs, e⟩ := h.expand 1 r
  refine ⟨_, ha.conjTranspose, ?_, by simpa using e.adj_sub_qt (ha.qt_order .standard 1)⟩
  filter_upwards [hs] with i hs
  exact (tsupport_comp_subset Matrix.conjTranspose_zero a).trans hs

end PZone

end LightFocusing.Beam

end
end

end OAI.MathematicalPhysics.VacuumCollapse
