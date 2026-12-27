module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Soft norms and calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsLocalRing Filter
open scoped Topology

/-- Criteria for a softer norm supporting the calculus. The ring need
not be complete, but covered by a family ('blocks') of complete subrings,
with filter allowing us to include any element or coefficient sequence. -/
structure Soft (q : Nat.Primes) (R : Type) [NormedCommRing R]
    [IsLocalRing R] [Algebra (ballCp q) R] where
  bound (x : R) : ‖x‖ ≤ 1
  lt (x : R) : ‖x‖ < 1 ↔ x ∈ maximalIdeal R
  blocks : Filter (Subring R)
  [neBot : blocks.NeBot]
  complete : ∀ᶠ (T : Subring R) in blocks, IsComplete (T : Set R)
  mem (x : R) : ∀ᶠ T in blocks, x ∈ T
  coeff (f : DiskPos q) : ∀ᶠ T in blocks, ∀ i, algebraMap _ _ (f.coeff i) ∈ T

attribute [instance] Soft.neBot

namespace Soft

open DiskPos

variable {q : Nat.Primes} {R : Type} [NormedCommRing R] [IsLocalRing R] [Algebra (ballCp q) R]
variable (s : Soft q R)

/-- Complete ring case. -/
def ofComplete [CompleteSpace R] (hb : ∀ x : R, ‖x‖ ≤ 1)
    (hl : ∀ x : R, ‖x‖ < 1 ↔ x ∈ maximalIdeal R) : Soft q R where
  bound := hb
  lt := hl
  blocks := pure ⊤
  complete := by rw [eventually_pure]; exact completeSpace_iff_isComplete_univ.mp inferInstance
  mem _ := eventually_pure.mpr (Subring.mem_top _)
  coeff _ := eventually_pure.mpr fun _ => Subring.mem_top _

include s in
lemma small (x : maximalIdeal R) : ‖x.val‖ < 1 := (s.lt _).mpr x.property

include s in
lemma mul_le_left (x y : R) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (s.bound y))

include s in
lemma mul_le_right (x y : R) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (s.bound x))

include s in
lemma dvd {x y : R} (h : x ∣ y) : ‖y‖ ≤ ‖x‖ := by
  obtain ⟨z,rfl⟩ := h
  exact s.mul_le_left ..

include s in
lemma pow (x : R) (n : ℕ) : ‖x^n‖ ≤ ‖x‖^n := by
  cases n
  · rw [pow_zero,pow_zero]; exact s.bound _
  · exact norm_pow_le' _ (Nat.succ_pos _)

private def term (x : maximalIdeal R) (f : DiskPos q) (n : ℕ) : R :=
  algebraMap _ _ (f.coeff n) * x.val ^ n

include s

private lemma term_norm (x : maximalIdeal R) (f : DiskPos q) :
    Summable (fun n => ‖term x f n‖) :=
  (summable_geometric_of_lt_one (norm_nonneg _) (s.small x)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => (s.mul_le_right ..).trans (s.pow ..))

private lemma term_sum (x : maximalIdeal R) (f : DiskPos q) :
    Summable (term x f) := by
  obtain ⟨T,hT,hx,hf⟩ := (s.complete.and ((s.mem x.val).and (s.coeff f))).exists
  let g (n : ℕ) : T := ⟨term x f n, T.mul_mem (hf _) (T.pow_mem hx _)⟩
  have : CompleteSpace T := hT.completeSpace_coe
  have : Summable g := Summable.of_norm (s.term_norm x f)
  exact this.map T.subtype continuous_subtype_val

private lemma evaluation (x : maximalIdeal R) :
    ∃ φ : DiskPos q →ₐ[ballCp q] R, φ .X = x ∧ ∀ f, HasSum (term x f) (φ f) := by
  have hc (c : ballCp q) :
      ∑' n, term x (algebraMap _ (DiskPos q) c) n = algebraMap _ _ c := by
    rw [tsum_eq_single 0 (by intro n hn; simp [term,coeff_algebraMap,hn])]
    simp [term,coeff_algebraMap]
  refine ⟨{
    toFun := fun f => ∑' n, term x f n
    commutes' := hc
    map_zero' := by simpa using hc 0
    map_one' := by simpa using hc 1
    map_add' := fun f g => by
      rw [← (s.term_sum x f).tsum_add (s.term_sum x g)]
      simp [term,add_mul]
    map_mul' := fun f g => by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
        (s.term_norm x f) (s.term_sum x f) (s.term_norm x g) (s.term_sum x g)]
      refine tsum_congr fun n => ?_
      rw [term, ← coeff_series, map_mul,PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul,coeff_series,coeff_series,← Finset.mem_antidiagonal.mp hp, pow_add]
      exact mul_mul_mul_comm ..
  }, ?_, fun f => (s.term_sum x f).hasSum⟩
  change ∑' n, term x (X (q := q)) n = _
  rw [tsum_eq_single 1 (by intro n hn; simp [term,coeff_X,hn])]
  simp [term,coeff_X]

lemma hasEval : HasDiskEval q R where
  separated x y hx hy := by
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((s.lt x).mpr hx))
      (fun n => (s.dvd (hy n)).trans (s.pow ..))
  exists_eval x := (s.evaluation x).imp fun _ => And.left

section
variable [HasDiskEval q R]

lemma hasSum (x : maximalIdeal R) (f : DiskPos q) :
    HasSum (fun n => algebraMap _ _ (f.coeff n) * x.val ^ n) (eval x f) := by
  obtain ⟨φ,h,k⟩ := s.evaluation x
  rw [← eq_eval φ x h]; exact k f

lemma eval_mem {T : Subring R} (hT : IsComplete (T : Set R))
    (x : maximalIdeal R) (hx : x.val ∈ T) (f : DiskPos q) (hf : ∀ i, algebraMap _ _ (f.coeff i) ∈ T) :
    eval x f ∈ T :=
  hT.isClosed.mem_of_tendsto (s.hasSum x f)
    (Eventually.of_forall fun _ => T.sum_mem fun i _ => T.mul_mem (hf i) (T.pow_mem hx _))

lemma test_mem {A : maximalIdeal R → R} (h : EvalTest q A) :
    ∀ᶠ T in s.blocks, ∀ x : maximalIdeal R, x.val ∈ T → A x ∈ T := by
  induction h with
  | const a => exact (s.mem a).mono fun _ h _ _ => h
  | disk f =>
    filter_upwards [s.complete,s.coeff f] with T hT hf x hx
    exact s.eval_mem hT x hx f hf
  | add _ _ h k =>
    filter_upwards [h,k] with T h k x hx
    exact T.add_mem (h x hx) (k x hx)
  | mul _ _ h k =>
    filter_upwards [h,k] with T h k x hx
    exact T.mul_mem (h x hx) (k x hx)

variable [IsUltrametricDist R]

lemma lip {A : maximalIdeal R → R} (h : EvalTest q A) (x y : maximalIdeal R) :
    ‖A x - A y‖ ≤ ‖x.val - y.val‖ := by
  induction h with
  | const a => simp
  | disk f =>
    apply le_of_tendsto' (((s.hasSum x f).sub (s.hasSum y f)).norm)
    intro t
    apply s.dvd
    apply Finset.dvd_sum
    intro n _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
  | add _ _ h k =>
    rw [add_sub_add_comm]
    exact NA.add h k
  | @mul a b _ _ h k =>
    refine NA.trans (y := a x * b y) ?_ ?_
    · rw [← mul_sub]; exact (s.mul_le_right ..).trans k
    · rw [← sub_mul]; exact (s.mul_le_left ..).trans h

lemma lip_zero {A : maximalIdeal R → R} (h : EvalTest q A) (x : maximalIdeal R) :
    ‖A x - A 0‖ ≤ ‖x.val‖ := by simpa using s.lip h x 0

lemma fixed {F : maximalIdeal R → R} (hF : EvalTest q F) {r : ℝ} (hr : r < 1) (h0 : ‖F 0‖ ≤ r)
    (hl : ∀ t ≥ r, ∀ x y : maximalIdeal R, ‖x.val‖ ≤ t → ‖y.val‖ ≤ t →
      ‖F x - F y‖ ≤ t * ‖x.val - y.val‖) :
    ∃! x : maximalIdeal R, F x = x.val := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h0
  obtain ⟨T,hT,h⟩ := (s.complete.and (s.test_mem hF)).exists
  have : CompleteSpace T := hT.completeSpace_coe
  let D : Set T := {x | ‖x‖ ≤ r}
  have : CompleteSpace D := ((isClosed_le continuous_norm continuous_const).isComplete).completeSpace_coe
  let i (x : D) : maximalIdeal R :=
    ⟨x.val.val,(s.lt _).mp (lt_of_le_of_lt x.property hr)⟩
  let g (x : D) : D := ⟨⟨F (i x),h _ x.val.property⟩,
    show ‖F (i x)‖ ≤ r from NA.le ((s.lip_zero hF _).trans x.property) h0⟩
  have hc : ContractingWith ⟨r,hr0⟩ g := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F (i x)) (F (i y)) ≤ r * dist (i x).val (i y).val
    rw [dist_eq_norm,dist_eq_norm]
    exact hl _ le_rfl _ _ x.property y.property
  let z : D := ⟨0,show ‖(0 : T)‖ ≤ r by rwa [norm_zero]⟩
  obtain ⟨u,e,_⟩ := hc.exists_fixedPoint z (edist_ne_top _ _)
  have hu : F (i u) = (i u).val := congrArg (fun d : D => (i d).val) e
  refine ⟨i u,hu,fun x hx => ?_⟩
  have j := hl (max r ‖x.val‖) (le_max_left ..) x (i u) (le_max_right ..)
    (le_trans u.property (le_max_left ..))
  rw [hu,hx] at j
  apply Subtype.ext
  by_contra hne
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (max_lt hr (s.small x))).not_ge j

end

variable [IsUltrametricDist R]

lemma responsive : Responsive q R := by
  have := s.hasEval
  refine ⟨?_⟩
  intro A B a u hA hB hb ha hu
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hb
  let F (x : maximalIdeal R) := -c * (a + x.val * (B x + -B 0) + u * A x)
  have hF : EvalTest q F :=
    .mul (.const _) (.add (.add (.const _) (.mul .var (.add hB (.const _)))) (.mul (.const _) hA))
  have e (x : maximalIdeal R) :
      a + x.val * B x + u * A x = 0 ↔ F x = x.val := by
    dsimp [F]
    constructor <;> intro h
    · linear_combination -c * h + x.val * hc
    · linear_combination -(B 0)*h - (a+x.val*(B x + -B 0)+u*A x)*hc
  simp_rw [e]
  refine s.fixed hF (max_lt ((s.lt _).mpr ha) ((s.lt _).mpr hu)) ?_ ?_
  · dsimp [F]
    rw [zero_mul,add_zero]
    exact (s.mul_le_right ..).trans (NA.add (le_max_left ..) ((s.mul_le_left ..).trans (le_max_right ..)))
  intro t ht x y hx hy
  have bound {r p : R} (h : ‖r‖ ≤ t) (g : ‖p‖ ≤ ‖x.val - y.val‖) :
      ‖r*p‖ ≤ t * ‖x.val - y.val‖ :=
    (norm_mul_le ..).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans hx))
  dsimp [F]
  rw [← mul_sub,add_sub_add_comm,add_sub_add_left_eq_sub,← mul_sub]
  apply (s.mul_le_right ..).trans
  apply NA.add _ (bound (max_le_iff.mp ht).2 (s.lip hA _ _))
  refine NA.trans (y := x.val * (B y + -B 0)) ?_ ?_
  · rw [← mul_sub,add_sub_add_right_eq_sub]
    exact bound hx (s.lip hB x y)
  · rw [← sub_mul, mul_comm, ← sub_eq_add_neg]
    exact bound ((s.lip_zero hB y).trans hy) le_rfl

end Soft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
