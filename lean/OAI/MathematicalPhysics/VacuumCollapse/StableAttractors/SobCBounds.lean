module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import Mathlib.Data.Set.Finite.List

/-!
# Algebra of uniform Cᵏ bounds

For the predicate `CBd` of `Sob.CBd`. We work on a whole coordinate space,
so no boundary conventions are needed. We also record pointwise bounds on a
single derivative of a product by `2^k` times a bound on the Leibniz terms.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k l : ℕ} {f g : E → F} {a b : ℝ}

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : E} {B : ℝ}

/-- Pointwise bound via Leibniz. -/
theorem norm_pds_bilinear_le (L : F →L[ℝ] G →L[ℝ] H) {g : E → G}
    (w : List ι) (hw : w.length ≤ k) (hf : CAt k f x) (hg : CAt k g x)
    (h : ∀ u v : List ι, u.length + v.length = w.length →
      ‖L (pds u f x) (pds v g x)‖ ≤ B) :
    ‖pds w (fun x => L (f x) (g x)) x‖ ≤ 2^k * B := by
  have count (l : List ι) : (splits l).length = 2^l.length := by
    induction l using List.reverseRecOn with
    | nil => simp [splits_nil]
    | append_singleton l i ih => simp [splits_snoc, ih, pow_succ, Nat.mul_two]
  have sum (l : List H) : ‖l.sum‖ ≤ (l.map norm).sum :=
    norm_multiset_sum_le (l : Multiset H)
  have le : (w.length : ℕ∞) ≤ k := Nat.cast_le.mpr hw
  rw [pds_bilinear L w (hf.lower le) (hg.lower le)]
  refine (sum _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ B ?_).trans ?_
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact h _ _ (by simpa using (splits_perm hp).length_eq)
  · rw [List.length_map, count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw)
      ((norm_nonneg _).trans (h [] w (zero_add _)))

theorem norm_pds_smul_le {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [Module A F]
    [IsBoundedSMul A F] [IsScalarTower ℝ A F] {h : E → A}
    (w : List ι) (hw : w.length ≤ k) (hh : CAt k h x) (hf : CAt k f x)
    (hprod : ∀ u v : List ι, u.length + v.length = w.length →
      ‖pds u h x‖ * ‖pds v f x‖ ≤ B) :
    ‖pds w (fun x => h x • f x) x‖ ≤ 2^k * B :=
  norm_pds_bilinear_le (.lsmul ℝ A) w hw hh hf fun u v huv =>
    (norm_smul_le ..).trans (hprod u v huv)

end

namespace CBd

theorem mono (h : CBd k f a) (hab : a ≤ b) : CBd k f b :=
  ⟨h.reg, fun w hw x => (h.bound w hw x).trans hab⟩

theorem lower (h : CBd k f a) (hl : l ≤ k) : CBd l f a :=
  ⟨h.reg.of_le (by exact_mod_cast hl), fun w hw => h.bound w (hw.trans hl)⟩

theorem le (h : CBd k f a) (x : E) : ‖f x‖ ≤ a :=
  h.bound [] (by simp) x

theorem nonneg (h : CBd k f a) : 0 ≤ a :=
  (norm_nonneg _).trans (h.le 0)

theorem continuous (h : CBd k f a) : Continuous f :=
  h.reg.continuous

theorem cAt (h : CBd k f a) (x : E) : CAt k f x :=
  h.reg.contDiffAt

theorem zero_iff : CBd 0 f a ↔ Continuous f ∧ ∀ x, ‖f x‖ ≤ a := by
  refine ⟨fun h => ⟨h.continuous, h.le⟩, fun ⟨hc, h⟩ => ⟨by simpa using hc, ?_⟩⟩
  intro w hw
  have : w = [] := by simpa using hw
  subst w; exact h

theorem pds (h : CBd k f a) (w : List ι) (hl : l + w.length ≤ k) :
    CBd l (pds w f) a := by
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      (h.cAt x).pds w (l := ↑l) (by exact_mod_cast hl)
  · intro v hv x
    rw [← pds_append]
    exact h.bound _ (by rw [List.length_append]; omega) x

theorem succ_iff : CBd (k+1) f a ↔ ContDiff ℝ (k+1) f ∧
    (∀ x, ‖f x‖ ≤ a) ∧ ∀ i : ι, CBd k (pd i f) a := by
  constructor
  · intro h
    exact ⟨by simpa using h.reg, h.le, fun i => h.pds [i] (by simp)⟩
  · rintro ⟨hr, h, h'⟩
    refine ⟨by simpa using hr, ?_⟩
    intro w hw
    induction w using List.reverseRecOn with
    | nil => exact h
    | append_singleton w i =>
      rw [pds_snoc]
      exact (h' i).bound w (by simpa using hw)

theorem pd (h : CBd (k+1) f a) (i : ι) : CBd k (pd i f) a :=
  (succ_iff.mp h).2.2 i

theorem const (c : F) : CBd k (fun _ : E => c) ‖c‖ := by
  refine ⟨contDiff_const, fun w _ x => ?_⟩
  by_cases hw : w = []
  · subst w; exact le_rfl
  · rw [pds_const_of_ne_nil w hw, norm_zero]; positivity

theorem zero : CBd k (fun _ : E => (0 : F)) 0 := by
  simpa using (const (k := k) (E := E) (0 : F))

theorem add (hf : CBd k f a) (hg : CBd k g b) : CBd k (fun x => f x + g x) (a+b) := by
  refine ⟨hf.reg.add hg.reg, fun w hw x => ?_⟩
  rw [pds_add w ((hf.lower hw).cAt x) ((hg.lower hw).cAt x)]
  exact (norm_add_le ..).trans (add_le_add (hf.bound w hw x) (hg.bound w hw x))

theorem neg (hf : CBd k f a) : CBd k (fun x => -f x) a := by
  refine ⟨hf.reg.neg, fun w hw x => ?_⟩
  rw [pds_neg, norm_neg]
  exact hf.bound w hw x

theorem sub (hf : CBd k f a) (hg : CBd k g b) : CBd k (fun x => f x - g x) (a+b) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {α : Type*} (t : Finset α) {f : α → E → F} {a : α → ℝ}
    (hf : ∀ i ∈ t, CBd k (f i) (a i)) :
    CBd k (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, a i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ add zero hf

theorem clm (hf : CBd k f a) (L : F →L[ℝ] G) : CBd k (fun x => L (f x)) (‖L‖ * a) := by
  refine ⟨L.contDiff.comp hf.reg, fun w hw x => ?_⟩
  rw [pds_clm L w ((hf.lower hw).cAt x)]
  exact L.le_opNorm_of_le (hf.bound w hw x)

theorem const_smul {R : Type} [NormedField R] [NormedSpace R F] [SMulCommClass ℝ R F]
    (hf : CBd k f a) (c : R) : CBd k (fun x => c • f x) (‖c‖ * a) := by
  let L : F →L[ℝ] F := c • ContinuousLinearMap.id ℝ F
  have hL : ‖L‖ ≤ ‖c‖ := L.opNorm_le_bound (norm_nonneg c)
    (fun x => (norm_smul c x).le)
  exact (hf.clm L).mono (mul_le_mul_of_nonneg_right hL hf.nonneg)

/-- Pointwise version of `pds_comp_add_right`. -/
theorem pds_translate (w : List ι) (f : E → F) (x y : E) :
    StableAttractors.pds w (fun x => f (x+y)) x = StableAttractors.pds w f (x+y) := /-impl-/
  congrFun (pds_comp_add_right w f y) x

theorem translate (hf : CBd k f a) (y : E) : CBd k (fun x => f (x+y)) a := by
  refine ⟨hf.reg.comp (contDiff_id.add contDiff_const), fun w hw x => ?_⟩
  rw [pds_translate]; exact hf.bound w hw _

theorem prod {g : E → G} (hf : CBd k f a) (hg : CBd k g b) :
    CBd k (fun x => (f x, g x)) (max a b) := by
  refine ⟨hf.reg.prodMk hg.reg, fun w hw x => ?_⟩
  rw [pds_prod w ((hf.lower hw).cAt x) ((hg.lower hw).cAt x), Prod.norm_def]
  exact max_le_max (hf.bound w hw x) (hg.bound w hw x)

theorem pi_iff {κ : Type} [Fintype κ] {f : E → κ → F} :
    CBd k f a ↔ 0 ≤ a ∧ ∀ i, CBd k (fun x => f x i) a := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun i => ⟨contDiff_pi.mp h.reg i, fun w hw x => ?_⟩⟩
    rw [pds_apply w ((h.lower hw).cAt x)]
    exact (norm_le_pi_norm _ _).trans (h.bound w hw x)
  · rintro ⟨ha, h⟩
    have hr := contDiff_pi.mpr (fun i => (h i).reg)
    refine ⟨hr, fun w hw x => (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_⟩
    have hx : CAt k f x := hr.contDiffAt
    rw [← pds_apply w (hx.lower (by exact_mod_cast hw))]
    exact (h i).bound w hw x

theorem bilin {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → G}
    (hf : CBd k f a) (hg : CBd k g b) (L : F →L[ℝ] G →L[ℝ] H) :
    CBd k (fun x => L (f x) (g x)) (2^k * ‖L‖ * a * b) := by
  refine ⟨(L.contDiff.comp hf.reg).clm_apply hg.reg, fun w hw x => ?_⟩
  rw [mul_assoc (2^k) ‖L‖, mul_assoc]
  refine norm_pds_bilinear_le L w hw (hf.cAt _) (hg.cAt _) ?_
  intro u v huv
  exact L.le_of_opNorm₂_le_of_le le_rfl (hf.bound u (by omega) x) (hg.bound v (by omega) x)

private theorem lsmul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [Module A F]
    [IsBoundedSMul A F] [IsScalarTower ℝ A F] {f : E → A}
    (hf : CBd k f a) (hg : CBd k g b) :
    CBd k (fun x => f x • g x) (2^k * a * b) := by
  refine (hf.bilin hg (.lsmul ℝ A)).mono ?_
  have ha := hf.nonneg
  have hb := hg.nonneg
  gcongr
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.opNorm_lsmul_le

theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A}
    (hf : CBd k f a) (hg : CBd k g b) :
    CBd k (fun x => f x * g x) (2^k * a * b) :=
  hf.lsmul hg

theorem smul {R : Type} [NontriviallyNormedField R] [NormedAlgebra ℝ R]
    [NormedSpace R F] [IsScalarTower ℝ R F] {f : E → R}
    (hf : CBd k f a) (hg : CBd k g b) :
    CBd k (fun x => f x • g x) (2^k * a * b) :=
  hf.lsmul hg

theorem compact_pds (hf : HasCompactSupport f) (w : List ι) :
    HasCompactSupport (StableAttractors.pds w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact ih.fderiv_apply ℝ _

theorem exists_of_pds [Finite ι] (hc : ContDiff ℝ k f)
    (hb : ∀ w : List ι, w.length ≤ k → ∃ C, ∀ x, ‖StableAttractors.pds w f x‖ ≤ C) :
    ∃ a, CBd k f a := by
  let W := {w : List ι | w.length ≤ k}
  have : Finite W := List.finite_length_le _ k
  choose C hC using fun w : W => hb w.val w.property
  obtain ⟨a, ha⟩ := (Set.finite_range C).bddAbove
  exact ⟨a, hc, fun w hw x => (hC ⟨w, hw⟩ x).trans (ha (Set.mem_range_self _))⟩

theorem continuous_pds (hc : ContDiff ℝ k f) {w : List ι} (hw : w.length ≤ k) :
    Continuous (StableAttractors.pds w f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : CAt k f x := hc.contDiffAt
  exact (hx.pds (l := 0) w (by rw [zero_add]; exact_mod_cast hw)).continuousAt

theorem exists_of_compact [Finite ι] (hf : HasCompactSupport f) (hc : ContDiff ℝ k f) :
    ∃ a, CBd k f a :=
  exists_of_pds hc fun w hw =>
    (compact_pds hf w).exists_bound_of_continuous (continuous_pds hc hw)

end CBd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
