module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear IVP with holomorphic dependence

Auxiliary for radial spectral estimates. `Volterra.ivp` and `ivpOn` solve the
inhomogeneous linear ODE in a complex Banach space `E`, with holomorphic
dependence on coefficients. Arbitrary (fixed) initialization time, arbitrary interval.

More generally `solve` allows a causal Volterra dependence (for the
transport near turning points).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra

set_option autoImplicit false

public section

noncomputable section

open scoped FastInstances FastInstances.Normed Tempo
open scoped Topology
open Filter Set

variable {a b t : ℝ} {E F : Type*}

/-- Evaluate a path, using constant extension beyond the endpoints
(assuming `a ≤ b`). -/
def atTime [TopologicalSpace E] [Zero E] (f : C(Icc a b, E)) (x : ℝ) : E :=
  if h : a ≤ b then f (projIcc a b h x) else 0

section AtTime

variable [TopologicalSpace E] [Zero E]

theorem atTime_eq (f : C(Icc a b, E)) (h : a ≤ b) (x : ℝ) :
    atTime f x = f (projIcc a b h x) := dite_eq_left h

theorem continuous_atTime (f : C(Icc a b, E)) : Continuous (atTime f) := by
  unfold atTime
  split
  · exact f.continuous.comp continuous_projIcc
  · exact continuous_const

theorem atTime_mem (f : C(Icc a b, E)) {x : ℝ} (hx : x ∈ Icc a b) :
    atTime f x = f ⟨x,hx⟩ := by
  rw [atTime_eq f (hx.1.trans hx.2), projIcc_of_mem _ hx]

@[simp] theorem atTime_coe (f : C(Icc a b, E)) (x : Icc a b) :
    atTime f x = f x := atTime_mem f x.2

end AtTime

section Act

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Pointwise multiplication by an operator. -/
def act : C(K,E →L[ℂ] F) →L[ℂ] C(K,E) →L[ℂ] C(K,F) := by
  let L : C(K,E →L[ℂ] F) →ₗ[ℂ] C(K,E) →ₗ[ℂ] C(K,F) := {
    toFun := fun A => {
      toFun := fun y => ⟨fun k => A k (y k), A.continuous.clm_apply y.continuous⟩
      map_add' := fun y z => ContinuousMap.ext fun k => map_add (A k) (y k) (z k)
      map_smul' := fun c y => ContinuousMap.ext fun k => map_smul (A k) c (y k) }
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine L.mkContinuous₂ 1 fun A y => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  exact ((A k).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm _) (y.norm_coe_le_norm _)
    (norm_nonneg _) (norm_nonneg _))

@[simp] theorem act_apply (A : C(K,E →L[ℂ] F)) (y : C(K,E)) (k : K) :
    act A y k = A k (y k) := by rfl

end Act

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Y" => C(Icc a b, E)
local notation "𝒱" => Y →L[ℂ] Y

/-- An operator using only the path `t→x` for evaluation at `x`. -/
@[expose] def Causal (t : ℝ) (A : 𝒱) : Prop :=
  ∀ (y z : Y) (x : Icc a b), (∀ u : Icc a b, (u:ℝ) ∈ uIcc t x → y u = z u) →
    A y x = A z x

theorem causal_act (A : C(Icc a b, E →L[ℂ] E)) : Causal t (act A) :=
  fun y z x h => by rw [act_apply, act_apply, h x right_mem_uIcc]

theorem Causal.le {A : 𝒱} (ha : Causal t A) (ht : t ∈ Icc a b)
    (y : Y) (x : Icc a b) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ u : Icc a b, (u:ℝ) ∈ uIcc t x → ‖y u‖ ≤ M) :
    ‖A y x‖ ≤ ‖A‖ * M := by
  let clip := projIcc _ _ (inf_le_sup (a := t) (b := (x:ℝ)))
  let z : Y := ⟨fun u => atTime y (clip u),
    (continuous_atTime y).comp ((continuous_subtype_val.comp continuous_projIcc).comp
      continuous_subtype_val)⟩
  have hz (u : Icc a b) (hu : (u:ℝ) ∈ uIcc t x) : y u = z u := by
    change _ = atTime y (clip u)
    dsimp [clip]
    rw [projIcc_of_mem _ hu]
    exact (atTime_coe y u).symm
  rw [ha y z x hz]
  apply ((A z).norm_coe_le_norm _).trans ((A.le_opNorm _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hm).mpr
  intro u
  change ‖atTime y (clip u)‖ ≤ M
  rw [atTime_mem _ (uIcc_subset_Icc ht x.2 (clip u).2)]
  exact h _ (clip u).2

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℂ E] in
private theorem dInt (f : Y) (x : ℝ) :
    HasDerivAt (fun u => ∫ s in t..u, atTime f s) (atTime f x) x :=
  let h := continuous_atTime f
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Primitive with prescribed zero. -/
def prim (ht : t ∈ Icc a b) : 𝒱 := by
  let ab := ht.1.trans ht.2
  let L : Y →ₗ[ℂ] Y := {
    toFun := fun f => ⟨fun x => ∫ s in t..x, atTime f s,
      (continuous_iff_continuousAt.mpr fun x =>
        (dInt (t:=t) f x).continuousAt).comp continuous_subtype_val⟩
    map_add' := fun f g => ContinuousMap.ext fun x => by
      change ∫ s in t..x, atTime (f+g) s =
        (∫ s in t..x, atTime f s) + ∫ s in t..x, atTime g s
      rw [← intervalIntegral.integral_add ((continuous_atTime f).intervalIntegrable _ _)
        ((continuous_atTime g).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [atTime_eq _ ab, ContinuousMap.add_apply]
    map_smul' := fun c f => ContinuousMap.ext fun x => by
      change ∫ s in t..x, atTime (c • f) s = c • ∫ s in t..x, atTime f s
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [atTime_eq _ ab, ContinuousMap.smul_apply] }
  refine L.mkContinuous |b-a| fun f => (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro x
  change ‖∫ s in t..x, atTime f s‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖f‖) ?_).trans
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_sub_le_of_uIcc_subset_uIcc (by
      rw [uIcc_of_le ab]
      exact uIcc_subset_Icc ht x.2)) (norm_nonneg _)
  · intro u _
    rw [atTime_eq f ab]
    exact f.norm_coe_le_norm _

theorem prim_apply (ht : t ∈ Icc a b) (f : Y) (x : Icc a b) :
    prim ht f x = ∫ s in t..x, atTime f s := by rfl

@[simp] theorem prim_start (ht : t ∈ Icc a b) (f : Y) :
    prim ht f ⟨t,ht⟩ = 0 :=
  (prim_apply ht f _).trans (intervalIntegral.integral_same ..)

theorem prim_deriv (ht : t ∈ Icc a b) (f : Y) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (atTime (prim ht f)) (atTime f x) (Icc a b) x :=
  (dInt (t:=t) f x).hasDerivWithinAt.congr_of_mem (fun _ hu => by
    rw [atTime_mem _ hu, prim_apply]) hx

theorem prim_opNorm (ht : t ∈ Icc a b) : ‖(prim ht : 𝒱)‖ ≤ b-a := by
  have hb : 0 ≤ b-a := sub_nonneg.mpr (ht.1.trans ht.2)
  rw [← abs_of_nonneg hb]
  unfold prim
  exact LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _

/-! ## Inversion -/

open MeasureTheory

-- The same factorial bound as for Picard-Lindelöf iterates applies
-- to causal operators.

private theorem iter_point (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A)
    (f : Y) (n : ℕ) (x : Icc a b) :
    ‖((prim (E:=E) ht * A)^n) f x‖ ≤ (‖f‖ * ‖A‖^n / n.factorial) * |(x:ℝ)-t|^n := by
  induction n generalizing x with
  | zero => simpa using f.norm_coe_le_norm x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      prim_apply, intervalIntegral.norm_intervalIntegral_eq]
    calc
      _ ≤ ∫ u in uIoc t x, ‖A‖ * (‖f‖ * ‖A‖^n / n.factorial) * |u-t|^n := by
        apply norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [atTime_mem _ (uIcc_subset_Icc ht x.2 (uIoc_subset_uIcc hu)), mul_assoc]
        apply ha.le ht _ _ (by positivity)
        intro v hv
        apply (ih v).trans
        have : |(v:ℝ)-t| ≤ |u-t| := abs_sub_left_of_mem_uIcc hv
        gcongr
      _ = _ := by
        rw [integral_const_mul, integral_pow_abs_sub_uIoc, pow_succ, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ, ← div_div]
        ring

private theorem iter_bound (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A) (n : ℕ) :
    ‖(prim (E:=E) ht * A)^n‖ ≤ (‖A‖ * |b-a|)^n / n.factorial := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  calc
    _ ≤ _ := iter_point ht ha f n x
    _ ≤ (‖f‖ * ‖A‖^n / n.factorial) * |b-a|^n := by
      have : |(x:ℝ)-t| ≤ |b-a| := abs_sub_le_of_uIcc_subset_uIcc (by
        rw [uIcc_of_le (ht.1.trans ht.2)]
        exact uIcc_subset_Icc ht x.2)
      gcongr
    _ = _ := by ring

theorem isUnit (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A) :
    IsUnit (1 - prim (E:=E) ht * A) := by
  have H := (Real.summable_pow_div_factorial _).of_norm_bounded (iter_bound ht ha)
  exact ⟨⟨_,_,H.one_sub_mul_tsum_pow,H.tsum_pow_mul_one_sub⟩, rfl⟩

/-- Solution operator: input initial value and forcing. -/
def solve (ht : t ∈ Icc a b) (A : 𝒱) : E × Y →L[ℂ] Y :=
  (Ring.inverse (1 - prim (E:=E) ht * A)).comp
    ((ContinuousLinearMap.const ℂ _).coprod (prim ht))

theorem differentiableAt_solve (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A) :
    DifferentiableAt ℂ (solve ht) A := by
  unfold solve
  refine DifferentiableAt.clm_comp ?_ (differentiableAt_const _)
  apply DifferentiableAt.comp A (f := fun A => 1 - prim (E:=E) ht * A) (g := Ring.inverse)
  · exact differentiableAt_inverse (isUnit ht ha)
  · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)

theorem eq_solve_iff (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A)
    (e : E) (f y : Y) :
    y = solve ht A (e,f) ↔
      y = ContinuousMap.const _ e + prim ht (A y + f) := by
  rw [map_add, add_left_comm, ← sub_eq_iff_eq_add']
  let L := 1 - prim (E:=E) ht * A
  let z := ContinuousMap.const _ e + prim ht f
  change y = Ring.inverse L z ↔ L y = z
  have h : IsUnit L := isUnit ht ha
  constructor
  · intro hy
    rw [hy, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h]
    rfl
  · intro hy
    rw [← hy, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ h]
    rfl

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem eqOn_of_deriv {s : Set ℝ} (hs : Convex ℝ s) (ht : t ∈ s)
    {y z f : ℝ → E} (hy : ∀ x ∈ s, HasDerivWithinAt y (f x) s x)
    (hz : ∀ x ∈ s, HasDerivWithinAt z (f x) s x) (h : y t = z t) :
    EqOn y z s := by
  intro x hx
  simpa [h, sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => f x - f x) (C:=0)
    (fun x hx => (hy x hx).sub (hz x hx)) (by simp) ht hx

theorem eq_const_prim_iff (ht : t ∈ Icc a b) (e : E) (f y : Y) :
    y = ContinuousMap.const _ e + prim ht f ↔ atTime y t = e ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (atTime y) (atTime f x) (Icc a b) x := by
  let z := ContinuousMap.const _ e + prim ht f
  have dz (x) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (atTime z) (atTime f x) (Icc a b) x :=
    ((prim_deriv ht f hx).const_add e).congr_of_mem (fun u hu => by
      rw [atTime_mem _ hu, atTime_mem _ hu]; rfl) hx
  have hz : atTime z t = e := by simp [atTime_mem _ ht, z]
  constructor
  · rintro rfl; exact ⟨hz,dz⟩
  · rintro ⟨h,d⟩
    exact ContinuousMap.ext fun x => by
      simpa only [atTime_coe] using eqOn_of_deriv (convex_Icc ..) ht d dz (h.trans hz.symm) x.2

theorem solves_iff (ht : t ∈ Icc a b) {A : 𝒱} (ha : Causal t A)
    (e : E) (f y : Y) :
    y = solve ht A (e,f) ↔ atTime y t = e ∧ ∀ x ∈ Icc a b,
      HasDerivWithinAt (atTime y) (atTime (A y + f) x) (Icc a b) x := by
  rw [eq_solve_iff ht ha, eq_const_prim_iff]

/-! ## Linear ODE on a compact interval -/

local notation "𝒜" => C(Icc a b, E →L[ℂ] E)

def ivp (ht : t ∈ Icc a b) (A : 𝒜) (e : E) (f : Y) : Y :=
  solve ht (act A) (e,f)

theorem ivp_spec (ht : t ∈ Icc a b) (A : 𝒜) (e : E) (f : Y) :
    atTime (ivp ht A e f) t = e ∧ ∀ x ∈ Icc a b,
      HasDerivWithinAt (atTime (ivp ht A e f))
        (atTime A x (atTime (ivp ht A e f) x) + atTime f x) (Icc a b) x := by
  let y := ivp ht A e f
  obtain ⟨h,d⟩ := (solves_iff ht (causal_act A) e f y).mp rfl
  refine ⟨h, fun x hx => ?_⟩
  simpa only [atTime_mem _ hx, ContinuousMap.add_apply, act_apply] using d x hx

theorem differentiable_ivp (ht : t ∈ Icc a b) :
    Differentiable ℂ (fun p : 𝒜 × E × Y => ivp ht p.1 p.2.1 p.2.2) := by
  intro p
  unfold ivp
  apply DifferentiableAt.clm_apply
  · apply DifferentiableAt.comp p (f := fun p => act p.1) (g := solve ht)
    · exact differentiableAt_solve ht (causal_act p.1)
    · exact act.differentiableAt.comp p differentiableAt_fst
  · exact differentiableAt_snd.fst.prodMk differentiableAt_snd.snd

/-! ## Grönwall and uniqueness -/

section Bound

omit [NormedSpace ℂ E] [CompleteSpace E]

private theorem bound_right {y g : ℝ → E} {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) (ab : a ≤ b)
    (dy : ∀ x ∈ Icc a b, HasDerivWithinAt y (g x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, ‖g x‖ ≤ K * ‖y x‖ + D) :
    ‖y b‖ ≤ (‖y a‖ + D) * Real.exp ((K+1) * (b-a)) := by
  calc
    _ ≤ gronwallBound ‖y a‖ (K+1) D (b-a) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := g)
        (fun x hx => (dy x hx).continuousWithinAt) ?_ le_rfl ?_ _ (right_mem_Icc.mpr ab)
      · intro x hx
        exact (dy x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))
      · intro x hx
        exact (h x (Ico_subset_Icc_self hx)).trans
          (by gcongr; exact le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := by
      rw [gronwallBound_of_K_ne_0 (by positivity), add_mul _ D]
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_self hd (by linarith only [hk])) (by positivity))

theorem bound_closed {y g : ℝ → E} {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D)
    (dy : ∀ x ∈ uIcc a b, HasDerivWithinAt y (g x) (uIcc a b) x)
    (h : ∀ x ∈ uIcc a b, ‖g x‖ ≤ K * ‖y x‖ + D) :
    ‖y b‖ ≤ (‖y a‖ + D) * Real.exp ((K+1) * |b-a|) := by
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [uIcc_of_le hab] at dy h
    exact bound_right hk hd hab dy h
  · have m : MapsTo Neg.neg (Icc (-a) (-b)) (uIcc a b) := by
      rw [mapsTo_iff_image_subset, image_neg_Icc, neg_neg, neg_neg, uIcc_of_ge hab]
    rw [abs_of_nonpos (sub_nonpos.mpr hab), show -(b-a) = -b - -a by abel]
    have d (x) (hx : x ∈ Icc (-a) (-b)) :=
      (dy _ (m hx)).scomp x (hasDerivWithinAt_id x _).neg m
    simpa only [Function.comp_apply, neg_neg] using bound_right hk hd (neg_le_neg hab)
      (g := fun x => (-1:ℝ) • g (-x)) d (fun x hx => by simpa using h _ (m hx))

theorem bound {s : Set ℝ} (hs : s.OrdConnected) (ha : a ∈ s) (hb : b ∈ s)
    {y g : ℝ → E} {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D)
    (dy : ∀ x ∈ s, HasDerivWithinAt y (g x) s x)
    (h : ∀ x ∈ s, ‖g x‖ ≤ K * ‖y x‖ + D) :
    ‖y b‖ ≤ (‖y a‖ + D) * Real.exp ((K+1) * |b-a|) :=
  let sub := hs.uIcc_subset ha hb
  bound_closed hk hd (fun x hx => (dy x (sub hx)).mono sub)
    (fun x hx => h x (sub hx))

end Bound

variable {s : Set ℝ} {A : ℝ → E →L[ℂ] E} {y z f : ℝ → E}

omit [CompleteSpace E] in
theorem unique (hs : s.OrdConnected) (ht : t ∈ s) (ha : ContinuousOn A s)
    (dy : ∀ x ∈ s, HasDerivWithinAt y (A x (y x) + f x) s x)
    (dz : ∀ x ∈ s, HasDerivWithinAt z (A x (z x) + f x) s x)
    (h : y t = z t) : EqOn y z s := by
  intro x hx
  have sub := hs.uIcc_subset ht hx
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn (ha.mono sub)
  have k : 0 ≤ K := (norm_nonneg _).trans (hK _ left_mem_uIcc)
  have d (u) (hu : u ∈ uIcc t x) :=
    ((dy u (sub hu)).sub (dz u (sub hu))).mono sub
  simpa [h, sub_eq_zero] using bound_closed k le_rfl
    (g := fun u => A u (y u) + f u - (A u (z u) + f u)) d (fun u hu => by
      rw [add_sub_add_right_eq_sub, ← map_sub, add_zero]
      exact ((A u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)))

omit [CompleteSpace E] in
theorem unique_hom (hs : s.OrdConnected) (ht : t ∈ s) (ha : ContinuousOn A s)
    (dy : ∀ x ∈ s, HasDerivWithinAt y (A x (y x)) s x)
    (dz : ∀ x ∈ s, HasDerivWithinAt z (A x (z x)) s x)
    (h : y t = z t) : EqOn y z s :=
  unique (f:= fun _ => 0) hs ht ha (by simpa) (by simpa) h

/-! ## Arbitrary interval -/

theorem compact_nhd (hs : s.OrdConnected) (ht : t ∈ s) {x : ℝ} (hx : x ∈ s) :
    ∃ a b : ℝ, Icc a b ⊆ s ∧ Icc a b ∈ 𝓝[s] x ∧ x ∈ Icc a b ∧ t ∈ Icc a b := by
  obtain ⟨a,ha,hna⟩ : ∃ a ∈ s, Ici a ∈ 𝓝[s] x := by
    by_cases H : ∃ a ∈ s, a < x
    · obtain ⟨a,ha,h⟩ := H
      exact ⟨a,ha,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)⟩
    · push Not at H
      exact ⟨x,hx,mem_of_superset self_mem_nhdsWithin (fun y hy => H y hy)⟩
  obtain ⟨b,hb,hnb⟩ : ∃ b ∈ s, Iic b ∈ 𝓝[s] x := by
    by_cases H : ∃ b ∈ s, x < b
    · obtain ⟨b,hb,h⟩ := H
      exact ⟨b,hb,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)⟩
    · push Not at H
      exact ⟨x,hx,mem_of_superset self_mem_nhdsWithin (fun y hy => H y hy)⟩
  have hn : Icc (min a t) (max b t) ∈ 𝓝[s] x :=
    mem_of_superset (show Icc a b ∈ 𝓝[s] x from inter_mem hna hnb)
      (Icc_subset_Icc (min_le_left ..) (le_max_left ..))
  have hmin : min a t ∈ s := by rw [min_def]; split <;> assumption
  have hmax : max b t ∈ s := by rw [max_def]; split <;> assumption
  exact ⟨_,_, hs.out hmin hmax, hn,
    mem_of_mem_nhdsWithin hx hn, min_le_right .., le_max_right ..⟩

section Short

/-- Solution on a closed interval with raw coefficients. -/
private def short (ht : t ∈ Icc a b) (ha : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (e : E) : ℝ → E :=
  atTime (ivp ht ⟨_,ha.domRestrict⟩ e ⟨_,hf.domRestrict⟩)

private theorem short_spec (ht : t ∈ Icc a b) (ha : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (e : E) :
    short ht ha hf e t = e ∧ ∀ x ∈ Icc a b,
      HasDerivWithinAt (short ht ha hf e) (A x (short ht ha hf e x) + f x) (Icc a b) x := by
  obtain ⟨h,d⟩ := ivp_spec ht ⟨_,ha.domRestrict⟩ e ⟨_,hf.domRestrict⟩
  exact ⟨h, fun x hx => by
    specialize d x hx
    rw [atTime_mem (E:=E →L[ℂ] E) _ hx,
      atTime_mem ⟨_,hf.domRestrict⟩ hx] at d
    exact d⟩

end Short

open Classical in
/-- IVP solution without specifying interval of continuity. -/
def ivpOn (t : ℝ) (A : ℝ → E →L[ℂ] E) (e : E) (f : ℝ → E) (x : ℝ) : E :=
  if h : ContinuousOn A (uIcc t x) ∧ ContinuousOn f (uIcc t x)
  then short (t:=t) left_mem_uIcc h.1 h.2 e x
  else 0

private theorem eq_short (ht : t ∈ Icc a b) (ha : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (e : E) :
    EqOn (ivpOn t A e f) (short ht ha hf e) (Icc a b) := by
  intro x hx
  have sub := uIcc_subset_Icc ht hx
  have ha' := ha.mono sub
  have hf' := hf.mono sub
  rw [ivpOn, dite_eq_left ⟨ha',hf'⟩]
  have lt : t ∈ uIcc t x := left_mem_uIcc
  obtain ⟨h,d⟩ := short_spec lt ha' hf' e
  obtain ⟨h',d'⟩ := short_spec ht ha hf e
  exact unique ordConnected_uIcc lt ha' d
    (fun u hu => (d' u (sub hu)).mono sub) (h.trans h'.symm) right_mem_uIcc

theorem ivpOn_eq_ivp (ht : t ∈ Icc a b) (ha : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (e : E) :
    EqOn (ivpOn t A e f) (atTime (ivp ht ⟨_,ha.domRestrict⟩ e ⟨_,hf.domRestrict⟩)) (Icc a b) :=
  eq_short ht ha hf e

@[simp] theorem ivpOn_start (e : E) : ivpOn t A e f t = e := by
  have ht : t ∈ Icc t t := ⟨le_rfl,le_rfl⟩
  have ha : ContinuousOn A (Icc t t) := by simp
  have hf : ContinuousOn f (Icc t t) := by simp
  exact (eq_short ht ha hf e ht).trans (short_spec ht ha hf e).1

theorem ivpOn_deriv (hs : s.OrdConnected) (ht : t ∈ s)
    (ha : ContinuousOn A s) (hf : ContinuousOn f s) (e : E) {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt (ivpOn t A e f) (A x (ivpOn t A e f x) + f x) s x := by
  obtain ⟨l,r,hsub,hn,hx',ht'⟩ := compact_nhd hs ht hx
  have he := eq_short ht' (ha.mono hsub) (hf.mono hsub) e
  rw [he hx']
  exact (((short_spec ht' (ha.mono hsub) (hf.mono hsub) e).2 x hx').congr_of_mem
    (fun _ hu => he hu) hx').mono_of_mem_nhdsWithin hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra
