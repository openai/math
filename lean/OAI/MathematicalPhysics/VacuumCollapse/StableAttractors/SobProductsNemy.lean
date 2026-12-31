module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import Mathlib.Analysis.Calculus.MeanValue -- internal
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsAnalysis -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Nemytskii operators (integer Sobolev)

Main results:

* `hNorm_postcomp_bdd` (also `_ball`), `HOn.postcomp`, `HAt.postcomp`, `HNear.postcomp`.
* `hNorm_postcomp_sub` (also `_lip`): tame difference estimate.

On `HGeom` sets with polynomial costs. Jet bounds
through top order (plus one for differences), along range (segments
for differences). Low input norm here one derivative above embedding:
in the induction it's handy to use it even after differentiating once.

Proof guide to the induction:

Write low order as r+1. `Step`: from field bounds A there and B
at max(r+1,n), get Hⁿ bound `W * B` for superposition, `W = A^n/A`
(`1 ≤ A ≤ B`; suppress geometry and linear dependence on jet bounds).

`tangent`: Step through n implies that for superposition into operators,
applying the result to a field with bounds X at r and Y at max(n,r)
gives bound `W * (A*Y+B*X)`. Indeed, Step gives costs

* `W * B` at n, as above;
* `W * A` at min(n,r) (apply Step there with A also as B).

Then mixed product crosses high with low: also when n < r, since we have
paired n with r in both terms.

`step`: this implies the next order by differentiating, using
`X=A, Y=B` on the differentiated field (`via_pd` for the local justification).

For differences use `tangent` again on the parameter derivative.
Integration only needs pointwise convergence of Riemann sums by
`hOn_fatou`; see `via_path`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

-- begin internal

namespace Composition

open Torus Torus.Bill Filter Topology

variable {d n r : ℕ} {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {L J : ℝ} {s : Set (X d)} {f : X d → E} {F : E → G}

private def tab (h : HGeom s L) : Tab :=
  ⟨fun _ => L, fun _ => h.one_le, monotone_const⟩

private def size (d : ℕ) : Bill := (charge (by norm_num : (0:ℝ)<2) * fee 0)^d

private theorem size_lp (hs : HGeom s L) (hJ : 0 ≤ J) (cf : ContinuousOn f s)
    (b : ∀ x ∈ s, ‖f x‖ ≤ J) :
    MemLp f 2 (volIn s) ∧ lpNorm f 2 (volIn s) ≤ size d (tab hs) * J := by
  have hL := zero_le_one.trans hs.one_le
  have vol : volIn s univ ≤ ENNReal.ofReal ((2*L)^d) := by
    have sub : interior s ⊆ Metric.closedBall 0 L :=
      fun x hx => mem_closedBall_zero_iff.mpr (hs.small x (interior_subset hx))
    rw [volIn, Measure.restrict_apply_univ]
    refine (measure_mono sub).trans ?_
    simp [Real.volume_pi_closedBall _ hL]
  let : IsFiniteMeasure (volIn s) := ⟨vol.trans_lt ENNReal.ofReal_lt_top⟩
  have ae := (ae_restrict_mem (μ := volume) isOpen_interior.measurableSet).mono
    (fun x hx => b x (interior_subset hx))
  have lp : MemLp f 2 (volIn s) := .of_bound
    ((cf.mono interior_subset).aestronglyMeasurable isOpen_interior.measurableSet) J ae
  refine ⟨lp, ?_⟩
  rw [mul_comm]
  refine (mono_mul_lp (memLp_const (1:ℝ)) hJ (by simpa using ae)).trans
    (mul_le_mul_of_nonneg_left ?_ hJ)
  rw [lpNorm_const' (by simp) (by simp), norm_one, one_mul]
  have le : (volIn s).real univ ≤ (2*L)^d := ENNReal.toReal_le_of_le_ofReal (by positivity) vol
  change _ ≤ (2*L)^d
  exact (Real.rpow_le_rpow measureReal_nonneg le (by positivity)).trans
    (Real.rpow_le_self_of_one_le (one_le_pow₀ (by linarith only [hs.one_le])) (by norm_num))

private structure Outer (n : ℕ) (f : X d → E) (F : E → G) (s : Set (X d)) (J : ℝ) : Prop where
  j0 : 0 ≤ J
  reg : ∀ x ∈ s, CAt n F (f x)
  bound : ∀ x ∈ s, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k F (f x)‖ ≤ J

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

private theorem Outer.cont (h : Outer n f F s J) (cf : ContinuousOn f s) :
    ContinuousOn (F ∘ f) s :=
  fun x hx => (h.reg x hx).continuousAt.comp_continuousWithinAt (cf x hx)

private theorem Outer.lower (h : Outer n f F s J) {m} (hm : m ≤ n) : Outer m f F s J :=
  ⟨h.j0, fun x hx => (h.reg x hx).of_le (by exact_mod_cast hm),
    fun x hx k hk => h.bound x hx k (hk.trans hm)⟩

private theorem outer_derivative (j0 : 0 ≤ J) (reg : ∀ x ∈ s, CAt (n+1) F (f x))
    (h : ∀ x ∈ s, ∀ k : ℕ, 1 ≤ k → k ≤ n+1 → ‖iteratedFDeriv ℝ k F (f x)‖ ≤ J) :
    Outer n f (fderiv ℝ F) s J := by
  refine ⟨j0, fun x hx => (reg x hx).fderiv_right (by simp), fun x hx k hk => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h x hx _ (by omega) (Nat.succ_le_succ hk)

end

private structure Data (n r : ℕ) (f : X d → E) (s : Set (X d)) (A B : ℝ) : Prop where
  high : HOn (max n r) f s
  low : hNorm r f s ≤ A
  top : hNorm (max n r) f s ≤ B
  one : 1 ≤ A
  le : A ≤ B

variable {A B : ℝ}

section
omit [FiniteDimensional ℝ E]

private theorem Data.lower (hf : Data n r f s A B) {j} (hj : j ≤ n) : Data j r f s A B :=
  ⟨hf.high.of_le (by omega), hf.low, (hNorm_of_le f s (by omega)).trans hf.top, hf.one, hf.le⟩

private theorem Data.early (hf : Data n r f s A B) {j} (hj : j ≤ r) : Data j r f s A A :=
  ⟨hf.high.of_le (by omega), hf.low, by rw [max_eq_right hj]; exact hf.low, hf.one, le_rfl⟩

private theorem exactData (hf : HOn n f s) (hn : r ≤ n) :
    Data n r f s (1+hNorm r f s) (1+hNorm n f s) :=
  ⟨by rwa [max_eq_left hn], le_add_of_nonneg_left zero_le_one,
    by rw [max_eq_left hn]; exact le_add_of_nonneg_left zero_le_one,
    le_add_of_nonneg_right (hNorm_nonneg ..), add_le_add le_rfl (hNorm_of_le f s hn)⟩

end

-- Unified growth factor, even for n = 0.

private def W (n : ℕ) (A : ℝ) : ℝ := A^n / A

private theorem W_eq (hn : 0 < n) (hA : 1 ≤ A) : W n A = A^(n-1) := by
  obtain _ | n := n
  · omega
  rw [W, pow_succ, mul_div_cancel_right₀ _ (zero_lt_one.trans_le hA).ne', Nat.add_sub_cancel]

omit [FiniteDimensional ℝ E] in
private theorem Outer.lp (ho : Outer n f F s J) (hs : HGeom s L) (hf : Data n r f s A B) :
    MemLp (F ∘ f) 2 (volIn s) ∧
      lpNorm (F ∘ f) 2 (volIn s) ≤ size d (tab hs) * J * W n A * B := by
  obtain ⟨m, b⟩ := size_lp hs ho.j0 (ho.cont hf.high.2)
    (fun x hx => by simpa using ho.bound x hx 0 (Nat.zero_le _))
  rw [mul_assoc (_*J)]
  refine ⟨m, b.trans (le_mul_of_one_le_right (mul_nonneg ((size d).nonneg _) ho.j0) ?_)⟩
  rw [W, div_mul_eq_mul_div, one_le_div (zero_lt_one.trans_le hf.one)]
  exact hf.le.trans (le_mul_of_one_le_left (zero_le_one.trans (hf.one.trans hf.le))
    (one_le_pow₀ hf.one))

-- Step for output order n, low input norm at r+1.

variable (E G) in
private def Step (d n r : ℕ) (P : Bill) : Prop :=
  ∀ ⦃s : Set (X d)⦄ ⦃f : X d → E⦄ ⦃F : E → G⦄ ⦃L J A B⦄ (hs : HGeom s L),
    Data n (r+1) f s A B → Outer n f F s J →
    HOn n (F ∘ f) s ∧ hNorm n (F ∘ f) s ≤ P (tab hs) * J * W n A * B

private theorem pad {m : ℕ} {p q : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hq : 0 ≤ q)
    (hn : m ≤ n) (hp : p ≤ q) :
    p * J * W m A * B ≤ q * J * W n A * B := by
  unfold W
  apply mul_le_mul_of_nonneg_right _ hB
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp hJ)
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hA hn) (by positivity))
    (by positivity) (by positivity)

variable (E G) in
private theorem act_mixed (d n r : ℕ) (hr : d < 2*r) :
    ∃ P : Bill, ∀ ⦃s : Set (X d)⦄ ⦃v : X d → E →L[ℝ] G⦄ ⦃u⦄
      ⦃L X X' Y Y'⦄ (hs : HGeom s L),
      MemH n v s → MemH (max n r) u s →
      hNorm n v s ≤ X → hNorm (min n r) v s ≤ X' →
      hNorm (max n r) u s ≤ Y → hNorm r u s ≤ Y' →
      MemH n (fun x => v x (u x)) s ∧
      hNorm n (fun x => v x (u x)) s ≤ P (tab hs) * (X*Y' + X'*Y) := by
  obtain ⟨N, P, hP, H⟩ := hNorm_bilinear_mixed (E →L[ℝ] G) E G d n (max n r) (min n r) r n
    le_rfl (le_max_left ..) (min_le_left ..) (le_max_right ..) (by omega) (by omega)
  refine ⟨charge hP * fee 0 ^ N, fun s v u L X X' Y Y' hs hv hu x x' y y' => ?_⟩
  refine ⟨hv.bilinear hu hs (.id ℝ _) le_rfl (le_max_left ..) (by omega),
    (H (.id ℝ _) hs hv hu).trans ?_⟩
  have p0 := mul_nonneg hP.le (pow_nonneg (zero_le_one.trans hs.one_le) N)
  refine mul_le_mul (mul_le_of_le_one_right p0 (ContinuousLinearMap.norm_id_le)) ?_ ?_ p0
  · exact add_le_add
      (mul_le_mul x y' (hNorm_nonneg ..) ((hNorm_nonneg ..).trans x))
      (mul_le_mul x' y (hNorm_nonneg ..) ((hNorm_nonneg ..).trans x'))
  · exact add_nonneg (mul_nonneg (hNorm_nonneg ..) (hNorm_nonneg ..))
      (mul_nonneg (hNorm_nonneg ..) (hNorm_nonneg ..))

-- Tangent estimate: multiply the composed coefficient by a vector field.

variable (E G) in
private theorem tangent (hr : d < 2*r)
    (hi : ∃ P, Step E (E →L[ℝ] G) d n r P)
    (lo : ∃ P, Step E (E →L[ℝ] G) d (min n r) r P) :
    ∃ P : Bill, ∀ ⦃s : Set (X d)⦄ ⦃f : X d → E⦄ ⦃F : E → E →L[ℝ] G⦄ ⦃L J A B⦄ (hs : HGeom s L),
      Data n (r+1) f s A B → Outer n f F s J →
      ∀ ⦃u X Y⦄, MemH (max n r) u s → hNorm r u s ≤ X → hNorm (max n r) u s ≤ Y →
        MemH n (fun x => F (f x) (u x)) s ∧
        hNorm n (fun x => F (f x) (u x)) s ≤ P (tab hs) * J * W n A * (A*Y+B*X) := by
  obtain ⟨P, hi⟩ := hi
  obtain ⟨Q, lo⟩ := lo
  obtain ⟨R, act⟩ := act_mixed E G d n r hr
  refine ⟨R*(P+Q), fun s f F L J A B hs hf ho u X Y hu x y => ?_⟩
  obtain ⟨mh, bh⟩ := hi hs hf ho
  have bl := (lo hs (hf.early (by omega)) (ho.lower (min_le_left ..))).2
  have hA := zero_le_one.trans hf.one
  have T := (P+Q : Bill).nonneg (tab hs)
  obtain ⟨m, l⟩ := act hs mh.1 hu
    (bh.trans (pad hf.one (hA.trans hf.le) ho.j0 T le_rfl
      (le_add_of_nonneg_right (Q.nonneg _))))
    (bl.trans (pad hf.one hA ho.j0 T (min_le_left ..)
      (le_add_of_nonneg_left (P.nonneg _))))
    y x
  rw [Bill.mul_apply]
  exact ⟨m, l.trans (le_of_eq (by ring))⟩

omit [FiniteDimensional ℝ E] in
private theorem via_pd (hf : ContinuousOn f s) (ho : Outer (n+1) f F s J)
    (cf : COn 1 f (interior s)) (lp : MemLp (F ∘ f) 2 (volIn s)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i : Fin d, let g x := fderiv ℝ F (f x) (pd i f x)
      MemH n g s ∧ hNorm n g s ≤ R) :
    HOn (n+1) (F ∘ f) s ∧
    hNorm (n+1) (F ∘ f) s ≤ lpNorm (F ∘ f) 2 (volIn s) + (d+1)*R := by
  have c x (hx : x ∈ interior s) : CAt 1 F (f x) :=
    (ho.reg x (interior_subset hx)).of_le (by exact_mod_cast (show 1 ≤ n+1 by omega))
  have reg : COn 1 (F ∘ f) (interior s) := fun x hx => (c x hx).comp x (cf x hx)
  have e i : (fun x => fderiv ℝ F (f x) (pd i f x)) =ᵐ[volIn s] pd i (F ∘ f) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [pd, pd, fderiv_comp x ((c x hx).differentiableAt (by simp))
      ((cf x hx).differentiableAt (by simp))]
    rfl
  have m := memH_of_pd reg lp (fun i => (h i).1.congr (e i))
  refine ⟨⟨m, ho.cont hf⟩, (m.norm_succ_le reg).trans (add_le_add le_rfl
    ((Finset.sum_le_sum (fun i _ => ((h i).1.norm_congr (e i)).symm.le.trans (h i).2)).trans ?_))⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul]
  exact le_add_of_nonneg_right hR

variable (E G) in
private theorem step (d n r : ℕ) (hr : d < 2*r) : ∃ P, Step E G d n r P := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    obtain _ | n := n
    · refine ⟨size d, fun s f F L J A B hs hf ho => ?_⟩
      obtain ⟨lp, bd⟩ := ho.lp hs hf
      exact ⟨⟨memH_zero_iff.mpr lp, ho.cont hf.high.2⟩, by rwa [hNorm_order_zero]⟩
    obtain ⟨P, H⟩ := tangent E G hr (ih n (by omega) _) (ih (min n r) (by omega) _)
    refine ⟨size d + charge (by positivity : (0:ℝ) < (d+1)*2) * P,
      fun s f F L J A B hs hf ho => ?_⟩
    obtain ⟨lp, bd⟩ := ho.lp hs hf
    have cf := hf.high.cOn (k := 1) (by omega)
    let R := P (tab hs) * J * W n A * (A*B + B*A)
    have hR : 0 ≤ R := by
      have := P.nonneg (tab hs)
      have := ho.j0
      have := hf.one
      have := hf.one.trans hf.le
      unfold R W
      positivity
    have tang := H hs (hf.lower (Nat.le_succ _))
      (outer_derivative ho.j0 ho.reg (fun x hx k _ => ho.bound x hx k))
    have high := hf.high.1
    have top := hf.top
    rw [show max (n+1) (r+1) = max n r + 1 by omega] at high top
    obtain ⟨m, b⟩ := via_pd hf.high.2 ho cf lp hR (fun i =>
      tang (high.pder cf i)
        (((hf.high.1.of_le (by omega)).norm_pd_le cf i).trans hf.low)
        ((high.norm_pd_le cf i).trans top))
    exact ⟨m, b.trans ((add_le_add bd le_rfl).trans (le_of_eq (by
      rw [Bill.add_apply, Bill.mul_apply, charge_apply]
      unfold R W
      rw [pow_succ]
      ring)))⟩

end Composition
open StableAttractors.Composition
open Filter Topology

-- end internal

variable (E G : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Tame composition for HOn fields; low norm at order r. -/
theorem hNorm_postcomp_bdd (d n r : ℕ) (hr : d + 2 < 2*r) (hn : r ≤ n) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ ⦃s : Set (X d)⦄ ⦃L f⦄ (F : E → G) ⦃J : ℝ⦄,
        HGeom s L → HOn n f s →
        (∀ x ∈ s, CAt n F (f x)) →
        0 ≤ J → (∀ x ∈ s, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k F (f x)‖ ≤ J) →
        HOn n (fun x => F (f x)) s ∧
        hNorm n (fun x => F (f x)) s ≤
          C * L^N * J * (1 + hNorm r f s)^(n-1) * (1 + hNorm n f s) := /-impl-/ by
  obtain _ | r := r
  · omega
  obtain ⟨P, H⟩ := step E G d n r (by omega)
  obtain ⟨N, C, hC, h⟩ := P.poly
  refine ⟨N, C, hC, fun s L f F J hs hf reg j b => ?_⟩
  have data := exactData hf hn
  obtain ⟨m, l⟩ := H hs data ⟨j, reg, b⟩
  rw [← W_eq (by omega) data.one]
  have pos : 0 ≤ C*L^N := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hs.one_le) _)
  exact ⟨m, l.trans (pad data.one (zero_le_one.trans (data.one.trans data.le)) j pos le_rfl
    (h (tab hs)))⟩

variable {E G}
variable {d n : ℕ} {s : Set (X d)} {L : ℝ} {f : X d → E} {F : E → G}

-- begin internal

namespace Composition
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
private theorem compact_bound {K : Set E} (hK : IsCompact K) (hF : COn n F K) :
    ∃ J > (0:ℝ), ∀ x ∈ K, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k F x‖ ≤ J := by
  have bound k (hk : k ≤ n) : ∃ C > (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ k F x‖ ≤ C := by
    obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn
      (fun x hx => ((hF x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast hk)).continuousWithinAt)
    exact ⟨max 1 C, by positivity, fun x hx => (h x hx).trans (le_max_right ..)⟩
  obtain ⟨J, hJ, h⟩ := Torus.uniform_const_le bound
  refine ⟨J, hJ, fun x hx k hk => ?_⟩
  obtain ⟨C, _, hC, b⟩ := h k hk
  exact (b x hx).trans hC

private theorem compact_post (hf : HOn n f s) (hs : HGeom s L) (hn : d+2 < 2*n)
    {K : Set E} (hK : IsCompact K) (hF : COn n F K) (h : MapsTo f s K) :
    HOn n (F ∘ f) s := by
  obtain ⟨J, j, b⟩ := compact_bound hK hF
  obtain ⟨_, _, _, H⟩ := hNorm_postcomp_bdd E G d n n hn le_rfl
  exact (H F hs hf (fun x hx => hF _ (h hx)) j.le (fun x hx => b _ (h hx))).1

end Composition

-- end internal

theorem HAt.postcomp {x : X d} (hf : HAt n f x) (hn : d + 2 < 2*n)
    (hF : CAt n F (f x)) :
    HAt n (fun y => F (f y)) x := /-impl-/ by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hF.eventually (by simp))
  have c := hf.continuousAt
  obtain ⟨u, nu, hu⟩ := hf
  obtain ⟨p, hp, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem nu (c (Metric.closedBall_mem_nhds _ hr)))
  obtain ⟨_, hg⟩ := (lipDomain_ball x hp).hGeom Metric.isBounded_ball
  exact ⟨_, Metric.ball_mem_nhds _ hp, compact_post (hu.mono (hb.trans inter_subset_left))
    hg hn (isCompact_closedBall ..) (fun _ hy => h hy) (fun _ hy => (hb hy).2)⟩

theorem HNear.postcomp (hf : HNear n f s) (hn : d + 2 < 2*n)
    (hF : ∀ x ∈ s, CAt n F (f x)) :
    HNear n (fun y => F (f y)) s := /-impl-/ by
  intro x hx
  obtain ⟨u, nu, g, hg, e⟩ := hf x hx
  obtain ⟨t, nt, ht⟩ := HAt.postcomp ⟨_, nu, hg⟩ hn
    ((e ⟨hx, mem_of_mem_nhds nu⟩) ▸ hF x hx)
  exact ⟨_, inter_mem nu nt, _, ht.mono inter_subset_right,
    fun y hy => congrArg F (e ⟨hy.1, hy.2.1⟩)⟩

theorem HOn.postcomp (hf : HOn n f s) (hs : HGeom s L) (hn : d + 2 < 2*n)
    (hF : COn n F (closure (f '' s))) :
    HOn n (fun y => F (f y)) s := /-impl-/ by
  refine compact_post hf hs hn ?_ hF (fun x hx => subset_closure ⟨x, hx, rfl⟩)
  refine (isCompact_closedBall 0 (hExtCost E d n L * hNorm n f s)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hf.eval hs (by omega) hx)

-- begin internal

namespace Composition

/-! Difference estimate by mesh averages; Fatou closes the argument
without any global growth condition off the path. -/

private def node (m i : ℕ) : ℝ := i / ((m:ℝ)+1)

private theorem node_mem (m i : ℕ) (hi : i ≤ m+1) : node m i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold node; positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

private theorem delta (m i : ℕ) :
    node m (i+1) - node m i = ((m:ℝ)+1)⁻¹ := by
  unfold node; push_cast; ring

private def sample (v : ℝ → G) (m : ℕ) : G :=
  ((m:ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (m+1), v (node m i)

section
omit [FiniteDimensional ℝ G]

private theorem sample_step {p v : ℝ → G} (hd : ∀ x ∈ Icc 0 1, HasDerivAt p (v x) x)
    {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ x ∈ Icc a b, dist (v x) (v a) ≤ ε) :
    ‖p b - p a - (b-a) • v a‖ ≤ ε * (b-a) := by
  let q x := p x - x • v a
  have d x (hx : x ∈ Icc a b) :
      HasDerivWithinAt q (v x - v a) (Icc a b) x := by
    have hx' := hd x (Icc_subset_Icc ha hb hx)
    simpa using! (hx'.sub ((hasDerivAt_id' x).smul_const (v a))).hasDerivWithinAt
      (s := Icc a b)
  rw [sub_smul, sub_sub_sub_comm]
  exact norm_image_sub_le_of_norm_deriv_le_segment' d
    (fun x hx => by rw [← dist_eq_norm]; exact h x (Ico_subset_Icc_self hx))
    b (right_mem_Icc.mpr hab)

private theorem sample_limit {p v : ℝ → G} (hd : ∀ x ∈ Icc 0 1, HasDerivAt p (v x) x)
    (c : ContinuousOn v (Icc 0 1)) :
    Tendsto (sample v) atTop (𝓝 (p 1 - p 0)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) (ε/2) (by positivity)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with m hm
  have e : p 1 - p 0 = ∑ i ∈ Finset.range (m+1), (p (node m (i+1)) - p (node m i)) := by
    rw [Finset.sum_range_sub (fun i => p (node m i))]
    simp [node, show (m:ℝ)+1 ≠ 0 by positivity]
  rw [dist_comm, dist_eq_norm, e, sample, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans_lt ((Finset.sum_le_sum (g := fun _ => ε/2 * ((m:ℝ)+1)⁻¹)
    (fun i hi => ?_)).trans_lt ?_)
  · have hil := Finset.mem_range.mp hi
    have ha := node_mem m i hil.le
    have hb := node_mem m (i+1) hil
    rw [← delta m i]
    refine sample_step hd ha.1 (sub_nonneg.mp (by rw [delta]; positivity)) hb.2
      (fun x hx => (H x (Icc_subset_Icc ha.1 hb.2 hx) _ ha ?_).le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_sub hx.2 le_rfl).trans_lt (by rw [delta, ← one_div]; exact hm)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    exact half_lt_self he

end

private theorem via_path (hs : HGeom s L) (hn : d < 2*n)
    (p v : ℝ → X d → G) {R : ℝ}
    (hd : ∀ x ∈ s, ∀ t ∈ Icc 0 1, HasDerivAt (fun t => p t x) (v t x) t)
    (cv : ∀ x ∈ s, ContinuousOn (fun t => v t x) (Icc 0 1))
    (hv : ∀ t ∈ Icc 0 1, HOn n (v t) s ∧ hNorm n (v t) s ≤ R) :
    HOn n (p 1-p 0) s ∧ hNorm n (p 1-p 0) s ≤ R := by
  have h m i (hi : i ∈ Finset.range (m+1)) := hv _ (node_mem m i (Finset.mem_range.mp hi).le)
  have a m := hOn_sum (fun i hi => (h m i hi).1)
  refine hOn_fatou hs hn (fun m => (a m).smul ((m:ℝ)+1)⁻¹)
    (fun m => ?_) tendsto_const_nhds (fun x hx => ?_)
  · rw [(a m).1.norm_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    simpa using (hNorm_sum_le fun i hi => (h m i hi).1.1).trans
      (Finset.sum_le_sum (fun i hi => (h m i hi).2))
  · simp only [Pi.smul_apply, Finset.sum_apply]
    exact sample_limit (p := fun t => p t x) (v := fun t => v t x) (hd x hx) (cv x hx)

private def mix (f g : X d → E) (t : ℝ) := t • f + (1-t) • g

variable {g : X d → E}

private theorem mix_cost (hf : HOn n f s) (hg : HOn n g s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    1 + hNorm n (mix f g t) s ≤ 1 + hNorm n f s + hNorm n g s := by
  have h := (hf.1.smul t).norm_add_le (hg.1.smul (1-t))
  rw [hf.1.norm_smul, hg.1.norm_smul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  rw [add_assoc]
  exact add_le_add le_rfl (h.trans (add_le_add
    (mul_le_of_le_one_left (hNorm_nonneg ..) ht.2)
    (mul_le_of_le_one_left (hNorm_nonneg ..) (sub_le_self _ ht.1))))

omit [FiniteDimensional ℝ E] in
private theorem mix_deriv (f g : X d → E) (x : X d) (t : ℝ) :
    HasDerivAt (fun τ => mix f g τ x) ((f-g) x) t := by
  have h := ((hasDerivAt_id' t).smul_const (f x)).add
    (((hasDerivAt_const t 1).sub (hasDerivAt_id' t)).smul_const (g x))
  simpa [sub_eq_add_neg] using! h

private theorem diff_pad {a A b B p q J X Y : ℝ} (hn : 0 < n)
    (ha : 1 ≤ a) (hab : a ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hp : 0 ≤ p) (hq : p ≤ q) (hj : 0 ≤ J) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    p*J*W n a*(a*Y + b*X) ≤ q*J*A^(n-1)*(A*Y + B*X) := by
  rw [W_eq hn ha]
  have := ha.trans hab
  have := ha.trans hA
  have := hp.trans hq
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hq hj)
      (pow_le_pow_left₀ (by positivity) hA _) (by positivity) (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_right hA hY) (mul_le_mul_of_nonneg_right hB hX)

end Composition

-- end internal

variable (E G)

/-- Tame difference estimate. Derivative bounds only needed along
the segments between corresponding values. -/
theorem hNorm_postcomp_sub (d n r : ℕ) (hr : d + 2 < 2*r) (hn : r ≤ n) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ ⦃s : Set (X d)⦄ ⦃L f g⦄ (F : E → G) ⦃J A B : ℝ⦄,
        HGeom s L → HOn n f s → HOn n g s →
        1 + hNorm r f s + hNorm r g s ≤ A →
        1 + hNorm n f s + hNorm n g s ≤ B →
        0 ≤ J → (∀ x ∈ s, ∀ y ∈ segment ℝ (f x) (g x),
          CAt (n + 1) F y ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → ‖iteratedFDeriv ℝ k F y‖ ≤ J) →
        HOn n (fun x => F (f x) - F (g x)) s ∧
        hNorm n (fun x => F (f x) - F (g x)) s ≤
          C * L^N * J * A^(n-1) * (A * hNorm n (f-g) s + B * hNorm r (f-g) s) := /-impl-/ by
  obtain _ | r := r
  · omega
  have hr' : d < 2*r := by omega
  obtain ⟨P, H⟩ := tangent E G hr' (step _ _ d n r hr') (step _ _ d _ r hr')
  rw [max_eq_left (by omega : r ≤ n)] at H
  obtain ⟨N, C, c, hC⟩ := P.poly
  refine ⟨N, C, c, fun s L f g F J A B hs hf hg ha hb j h => ?_⟩
  have facts t (ht : t ∈ Icc 0 1) x hx := h x hx (mix f g t x)
    ⟨t, 1-t, ht.1, sub_nonneg.mpr ht.2, by ring, rfl⟩
  have outer t (ht : t ∈ Icc 0 1) : Outer n (mix f g t) (fderiv ℝ F) s J :=
    outer_derivative j (fun x hx => (facts t ht x hx).1) (fun x hx => (facts t ht x hx).2)
  let p (t : ℝ) x := F (mix f g t x)
  let v (t : ℝ) x := fderiv ℝ F (mix f g t x) ((f-g) x)
  rw [show (fun x => F (f x)-F (g x)) = p 1-p 0 by funext x; simp [p, mix]]
  refine via_path hs (by omega) p v (fun x hx t ht => ?_) (fun x hx t ht => ?_) (fun t ht => ?_)
  · exact ((facts t ht x hx).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (mix_deriv f g x t)
  · exact ((((outer t ht).reg x hx).continuousAt.comp (f := fun τ => mix f g τ x)
      (mix_deriv f g x t).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  · have hm : HOn n (mix f g t) s := (hf.smul _).add (hg.smul _)
    have data := exactData hm hn
    obtain ⟨m, l⟩ := H hs data (outer t ht) (hf.sub hg).1
      (hNorm_of_le _ _ (Nat.le_succ _)) le_rfl
    refine ⟨⟨m, ((outer t ht).cont hm.2).clm_apply (hf.sub hg).2⟩, l.trans ?_⟩
    exact diff_pad (by omega) data.one data.le
      ((mix_cost (hf.of_le hn) (hg.of_le hn) ht).trans ha) ((mix_cost hf hg ht).trans hb)
      (P.nonneg (tab hs)) (hC (tab hs)) j (hNorm_nonneg ..) (hNorm_nonneg ..)

variable {E G}

-- begin internal

private theorem image_small (hs : HGeom s L) (hn : d+2 < 2*n) {R : ℝ}
    (hf : HOn n f s) (h : hNorm n f s ≤ R) :
    MapsTo f s (Metric.closedBall 0 (hExtCost E d n L * |R|)) :=
  fun _ hx => mem_closedBall_zero_iff.mpr ((hf.eval hs (by omega) hx).trans
    (mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (hExtCost_nonneg ..)))

-- end internal

theorem hNorm_postcomp_ball (hs : HGeom s L) (hn : d + 2 < 2*n)
    (hF : ContDiff ℝ n F) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f⦄, HOn n f s → hNorm n f s ≤ R →
      hNorm n (fun x => F (f x)) s ≤ C := /-impl-/ by
  obtain ⟨J, hJ, b⟩ := compact_bound
    (isCompact_closedBall 0 (hExtCost E d n L * |R|)) (fun _ _ => hF.contDiffAt)
  obtain ⟨N, C, hC, H⟩ := hNorm_postcomp_bdd E G d n n hn le_rfl
  have := zero_lt_one.trans_le hs.one_le
  refine ⟨C * L^N * J * (1+|R|)^n, by positivity, fun f hf h =>
    (H F hs hf (fun _ _ => hF.contDiffAt) hJ.le
      (fun _ hx => b _ (image_small hs hn hf h hx))).2.trans ?_⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (hNorm_nonneg ..))
    (add_le_add le_rfl (h.trans (le_abs_self _))) _

theorem hNorm_postcomp_lip (hs : HGeom s L) (hn : d + 2 < 2*n)
    (hF : ContDiff ℝ (n+1) F) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f g⦄, HOn n f s → HOn n g s →
      hNorm n f s ≤ R → hNorm n g s ≤ R →
      hNorm n (fun x => F (f x) - F (g x)) s ≤ C * hNorm n (f - g) s := /-impl-/ by
  obtain ⟨J, hJ, b⟩ := compact_bound (n := n+1)
    (isCompact_closedBall 0 (hExtCost E d n L * |R|)) (fun _ _ => hF.contDiffAt)
  obtain ⟨N, C, hC, H⟩ := hNorm_postcomp_sub E G d n n hn le_rfl
  have := zero_lt_one.trans_le hs.one_le
  let A := 1 + |R| + |R|
  refine ⟨C * L^N * J * A^(n-1) * (A+A), by positivity, fun f g hf hg h h' => ?_⟩
  have ha : 1+hNorm n f s+hNorm n g s ≤ A :=
    add_le_add (add_le_add le_rfl (h.trans (le_abs_self _))) (h'.trans (le_abs_self _))
  rw [mul_assoc _ (A+A), add_mul]
  refine (H F hs hf hg ha ha hJ.le (fun x hx y hy => ⟨hF.contDiffAt, fun k _ hk => ?_⟩)).2
  exact b _ ((convex_closedBall _ _).segment_subset
    (image_small hs hn hf h hx) (image_small hs hn hg h' hx) hy) k hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
