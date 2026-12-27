module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Frame

/-!
# Moment transfer for frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open ProbabilityTheory
open scoped RealInnerProductSpace

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) (T : α → β) (ν : Measure β)

/-- Test with error. -/
structure Near (f : β → ℝ) (ε : ℝ) : Prop where
  left : Integrable (fun x => f (T x)) μ
  right : Integrable f ν
  bound : |(∫ x, f (T x) ∂μ) - ∫ y, f y ∂ν| ≤ ε

variable {μ T ν} {f g : β → ℝ} {a b : ℝ}

theorem Near.mono (h : Near μ T ν f a) (he : a ≤ b) :
    Near μ T ν f b :=
  ⟨h.left,h.right,h.bound.trans he⟩

theorem Near.scale (h : Near μ T ν f a) (c : ℝ) (hc : 0 ≤ c) :
    Near μ T ν (fun y => c * f y) (c * a) where
  left := h.left.const_mul _
  right := h.right.const_mul _
  bound := by
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.bound hc

theorem Near.sub (h : Near μ T ν f a) (k : Near μ T ν g b) :
    Near μ T ν (fun y => f y - g y) (a+b) where
  left := h.left.sub k.left
  right := h.right.sub k.right
  bound := by
    rw [integral_sub h.left k.left, integral_sub h.right k.right, sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add h.bound k.bound)

theorem near_sum {ι : Type*} [Fintype ι] {f : ι → β → ℝ} {a : ι → ℝ}
    (h : ∀ i, Near μ T ν (f i) (a i)) :
    Near μ T ν (fun y => ∑ i, f i y) (∑ i, a i) where
  left := integrable_finsetSum _ (fun i _ => (h i).left)
  right := integrable_finsetSum _ (fun i _ => (h i).right)
  bound := by
    rw [integral_finsetSum _ (fun i _ => (h i).left),
        integral_finsetSum _ (fun i _ => (h i).right), ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => (h i).bound)
end

variable {α : Type*} [MeasurableSpace α] {J I : Type} [Fintype J] [Fintype I]
local notation "E" => EuclideanSpace ℝ J

/-- Models ν to degree D. -/
structure Twin (μ : Measure α) (T : α → E) (ν : Measure E) (D : ℕ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  mono {n : ℕ} (hn : n ≤ D) (x : Fin n → E) (hx : ∀ i, ‖x i‖^2 ≤ 2) :
    Near μ T ν (monomial x) ε

variable {μ : Measure α} {T : α → EuclideanSpace ℝ J} {ν : Measure (EuclideanSpace ℝ J)} {N ε : ℝ} {D : ℕ}

namespace Frame

variable (F : Frame J I N)


private lemma twin_step (tw : Twin μ T ν D ε) (d : ℕ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 64)
    (m : ℕ) {n : ℕ} (hn : n + d*m ≤ D) (x : Fin n → E) (hx : ∀ i, ‖x i‖^2 ≤ 2) :
    Near μ T ν (fun y => monomial x y * (F.stat d y - c)^m) (70^m * ε) := by
  induction m generalizing n with
  | zero => simpa using tw.mono (by simpa using hn) x hx
  | succ m ih =>
    rw [Nat.mul_succ] at hn
    let vx (i : I) := Fin.append x (fun _ : Fin d => F.v i)
    have h (i j) : ‖vx i j‖^2 ≤ 2 := by
      cases j using Fin.addCases <;> simp [vx, hx, F.row]
    have e (y : E) : monomial x y * (F.stat d y - c)^(m+1) =
        (∑ i, F.w i * (monomial (vx i) y * (F.stat d y - c)^m)) -
          c * (monomial x y * (F.stat d y - c)^m) := by
      rw [pow_succ, ← mul_assoc, mul_sub, mul_comm _ c]
      congr 1
      rw [stat, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have vy : monomial (vx i) y = monomial x y * ⟪F.v i,y⟫^d := by
        rw [monomial, Fin.prod_univ_add]
        simp [vx, monomial]
      rw [vy]
      ring
    simp only [e]
    refine ((near_sum (fun i => (ih (by omega) _ (h i)).scale _ (F.nonneg i))).sub
      ((ih (by omega) _ hx).scale c hc.1)).mono ?_
    rw [pow_succ', mul_assoc, ← Finset.sum_mul, ← add_mul]
    have := tw.nonneg
    exact mul_le_mul_of_nonneg_right (by linarith [F.mass,hc.2]) (by positivity)

theorem transfer [DecidableEq J] {M : Matrix J J ℝ} (hM : Contractive M)
    (hN : 0 < N) (d k : ℕ) (hd : d*(2*k) ≤ D)
    (hc : F.mean M d ∈ Icc (0:ℝ) 64)
    (tw : Twin μ T (multivariateGaussian 0 M) D (1 / N^k)) :
    Integrable (fun x => (F.stat d (T x) - F.mean M d)^(2*k)) μ ∧
    (∫ x, (F.stat d (T x) - F.mean M d)^(2*k) ∂μ) ≤
      (70^(2*k) + fluct d k) / N^k := by
  have h := F.twin_step tw d hc (2*k) (n := 0) (by omega) 0 (fun i => Fin.elim0 i)
  simp [monomial] at h
  refine ⟨h.left, (sub_le_iff_le_add.mp ((le_abs_self _).trans h.bound)).trans ?_⟩
  refine (add_le_add le_rfl (F.concentration hM hN d k)).trans ?_
  exact le_of_eq (by ring)

end Frame

def TwinLaw (P : Profile) (X : I → Voice) (A : ℝ) (D k : ℕ) (q : Pitch) (t H : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], (Fintype.card J:ℝ) ≤ 4*q.L →
    ∀ (a : J → I → ℂ) (u : J → ℝ), (∀ j i, ‖a j i‖ ≤ A) → (∀ j, u j ∈ q.range) →
    ∀N ∈ Ioc (0:ℝ) q.L,
      Twin (ordinates t H) (full P X a q u)
        (multivariateGaussian 0 (S P X a q u)) D (1/N^k)

private lemma row_small {L : ℝ} (hL : 1 ≤ L) (h : (Fintype.card J:ℝ) ≤ 4*L)
    (v : E) (hv : ‖v‖^2 ≤ 2) : ∑ j, |v j| ≤ 6*L := by
  refine (Finset.sum_le_sum (g := fun j => v j ^ 2 + 1) fun j _ => ?_).trans ?_
  · rw [← sq_abs]
    nlinarith [sq_nonneg (|v j| - 1/2)]
  · rw [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
    simp
    linarith

theorem monomial_int {n : ℕ} (x : Fin n → E) (G : Measure E) [IsGaussian G] :
    Integrable (monomial x) G :=
  (allLp_prod (fun i => allLp_inner (x i)) _).integrable

theorem twin_law {P : Profile} {X : I → Voice} (h : Mixed P X) (A : ℝ) (D k : ℕ) :
    ∀ᶠ L in atTop, ∀ q : Pitch, q.L = L → q.Valid →
      ∀ t H : ℝ, Real.exp (5*D*q.L) ≤ H → TwinLaw P X A D k q t H := by
  obtain ⟨c,C,hc,hC,m⟩ := h D A
  have tend := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D+k : ℕ):ℝ) _ hc).const_mul
    (C * 6^D)
  rw [mul_zero] at tend
  filter_upwards [eventually_ge_atTop 1, tend.eventually (ge_mem_nhds zero_lt_one)]
    with L hL h q rfl hq t H hH J _ _ hJ a u ha hu N hN
  have := hN.1
  refine ⟨by positivity, fun {n} hn x hx => ⟨?_, monomial_int .., ?_⟩⟩
  · have := full_continuous P X a hq hu
    exact int_ord (by unfold monomial; fun_prop)
  · have hR : 1 ≤ 6*q.L := by linarith
    refine (m q hq t H hH J a ha u hu n hn _ hR x
      (fun i => row_small hL hJ _ (hx i))).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ C * (6*q.L)^D * Real.exp (-c*q.L) * q.L^k := by gcongr; exact hN.2
      _ ≤ 1 := le_trans (le_of_eq (by rw [Real.rpow_natCast, mul_pow]; ring)) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
