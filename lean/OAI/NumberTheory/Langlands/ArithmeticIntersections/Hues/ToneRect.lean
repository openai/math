module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Satin
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Uniform variation modulo rectangles.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands Langlands

open Langlands.BLine Langlands.Study Filter Set Topology
open Langlands.Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}


/-- Test uniformity against close pairs. -/
def glint (V : Set (BLine K)) : Filter (K × K) :=
  uniformity K ⊓ 𝓟 ((pt ⁻¹' V) ×ˢ (pt ⁻¹' V))

theorem glint_mem (V : Set (BLine K)) :
    ∀ᶠ z in glint V, pt z.1 ∈ V ∧ pt z.2 ∈ V :=
  le_principal_iff.mp inf_le_right


private theorem ball_dvd (x y : unitBall K) (hx : 0 < ‖(x : K)‖) :
    x ∣ y ↔ ‖(y : K)‖ ≤ ‖(x : K)‖ := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right hx.le a.property
  · intro h
    refine ⟨⟨(y : K) / x, ?_⟩,Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hx)).symm⟩
    rwa [mem_unitBall, norm_div, div_le_one hx]

theorem EvenTone.coeff {w : K → A}
    (e : EvenTone S V) (h : S.WRegOn V w)
    (r : unitBall K) (hr : 0 < ‖(r : K)‖) (i : ℕ) :
    ∀ᶠ z in glint V, r ∣ (w z.1 - w z.2).coeff i := by
  have close (j : ℕ) : ∀ᶠ z in glint V,
      dist ((w z.1).coeff j : K) ((w z.2).coeff j : K) < ‖(r : K)‖ :=
    e (h j) (Metric.dist_mem_uniformity hr)
  filter_upwards [eventually_all.mpr (fun j : Fin (i+1) => close j)] with z hz
  let q := WittVector.map (p := p) (Ideal.Quotient.mk (Ideal.span {r}))
  have eqn : q (w z.1 - w z.2) ∈ RingHom.ker (WittVector.truncate (i+1)) := by
    rw [map_sub, RingHom.mem_ker, map_sub, sub_eq_zero]
    ext j
    unfold q
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      WittVector.map_coeff, Ideal.Quotient.eq, Ideal.mem_span_singleton, ball_dvd _ _ hr]
    specialize hz j
    rw [dist_eq_norm_sub] at hz
    exact hz.le
  have hl := (WittVector.mem_ker_truncate _ _).mp eqn i (Nat.lt_succ_self _)
  unfold q at hl
  rwa [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hl

theorem EvenTone.digit {w : K → A}
    (e : EvenTone S V) (h : S.WRegOn V w)
    (d : ℚ) (i : ℕ) :
    ∀ᶠ z in glint V,
      boxBracket p d ∣ WittVector.teichmuller p ((w z.1 - w z.2).digit i) := by
  let x := boxTilt p d
  have hx : 0 < ‖(x : K)‖ := by
    rw [show (x : K) = Tilt.scale p (max d 0) from rfl, Tilt.norm_scale]
    exact pRad_pos p _
  have hr : 0 < ‖((x ^ (p ^ i) : unitBall K) : K)‖ := by
    rw [Subring.coe_pow, norm_pow]
    exact pow_pos hx _
  filter_upwards [e.coeff h _ hr i] with z hz
  rw [boxBracket_eq]
  apply map_dvd
  rw [ball_dvd _ _ hx]
  rw [← WittVector.digit_pow, ball_dvd _ _ hr, Subring.coe_pow, Subring.coe_pow,
    norm_pow, norm_pow] at hz
  exact le_of_pow_le_pow_left₀ (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero) hx.le hz

-- As in Study.StudyWittRect, now uniform.
theorem EvenTone.rect {w : K → A}
    (e : EvenTone S V) (h : S.WRegOn V w)
    (n : ℕ) (d : ℚ) :
    ∀ᶠ z in glint V, w z.1 - w z.2 ∈ boxRect p n d := by
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr
    (fun i _ => e.digit h d i)] with z hz
  have h := (w z.1 - w z.2).dvd_sub_sum n
  rw [boxRect, boxPair]
  have key {I : Ideal A} {x y : A} (h : x - y ∈ I) (hy : y ∈ I) : x ∈ I := by
    simpa using add_mem h hy
  exact key
    (Ideal.mem_of_dvd _ h (Ideal.subset_span (Set.mem_insert ..)))
    (sum_mem (fun i hi => Ideal.mul_mem_right _ _
      (Ideal.mem_of_dvd _ (hz i hi) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))))

theorem EvenTone.rect_m {M : Type} [AddCommGroup M] [Module A M] {w : K → M}
    (e : EvenTone S V) (h : S.MRegOn V w)
    (n : ℕ) (d : ℚ) :
    ∀ᶠ z in glint V, w z.1 - w z.2 ∈ boxRect p n d • (⊤ : Submodule A M) := by
  induction h with
  | atom hw m =>
    filter_upwards [e.rect hw n d] with z hz
    rw [← sub_smul]
    exact Submodule.smul_mem_smul hz trivial
  | add _ _ i j =>
    filter_upwards [i,j] with z h h'
    rw [add_sub_add_comm]
    exact add_mem h h'
  | congr _ he i =>
    filter_upwards [i, glint_mem V] with z hz hv
    have h1 := he _ hv.1
    have h2 := he _ hv.2
    rw [cn_pt] at h1 h2
    rwa [← h1.self_of_nhds, ← h2.self_of_nhds]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
