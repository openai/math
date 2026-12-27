module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Needle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Reeving

/-!
# Ray limits and radial sum test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar Gantry

open UpperHalfPlane
variable {θ : ℝ}

theorem ray_im (θ r) : (ray θ r).im = r * Real.sin θ := by simp [ray]

theorem ray_eq (h : θ ∈ Set.Ioo 0 π) {r : ℝ} (hr : 0 < r) :
    (ofComplex (ray θ r) : ℂ) = ray θ r := by
  rw [ofComplex_apply_of_im_pos (by
    rw [ray_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h.1 h.2))]

theorem ray_high (h : θ ∈ Set.Ioo 0 π) :
    Tendsto (fun r => ofComplex (ray θ r)) atTop (cuspFilter ∞) := by
  rw [cuspFilter_infty, atImInfty, tendsto_comap_iff]
  refine (tendsto_id.atTop_mul_const (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change r * Real.sin θ = (ofComplex (ray θ r) : ℂ).im
  rw [ray_eq h hr, ray_im]

theorem ray_low (h : θ ∈ Set.Ioo 0 π) :
    Tendsto (fun r => ofComplex (ray θ r)) (𝓝[>] 0) (cuspFilter (0 : ℚ)) := by
  have h' : π - θ ∈ Set.Ioo 0 π := ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩
  rw [← GQ.rot_infty]
  refine ((tendsto_cuspFilter ..).comp ((ray_high h').comp tendsto_inv_nhdsGT_zero)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  ext
  rw [Function.comp_apply, Function.comp_apply, GQ.moeb, ray_eq h hr, ray_eq h' (inv_pos.mpr hr)]
  simp [ray, sub_mul, Complex.exp_sub]
  simp [div_eq_mul_inv, mul_comm]

lemma back_real (A : Mat ℤ) (hA : 0 < A.det) (z : ℍ) :
    (((back A).real • z : ℍ) : ℂ) = mz A.adjugate z := by
  simp [GQ.moeb, mat_back hA, mz, md]

open scoped Common.Analytic

variable {E : EC ℚ} {t : Style} {D D' : ℕ}

namespace Pin
variable (c : Pin E) (b : Band E.conductor t.level D)

/-- Along the vertical. -/
theorem vertical [NeZero D] :
    ∃ x : E.cofShape → ℤ,
      Tendsto (fun r : ℝ => (c.swan t b).run 1 (Complex.I * r)) (𝓝[>] 0) (𝓝 (E.perZ x)) ∧
      Tendsto (fun r : ℝ => (c.swan t b).run 1 (Complex.I * r))
        atTop (𝓝 (E.perZ (x + c.tipVec t 1 1))) := by
  let Y : Label D := t.dress 1
  let z u := E.bob (shaft t.level (b.pick Y) • u)
  obtain ⟨x, hx⟩ : ∃ x, E.perZ x = c.purl (z (0 : ℚ)) :=
    E.exists_perZ _ (c.exp_purl here _)
  have high : E.perZ (x + c.tipVec t 1 1) = c.purl (z ∞) := by
    have d := b.plate_value c t 1 1
    rw [plate_one, Pinch.n_one] at d
    rw [map_add, hx, ←d, ← map_add]
    change c.purl (_ + (z ∞ - z (0 : ℚ))) = _
    congr 1
    abel
  have cusp (u) : Tendsto (fun w : ℍ => c.run b Y w) (cuspFilter u) (𝓝 (c.purl (z u))) :=
    (c.purl.continuous_of_finiteDimensional.tendsto _).comp (Pin.cusp_spool b Y u)
  have h : π / 2 ∈ Set.Ioo 0 π := by constructor <;> linarith [Real.pi_pos]
  have eq : (fun w : ℍ => c.run b Y w) ∘ (fun r => ofComplex (ray (π / 2) r)) =
      fun r : ℝ => (c.swan t b).run 1 (Complex.I * r) := by
    funext r
    have e : ray (π / 2) r = Complex.I * r := by simp [ray]; ring
    rw [Function.comp_apply, e, run, spool, ofComplex_apply]
    rfl
  refine ⟨x, ?_⟩
  rw [high, hx, ←eq]
  exact ⟨(cusp _).comp (ray_low h), (cusp _).comp (ray_high h)⟩

end Pin

def route : Leg := (.port (0 : ℚ), .port ∞)

namespace Comb
variable (c : Comb E) (i : Bool) (t : Style) (b : Band E.conductor t.level D)

/-- Either primitive (K0 or its conjugate). -/
def fan (Y : Label D) (z : ℂ) := c.echo i (Pin.spool b (t.dress Y) z)

def leap (A : Mat ℤ) (Y : Label D) :=
  c.echo i (b.stride (t.dress Y) (back A • route))

theorem leap_up (p : D ∣ D') (A) (Y : Label D') :
    c.leap i t (b.up p) A Y = c.leap i t b A (redLabel p Y) := by
  have e : redLabel p (t.dress Y) = t.dress (redLabel p Y) := by
    simp [Style.dress, tagger, redLabel_incl_red]
  change c.echo i ((b.up p).hop _ _ _) = _
  rw [b.hop_up p, e]
  rfl

theorem leap_jump (h : θ ∈ Set.Ioo 0 π) (A : Mat ℤ) (hA : 0 < A.det)
    (Y : Label D) :
    Jump (fun r => c.fan i t b Y (mz A.adjugate (ray θ r)))
      (c.leap i t b A Y) := by
  let z (u : OnePoint ℚ) :=
    E.bob (shaft t.level (b.pick (t.dress Y)) • (back A • u))
  have tail (l : Filter ℝ) (u) (pos : ∀ᶠ r in l, 0 < r)
      (d : Tendsto (fun r => ofComplex (ray θ r)) l (cuspFilter u)) :
      Tendsto (fun r => c.fan i t b Y (mz A.adjugate (ray θ r))) l (𝓝 (c.echo i (z u))) := by
    unfold fan
    refine ((c.echo i).continuous_of_finiteDimensional.tendsto _).comp ?_
    refine ((Pin.cusp_spool b (t.dress Y) _).comp
      ((tendsto_cuspFilter (back A) u).comp d)).congr' ?_
    filter_upwards [pos] with r hr
    simp only [Function.comp_apply, back_real _ hA, ray_eq h hr]
  refine ⟨_, tail _ _ self_mem_nhdsWithin (ray_low h), ?_⟩
  change Tendsto _ _ (𝓝 (_ + c.echo i (z ∞ - z (0 : ℚ))))
  rw [map_sub, add_sub_cancel]
  exact tail _ _ (eventually_gt_atTop _) (ray_high h)

/-- Finite pairing with table. -/
def beam [NeZero D] (d : ℕ) (C : ChartTable D) :=
  panes d (fun A => ∑ Y, fleck C Y A * c.leap i t b A Y)

theorem swell [NeZero D'] (p : D ∣ D') {C : ChartTable D'} {a : ℕ → ℂ}
    {d : ℕ} (hd : 0 < d)
    (h : c.beam i t (b.up p) d C = a d) :
    Swell C (fun Y => c.fan i t b (redLabel p Y)) a d := by
  right
  refine ⟨Fork.Index d, inferInstance, _, Fork.covers hd, fun θ hθ => ?_⟩
  rw [← h, beam, panes_index]
  refine Jump.sum (fun j => Jump.sum (fun Y => Jump.const_mul ?_ _))
  rw [leap_up]
  exact c.leap_jump _ _ _ hθ _ (by rw [(Fork.rep d j).property]; omega) _

end Comb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
