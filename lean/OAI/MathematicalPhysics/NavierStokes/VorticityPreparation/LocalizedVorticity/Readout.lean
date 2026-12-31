module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
public import OAI.Analysis.Calculus.JetBounds.HolderOperator
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Complex.MeanValue
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.HolderComposition

/-!
# Reading ports; fees, jets and Hölder bounds
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector

/-! ## Extracting in holomorphic and real tests -/

section

open Metric

variable {f : VF} {R : ℝ}

theorem IsPacket.supp_closed (hf : IsPacket R f) {x} (hx : R ≤ ‖x‖) : f x = 0 := by
  have h : (closedBall (0 : R3) R)ᶜ ⊆ {x | f x = 0} :=
    fun _ hy => hf.supp (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hy))
  refine closure_minimal h (isClosed_eq hf.cont continuous_const) ?_
  rw [closure_compl, interior_closedBall']
  exact mt mem_ball_zero_iff.mp hx.not_gt

namespace Port

variable (d : Port)

open SDK

theorem test_extract (hR : 0 < R) {m} {f : ℂ → VF} {A}
    (hc : ∀ z ∈ disk, Continuous (f z))
    (hb : ∀ z ∈ disk, SupLe (f z) A) (ht : TestVF m f) :
    TestVF m (fun z => d.extract R (f z)) := by
  cases m
  · exact TestVF.hol_iff.mpr
      (d.hol_extract hR isOpen_ball hc hb (TestVF.hol_iff.mp ht))
  · exact TestVF.real_iff.mpr fun z hz =>
      d.real_extract_of (TestVF.real_iff.mp ht z hz)

end Port

end

/-! ## Jet bounds for a board load

Packing costs the cell-scale factor to the power k.
The currency `c.tax k` more than covers that.
-/

section

open scoped Finance

variable {ι : Type} {A : Board ι} {c : Caps} [c.Funds] {k : ℕ} {D W : ℝ}

namespace Board.Loose

variable (l : A.Loose c)
include l

theorem isPacket_jets (hk : k ≤ c.depth) (i) {f} (hf : IsPacket (A.rad i) f) (hj : Jets k D f) :
    Jets k (c.tax k ^ (1e-9 : ℝ) * D) ((A.port i).packet c.toRoom f) := by
  have hs : JetBoundOn k 1 ((A.port i).h * 1) ((A.port i).packet c.toRoom f) Set.univ D :=
    (l.fits i).pack_jet hf.supp hj
  exact c.quote hk (by pay [l.h i]) (hs.mono le_rfl (by norm_num) le_rfl)

variable [Finite ι] {x : ι → VF}

theorem load_jets {α : ι → ℂ} (hk : k ≤ c.depth)
    (hx : A.Has x) (hD : 0 ≤ D) (hj : ∀ i, Jets k D (x i))
    (hα : ∀ i, ‖α i‖ * A.fee i ≤ W) (hW : 0 ≤ W) :
    Jets k (c.tax k ^ (1e-6 : ℝ) * W * D) (A.load c α x) := by
  let := Fintype.ofFinite ι
  rw [load_eq, Finset.sum_fn]
  refine (JetBoundOn.sum (B := fun _ => W * (c.tax k ^ (1e-9 : ℝ) * D)) ?_).weaken ?_
  · intro i _
    refine ((l.isPacket_jets hk i (hx i) (hj i)).const_smul (α i * (A.fee i : ℂ))).weaken ?_
    rw [norm_mul, Complex.norm_of_nonneg (l.fee_pos i).le]
    exact mul_le_mul_of_nonneg_right (hα i) (by pay [hD])
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    pay [l.card, hW, hD]

theorem weight_jets (hk : k ≤ c.depth) (hx : A.Has x) (hD : 0 ≤ D)
    (hj : ∀ i, Jets k D (x i)) :
    Jets k (c.tax k ^ (1e-5 : ℝ) * D) (A.weight c x) :=
  (l.load_jets (α := 1) hk hx hD hj (W := c.V)
    (fun i => by simpa using (l.fee i).2) (by pay [])).weaken (by pay [hD])

end Board.Loose

end

/-! ## Board extraction

`extract K` uses radius factor K. Outputs have support radius
enlarged by K. Reading a load of the separated board is then exact
on profiles at half those radii, up to the mark factor.
-/

section

theorem SupLe.rsmul {f : VF} {D : ℝ} (hf : SupLe f D) (a : ℝ) :
    SupLe (a • f) (|a| * D) := fun x => by
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg a)

theorem IsPacket.rsmul {f : VF} {R : ℝ} (hf : IsPacket R f) (a : ℝ) :
    IsPacket R (a • f) := by
  rw [← Complex.coe_smul]
  exact hf.smul _

namespace Board

open SDK
open scoped Finance

variable {ι : Type} {A : Board ι} {c : Caps} {K : ℝ} {x : ι → VF} {f g : VF}

theorem extract_eq (A : Board ι) (K : ℝ) (f i) :
    A.extract K f i =
      ((A.fee i)⁻¹ : ℝ) • (A.port i).extract (K * A.rad i) f :=
  rfl

namespace Loose

variable (l : A.Loose c)
include l

section

-- Keep a syntactic radius K * A.rad i to facilitate defeq through trim.
theorem radius {K} (hK : 0 < K) (i) : 0 < K * A.rad i := mul_pos hK (l.rad i).1

variable (hK : 0 < K)
include hK

theorem has_extract (hf : Sol f) : (A.grow K).Has (A.extract K f) := by
  intro i
  rw [extract_eq]
  exact ((A.port i).extract_isPacket (l.radius hK i) hf).rsmul ((A.fee i)⁻¹)

theorem test_extract {m} {f : ℂ → VF} {D}
    (hc : ∀ z ∈ disk, Continuous (f z))
    (hb : ∀ z ∈ disk, SupLe (f z) D) (ht : TestVF m f) (i) :
    TestVF m (fun z => A.extract K (f z) i) := by
  simp_rw [extract_eq]
  exact ((A.port i).test_extract (l.radius hK i) hc hb ht).rsmul ((A.fee i)⁻¹)

theorem extract_add (hf : Continuous f) (hg : Continuous g) (i) :
    A.extract K (f + g) i = A.extract K f i + A.extract K g i := by
  rw [extract_eq, extract_eq, extract_eq,
    Port.extract_add _ (l.radius hK i) hf hg, smul_add]

theorem extract_smul (hf : Continuous f) (z : ℂ) (i) :
    A.extract K (z • f) i = z • A.extract K f i := by
  rw [extract_eq, extract_eq, Port.extract_smul _ (l.radius hK i) hf, smul_comm]

end

variable [c.Funds] [Finite ι]

theorem load_point (ha : A.Apart) (hx : A.Has x) (α) (i)
    {z : R3} (hz : ‖z‖ ≤ 20 * A.rad i) :
    A.load c α x ((A.port i).center + (A.port i).h • z) =
      (α i * (A.fee i : ℂ)) • x i z := by
  let := Fintype.ofFinite ι
  rw [load_eq, Finset.sum_apply, Finset.sum_eq_single i _ (by simp)]
  · have hxi := (hx i).supp.mono
      (le_mul_of_one_le_left (l.rad i).1.le (by norm_num : (1 : ℝ) ≤ 20))
    exact congrArg ((α i * (A.fee i : ℂ)) • ·) ((l.fits_wide i).pack_point hxi hz)
  · intro j _ hne
    let y := (A.port i).center + (A.port i).h • z
    have hd : dist y (A.port i).center ≤ 20 * A.rad i * (A.port i).h := by
      unfold y
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (l.h_pos i).le]
      exact (mul_le_mul_of_nonneg_left hz (l.h_pos i).le).trans_eq (mul_comm _ _)
    have far : (A.port j).h * A.rad j < dist y (A.port j).center := by
      have b : (A.port j).h * A.rad j ≤ 20 * A.rad j * (A.port j).h := by
        rw [mul_comm (A.port j).h]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (l.rad j).1.le (by norm_num)) (l.h_pos j).le
      by_contra! h
      exact (ha i j hne.symm).not_ge ((dist_triangle _ y _).trans
        (add_le_add ((dist_comm _ y).trans_le hd) (h.trans b)))
    have h0 : (A.port j).packet c.toRoom (x j) y = 0 :=
      (l.fits j).pack_eq_zero_box (hx j).supp ((l.fits_wide i).point_mem hz) far
    rw [Pi.smul_apply, h0, smul_zero]

theorem load_outside (hx : A.Has x) (α)
    {z : R3} (hz : z ∈ perBox c.L)
    (hf : ∀ i, A.rad i * (A.port i).h < dist z (A.port i).center) :
    A.load c α x z = 0 := by
  let := Fintype.ofFinite ι
  rw [load_eq, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h0 : (A.port i).packet c.toRoom (x i) z = 0 :=
    (l.fits i).pack_eq_zero_box (hx i).supp hz ((mul_comm _ _).trans_lt (hf i))
  rw [Pi.smul_apply, h0, smul_zero]

theorem extract_near (ha : A.Apart) (hK : 0 < K) (hK' : K ≤ 2)
    (hx : (A.grow (K / 2)).Has x) (hf : Continuous f)
    {α D} (hd : SupLe (f - A.load c α x) D) (i) :
    SupLe (A.extract K f i - α i • x i) ((A.fee i)⁻¹ * (extractCost * D)) := by
  have hx' : A.Has x := fun j => (hx j).mono (show K / 2 * A.rad j ≤ A.rad j by
    pay [hK', l.rad j])
  have near := (A.port i).sup_extract_sub (A := D) (g := (α i * (A.fee i : ℂ)) • x i)
    (l.radius hK i) hf (fun z hz => by
      rw [Pi.smul_apply, ← l.load_point ha hx' α i (hz.trans (by pay [hK', l.rad i]))]
      exact hd _)
    (fun z hz => by
      rw [show K * A.rad i / 2 = K / 2 * A.rad i by ring] at hz
      rw [Pi.smul_apply, (hx i).supp_closed hz, smul_zero, norm_zero]
      exact hd.nonneg)
  have h := near.rsmul (A.fee i)⁻¹
  have p := l.fee_pos i
  rw [smul_sub, mul_comm (α i), mul_smul, Complex.coe_smul, inv_smul_smul₀ p.ne',
    abs_of_pos (inv_pos.mpr p)] at h
  rw [extract_eq]
  exact h

theorem extract_near_two (ha : A.Apart) (hx : A.Has x) (hf : Continuous f)
    {α D} (hd : SupLe (f - A.load c α x) D) (i) :
    SupLe (A.extract 2 f i - α i • x i) ((A.fee i)⁻¹ * (extractCost * D)) :=
  l.extract_near ha (by norm_num) le_rfl
    (by rw [div_self (by norm_num), grow_one]; exact hx) hf hd i

end Loose
end Board

end

/-!
## Hölder cost of extraction

There is no loss of exponent to trim. The reason is simple real
interpolation: characterize the regularity by a suitable tradeoff
between error at order k and price at order k+1.
-/

section

open Filter

/-- High order extraction estimate. Input need only be controlled
on the scale of the port. -/
def CutJet (k : ℕ) (D : ℝ) : Prop :=
  ∀ ⦃d : Port⦄ ⦃R f A⦄, 0 < d.h → 1 ≤ R → JetBoundOn k 2 d.h f univ A →
    Jets k (D * A) (d.extract R f)

def CutSilk (k : ℕ) (D : ℝ) : Prop :=
  ∀ ⦃θ⦄ ⦃d : Port⦄ ⦃R f A⦄, θ ∈ Ioc (0 : ℝ) 1 → d.h ∈ Ioc (0 : ℝ) 1 → 1 ≤ R →
    Silky k θ A f → Silky k θ (D * A) (d.extract R f)

structure Caps.Scissors (c : Caps) : Prop where
  extract_zoom {k} : k ≤ c.depth → CutJet k (c.N ^ (0.000001 : ℝ))
  silk {k} : k ≤ c.depth → CutSilk k (c.N ^ (0.000001 : ℝ))

private theorem CutJet.ordinary {k D} (h : CutJet k D) {d : Port} {R}
    (hh : d.h ∈ Ioc (0 : ℝ) 1) (hR : 1 ≤ R) (f A) (hf : Jets k A f) :
    Jets k (D * A) (d.extract R f) :=
  h hh.1 hR (hf.mono le_rfl (by norm_num) hh.2)

theorem Caps.Scissors.extract {c : Caps} (h : c.Scissors)
    {k} {d : Port} {R f A} (hk : k ≤ c.depth) (hh : d.h ∈ Ioc (0 : ℝ) 1) (hR : 1 ≤ R) :
    Jets k A f → Jets k (c.N ^ (0.000001 : ℝ) * A) (d.extract R f) :=
  (h.extract_zoom hk).ordinary hh hR f A

private theorem cutJet (k : ℕ) : ∀ᶠ D in atTop, CutJet k D := by
  have hb := Bog.one_le_totalCost
  let r := (1 / 2) / Bog.totalCost
  have hp : 0 < r := by unfold r; positivity
  have hr : r ≤ 1 := (div_le_one (by positivity)).mpr ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hb)
  have hl : r ≤ (k + 1 : ℝ) := hr.trans (le_add_of_nonneg_left (by positivity))
  filter_upwards [eventually_ge_atTop (((k + 1 : ℝ) / r) ^ k * (4 * Bog.totalCost))] with D le
  intro d R f A hh hR hf
  have := d.extract_jet hh (by positivity : 0 < R) le_rfl hp.le (by unfold r; gcongr)
    (hf.shrink (mul_le_of_le_one_right hh.le hr))
  have := (this.lower 1).scale ((one_le_div hp).mpr hl)
  rw [div_mul_div_cancel₀ hp.ne', div_self (by positivity), ← mul_assoc] at this
  exact this.weaken (mul_le_mul_of_nonneg_right le (hf.nonneg univ_nonempty))

private theorem cutSilk (k : ℕ) : ∀ᶠ D in atTop, CutSilk k D := by
  obtain ⟨D, lo, hi⟩ := ((cutJet k).and (cutJet (k + 1))).exists
  let C := holderOperatorCost R3 k
  filter_upwards [eventually_ge_atTop (C * (D * C))] with K le
  intro θ d R f A hθ hh hR hf
  have := HolderJetOn.operator _ (lo.ordinary hh hR) (hi.ordinary hh hR)
    (fun _ _ => Port.extract_sub _ (by positivity)) hf ⟨hθ.1.le, hθ.2⟩
  rw [← mul_assoc] at this
  exact this.weaken (mul_le_mul_of_nonneg_right le (hf.nonneg univ_nonempty))

theorem forCaps_scissors : ForCaps Caps.Scissors := by
  intro _ c h
  obtain ⟨n, hn⟩ := h.depth
  have hn' : ∀ᶠ D in atTop, ∀ k ∈ Iic n, CutJet k D ∧ CutSilk k D :=
    (eventually_all_finite (finite_Iic _)).mpr fun _ _ => (cutJet _).and (cutSilk _)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.000001)).comp h.grows_N.tendsto
  filter_upwards [ht.eventually hn', hn] with i hi hi'
  exact ⟨fun hk => (hi _ (hk.trans hi'.le)).1, fun hk => (hi _ (hk.trans hi'.le)).2⟩

end

/-!
## Charging regularity from a circle

In a holomorphic family of fields we can inherit a Silky price by
circle averaging. The intended application is to a removable small
denominator: vary a palette mark into a region of visibility, to
price a **passive** signal despite its physical vorticity presently
being tiny or zero.
-/

namespace SDK

open _root_.MeasureTheory Filter Metric
open scoped Real

theorem TestVF.silky {f k θ A} (hf : TestVF .hol f)
    (h : ∀ z, ‖z‖ = 1 / 2 → Silky k θ A (f z)) :
    Silky k θ A (f 0) := by
  let g (t : ℝ) := f (circleMap 0 (1 / 2) t)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2 * π))
  have hp : 0 < 2 * π := by positivity
  have hc : closedBall (0 : ℂ) |1 / 2| ⊆ disk :=
    closedBall_subset_ball (by norm_num)
  have hfun := TestVF.hol_iff.mp hf
  have heq : (fun x => (2 * π)⁻¹ • ∫ t, g t x ∂μ) = f 0 := by
    funext x
    have := ((hfun x).diffContOnCl_ball hc).circleAverage
    rwa [Real.circleAverage, intervalIntegral.integral_of_le hp.le] at this
  have hg : ∀ᵐ t ∂μ, Silky k θ A (g t) :=
    Eventually.of_forall fun _ => h _ (by rw [norm_circleMap_zero]; norm_num)
  have hA : Integrable (fun _ => A) μ := integrable_const _
  have hs : SmoothIntegrand k g μ univ :=
    smoothIntegrand_of_jetNorm_fd isOpen_univ zero_lt_one hA (hg.mono fun _ a => a.jetOn)
      fun x _ => ((hfun x).continuousOn.comp_continuous
        (continuous_circleMap ..)
        (fun t => hc (by rw [mem_closedBall, dist_zero_right,
          norm_circleMap_zero]))).aestronglyMeasurable
  have := (HolderJetOn.integral
    (fun _ => SmoothIntegrand.integralJetAt hs) hA hg).const_smul (2 * π)⁻¹
  rwa [heq, setIntegral_const, Real.volume_real_Ioc_of_le hp.le, sub_zero,
    smul_eq_mul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel_left₀ hp.ne'] at this

end SDK

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
