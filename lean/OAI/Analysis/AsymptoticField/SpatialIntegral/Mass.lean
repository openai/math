module

import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.Basic

/-!
# Integral comparison using local volume lower bounds

A way to compare against an integral on a parameter domain when we have,
pointwise, some (not necessarily uniquely determined) preimage under a
Lipschitz parametrization. No injectivity or nonsingularity needed.

Here we assume an internal-compact base (`KSet`) of parameter measure,
with local volume lower bound (e.g. product of intervals). Dimension
matching the physical one; this makes the estimate scale-free.

-/

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SpatialIntegral
open Set Filter
open scoped FastCol Topology

private theorem lower_intervalIntegral [Scale] {a b x : 𝓡} {f : 𝓡 → 𝓡} {r A : ℝ}
    (hab : a ≤ b) (hr : 0 < r) (h : r ≤ ‖b - a‖) (hx : x ∈ Icc a b)
    (hf : NearlyInternalOn f (Icc a b)) (hn : ∀ y ∈ Icc a b, 0 ≤ f y)
    (ha : ∀ y ∈ Icc a b, dist y x < r → A ≤ ‖f y‖) :
    A * r ≤ ‖intervalIntegral a b f‖ := by
  rw [mul_comm]
  apply le_of_tendsto ((show Tendsto id (𝓝[<] r) (𝓝 r) from nhdsWithin_le_nhds).mul_const A)
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  obtain ⟨z, hz, ez⟩ := exists_col_pos hs.1
  let p := min x (b - z)
  have px : p ≤ x := min_le_left ..
  have xp : x ≤ p + z := sub_le_iff_le_add.mp
    (le_min (sub_le_self _ hz.le) (sub_le_sub_right hx.2 _))
  have pa : a ≤ p := le_min hx.1 (le_sub_comm.mp (le_of_not_gt fun e =>
    (ez.trans_lt hs.2).not_ge (h.trans (norm_mono (sub_nonneg.mpr hab) e.le))))
  have pb : p + z ≤ b := le_sub_iff_add_le.mp (min_le_right ..)
  have eq : ‖p + z - p‖ = s := by simpa
  refine eq ▸ hf.norm_intervalIntegral_rect hn pa (px.trans xp) pb (fun y hy =>
    ha y (Icc_subset_Icc pa pb hy) ?_)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (col_span ((uIcc_subset_Icc ⟨px, xp⟩ hy).trans Icc_subset_uIcc))
    (eq.trans_lt hs.2)

namespace CMeasure

variable [Scale] {d : ℕ} {X : Type} {X₀ : ℕ → Type} [Model X X₀]

section Lower

variable [PseudoMetricSpace X]

/-- Sharp volume lower bound around each base point. -/
def LocalLower (μ : CMeasure X) (d : ℕ) (R : ℝ) : Prop :=
  ∀ {r : ℝ}, 0 < r → r ≤ R → ∀ {x : X}, x ∈ μ.base → ∀ {f : X → 𝓡},
    NearlyInternalOn f μ.base → (∀ y ∈ μ.base, 0 ≤ f y) → ∀ {A : ℝ},
    (∀ y ∈ μ.base, dist y x < r → A ≤ ‖f y‖) → A * r ^ d ≤ ‖μ.intR f‖

variable {R : ℝ}

theorem LocalLower.prod {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [PseudoMetricSpace Y]
    {μ : CMeasure X} {ν : CMeasure Y} {e}
    (hμ : LocalLower μ d R) (hν : LocalLower ν e R) :
    LocalLower (μ.prod ν) (d + e) R := by
  rintro r hr hR ⟨x, y⟩ ⟨hx, hy⟩ f hf hn A ha
  rw [pow_add, mul_comm (r ^ d), ← mul_assoc, CMeasure.intR_prod]
  refine hμ hr hR hx (ν.niOn hf) ?_ ?_
  · exact fun _ hx' => ν.intR_nonneg (hf.holdLeft hx') fun _ hy' => hn _ ⟨hx', hy'⟩
  · exact fun _ hx' h₁ => hν hr hR hy (hf.holdLeft hx')
      (fun _ hy' => hn _ ⟨hx', hy'⟩) fun _ hy' h₂ =>
        ha _ ⟨hx', hy'⟩ (by rw [Prod.dist_eq]; exact max_lt h₁ h₂)

theorem _root_.OAI.Analysis.AsymptoticField.SpatialIntegral.CIvl.localLower
    (I : CIvl) (hR : R ≤ ‖I.len‖) :
    LocalLower I.vol 1 R := by
  intro r hr hr' x hx f hf hn A ha
  rw [pow_one, I.intR_eq hf]
  exact lower_intervalIntegral I.le hr (hr'.trans hR) hx hf hn ha

end Lower

section Comparison

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {μ : CMeasure X} {p : X → AsymptoticVector d} {R A : ℝ} {f : X → 𝓡}
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
         [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {g : AsymptoticVector d → Y}

/-- Compare space integral against integral of nonnegative majorant on
a parameter domain using one preimage. -/
theorem norm_spaceIntegral_le_intR
    (hk : KSet μ.base) (hR : 0 < R) (hl : LocalLower μ d R)
    (hp : NearlyInternalOn p μ.base)
    (hd : ∀ x ∈ μ.base, ∀ x' ∈ μ.base, dist (p x) (p x') ≤ dist x x')
    (hf : NearlyInternalOn f μ.base) (hn : ∀ x ∈ μ.base, 0 ≤ f x)
    (hg : Spaceable g) (ha : 0 ≤ A)
    (h : ∀ y, g y ≠ 0 → ∃ x ∈ μ.base, p x = y ∧ ‖g y‖ ≤ A * ‖f x‖) :
    ‖spaceIntegral g‖ ≤ A * ‖μ.intR f‖ := by
  have lim : Tendsto (fun ε => A * (‖μ.intR f‖ + ‖μ.mass‖ * ε)) (𝓝[>] 0)
      (𝓝 (A * ‖μ.intR f‖)) := by
    have hε : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hε.const_mul ‖μ.mass‖).const_add ‖μ.intR f‖).const_mul A
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  -- Spread the slightly raised majorant out to physical radius r.
  obtain ⟨δ, hδ, hcont⟩ := hf.kuniform hk Subset.rfl he
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  obtain ⟨τ, hτ⟩ := exists_ballMask (0 : AsymptoticVector d) hr
  obtain ⟨z, hz, ez⟩ := exists_col_pos he
  let k y x := (f x + z) * τ (-p x + y)
  have kk : NearlyInternalOn (fun q => k q.1 q.2) (univ ×ˢ μ.base) :=
    (hf.liftRight.add (.const z)).mul (hτ.reg.ni.after (hp.liftRight.neg.add NearlyInternalOn.id.fst))
  have kn y x hx : 0 ≤ k y x := mul_nonneg (add_nonneg (hn x hx) hz.le) (hτ.nonneg _)
  have ks : UniformSupportOn (fun q => k q.2 q.1) μ.base := by
    have : IsUltrametricDist (AsymptoticVector d) := ModelVectorSpace.ultraDist
    obtain ⟨B, hB⟩ := (hk.image hp).isBounded.exists_norm_le
    refine ⟨max B r, fun x hx y hy => mul_eq_zero_of_right _ (hτ.vanishes ?_)⟩
    rw [add_comm, ← sub_eq_add_neg]
    exact lt_of_not_ge fun e => hy.not_ge
      (um_pass (le_max_of_le_right e) (le_max_of_le_left (hB _ ⟨x, hx, rfl⟩)))
  let G y := μ.intR (k y)
  have hr0 := pow_pos hr d
  have hA := div_nonneg ha hr0.le
  -- The preimage ball alone suffices for pointwise domination.
  have bound y : ‖g y‖ ≤ A / r ^ d * ‖G y‖ := by
    by_cases hy : g y = 0
    · simpa only [hy, norm_zero] using mul_nonneg hA (norm_nonneg (G y))
    obtain ⟨x, hx, rfl, hx'⟩ := h y hy
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine hx'.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr0).mpr
      (hl hr (min_le_left ..) hx (kk.holdLeft trivial) (kn _) ?_)) ha)
    intro w hw hwx
    have hdist : ‖-p w + p x‖ < r := by
      rw [add_comm, ← sub_eq_add_neg, ← dist_eq_norm, dist_comm]
      exact (hd w hw x hx).trans_lt hwx
    unfold k
    rw [hτ.one hdist, mul_one, norm_add_of_nonneg (hn w hw) hz.le, ez]
    have hi := hcont x hx w hw (lt_min_iff.mp hwx).2
    rw [dist_comm, dist_eq_norm] at hi
    exact um_pass (le_max_of_le_right hi.le) (le_max_left ..)
  have n y : 0 ≤ G y := μ.intR_nonneg (kk.holdLeft trivial) (kn y)
  refine (norm_spaceIntegral_le_norm_spaceIntegral hg
    (IsNIFunctional.spaceable μ.functional kk.swapPair ks) n hA bound).trans ?_

  -- Total mass via Fubini
  have zτ y (hy : r < ‖y‖) : τ y = 0 := hτ.vanishes hy
  have τg : Spaceable τ := ⟨hτ.reg.ni, _, zτ⟩
  have mass : spaceIntegral G = μ.intR (fun x => f x + z) * spaceIntegral τ := by
    unfold G
    rw [IsNIFunctional.comm_spaceIntegral μ.functional kk.swapPair ks, ← μ.intR_mul_const]
    refine μ.intR_congr fun x _ =>
      (spaceIntegral_smul (τg.translate (-p x)) (f x + z)).trans ?_
    rw [spaceIntegral_translate τg, smul_eq_mul]
  rw [mass, norm_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hr0).mpr
    (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))) ha
  · rw [μ.intR_add, μ.intR_const, ← ez, ← norm_mul]
    exact norm_add_le ..
  · simpa using norm_spaceIntegral_le τg.ni hr.le zτ hτ.cost

end Comparison

end CMeasure

section Cube

variable [Scale] {d : ℕ} {r : 𝓡} {s A : ℝ} {x : AsymptoticVector d} {f : AsymptoticVector d → 𝓡}

private theorem dist_cons (t u : 𝓡) (x y : AsymptoticVector d) :
    dist (Fin.cons t x : AsymptoticVector (d + 1)) (Fin.cons u y) = max (dist t u) (dist x y) := by
  simp only [dist_eq_norm, ← norm_ccons]
  congr 1
  ext i
  cases i using Fin.cases <;> rfl

theorem lower_cubeIntegral (hr : 0 ≤ r) (hs : 0 < s) (hs' : s ≤ ‖r‖)
    (hx : x ∈ ccube d r)
    (hf : NearlyInternalOn f (ccube d r)) (hn : ∀ y ∈ ccube d r, 0 ≤ f y)
    (ha : ∀ y ∈ ccube d r, dist y x < s → A ≤ ‖f y‖) :
    A * s ^ d ≤ ‖cubeIntegral r f‖ := by
  induction d with
  | zero =>
    have e : x = 0 := by ext i; exact Fin.elim0 i
    subst x
    simpa [cubeIntegral] using ha _ hx (by simpa)
  | succ d ih =>
    obtain ⟨t, x, rfl⟩ : ∃ (t : 𝓡) (z : AsymptoticVector d), x = Fin.cons t z :=
      ⟨_, _, (Fin.cons_self_tail x).symm⟩
    obtain ⟨ht, hx⟩ := cons_mem_ccube.mp hx
    have len : ‖r‖ ≤ ‖r - -r‖ := norm_mono hr (by simpa using le_add_of_nonneg_right (a := r) hr)
    rw [cubeIntegral, pow_succ, ← mul_assoc]
    have kn u (hu : u ∈ Icc (-r) r) y (hy : y ∈ ccube d r) : 0 ≤ f (Fin.cons u y) :=
      hn _ (cons_mem_ccube.mpr ⟨Icc_subset_uIcc hu, hy⟩)
    refine lower_intervalIntegral (neg_le_self hr) hs (hs'.trans len)
      ((uIcc_of_le (neg_le_self hr)) ▸ ht)
      ((NearlyInternalOn.cubeIntegral_slice hf).mono Icc_subset_uIcc)
        (fun u hu => cubeIntegral_nonneg hr
        (NearlyInternalOn.cube_slice hf (Icc_subset_uIcc hu)) (kn u hu)) ?_
    exact fun u hu hut => ih hx (NearlyInternalOn.cube_slice hf (Icc_subset_uIcc hu))
      (kn u hu) fun y hy hyx =>
      ha _ (cons_mem_ccube.mpr ⟨Icc_subset_uIcc hu, hy⟩) (by rw [dist_cons]; exact max_lt hut hyx)

theorem lower_spaceIntegral (hs : 0 < s) (hf : Spaceable f) (hn : ∀ y, 0 ≤ f y)
    (ha : ∀ y, dist y x < s → A ≤ ‖f y‖) :
    A * s ^ d ≤ ‖spaceIntegral f‖ := by
  obtain ⟨r, hr, hs', hx, h⟩ := ((eventually_ge_atTop 0).and ((eventually_lt_norm s).and
    ((eventually_mem_ccube x).and hf.eventually_eq))).exists
  rw [h]
  exact lower_cubeIntegral hr hs hs'.le hx (hf.ni.mono (subset_univ _)) (fun y _ => hn y)
    (fun y _ => ha y)

end Cube

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
