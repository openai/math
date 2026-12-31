module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.MVT
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# Applications of extrema and mean values

* Finite-speed transport estimate (`WaveCone.transport`).
  Value at a point controlled by derivatives and initial values
  in a cone. The effective transport direction can even be chosen
  pointwise; instead of a characteristic flow, use a maximum principle.
* Local speed barrier.

These are estimates in Col relying on near internality,
not valid for arbitrary smooth functions over this totally
disconnected field.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public noncomputable section
namespace AsymptoticField

open Set Filter
open scoped Topology

variable [Scale]

namespace WaveCone

open scoped FastNormed FastCol

private theorem seg_rise {f : 𝓡 → 𝓡} {b r : 𝓡} (hd : HasDerivAt f b 0)
    (hb : 0 < b) (hr : 0 < r) : ∃ t ∈ Ioo 0 r, f 0 < f t := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨t, hs, ht⟩ := ((h.eventually (lt_mem_nhds hb)).and
    (show ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 r from Ioo_mem_nhdsGT hr)).exists
  refine ⟨t, ht, ?_⟩
  change 0 < t⁻¹ * (f (0 + t) - f 0) at hs
  rwa [zero_add, mul_pos_iff_of_pos_left (inv_pos.mpr ht.1), sub_pos] at hs

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S V : Set X} {x : X}

-- Barrier maximum. Each point under the cone has *some* inward
-- slope that would increase the barrier; hence the maximum on the
-- cone is at its base.
open scoped Pointwise in
private theorem base_max (hV : KSet V) (hne : V.Nonempty) (hc : Convex 𝓡 V)
    (F : 𝓡 → X → 𝓡)
    (ni : NearlyInternalOn (fun p => F p.1 (x + p.1 • p.2)) (Icc 0 1 ×ˢ V))
    (step : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ u ∈ V, ∃ v ∈ V, ∃ d : 𝓡,
      HasDerivAt (fun b => F (t + b) (x + t • u + b • v)) d 0 ∧ 0 < d) :
    ∃ u ∈ V, F 0 x ≤ F 1 (x + u) := by
  have hi : (Icc (0 : 𝓡) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, hm⟩ := (kSet_Icc.prod hV).exists_isMaxOn (hi.prod hne) ni
  change t ∈ Icc (0 : 𝓡) 1 at ht
  rcases ht.2.eq_or_lt with he | he
  · exact ⟨u, hu, by simpa [he] using hm (show (0, u) ∈ _ ×ˢ V from
      ⟨left_mem_Icc.mpr zero_le_one, hu⟩)⟩
  · obtain ⟨v, hv, _, hd, hp⟩ := step t ht u hu
    obtain ⟨b, hb, rise⟩ := seg_rise hd hp (sub_pos.mpr he)
    have mem : t • u + b • v ∈ (t + b) • V := by
      rw [hc.add_smul ht.1 hb.1.le]
      exact add_mem_add (smul_mem_smul_set hu) (smul_mem_smul_set hv)
    obtain ⟨w, hw, e⟩ := mem
    exfalso
    apply rise.not_ge
    simpa [e, add_assoc] using hm (show (t + b, w) ∈ _ ×ˢ V from
      ⟨⟨add_nonneg ht.1 hb.1.le, (lt_sub_iff_add_lt'.mp hb.2).le⟩, hw⟩)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {f : X → Y} {A : ℝ} {g g' : 𝓡 → 𝓡}

private theorem norming (y : Y) :
    ∃ L : Y →L[𝓡] 𝓡, NearlyInternal L ∧ ‖L‖ ≤ 1 ∧ ‖L y‖ = ‖y‖ ∧ 0 ≤ L y := by
  obtain ⟨L, h, n, e⟩ := ModelVectorSpace.dc_norming y
  rcases le_total 0 (L y) with p | p
  · exact ⟨L, h, n, e, p⟩
  exact ⟨-L, h.neg, (norm_neg L).trans_le n, (norm_neg _).trans e, neg_nonneg.mpr p⟩

variable [ModelVectorSpace X X₀]

private theorem norm_le (hV : KSet V) (hne : V.Nonempty) (hc : Convex 𝓡 V)
    (hf : NearlyInternalOn f S)
    (cone : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ u ∈ V, x + t • u ∈ S)
    (base : ∀ u ∈ V, ‖f (x + u)‖ ≤ A)
    (hg : NearlyInternalOn g (Icc 0 1))
    (weight : ∀ t ∈ Icc 0 1, ‖g t‖ ≤ 1 ∧ 0 < g' t ∧ HasDerivAt g (g' t) t)
    (flux : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ u ∈ V, ∃ v ∈ V, ∃ d,
      HasDerivAt (fun b : 𝓡 => f (x + t • u + b • v)) d 0 ∧ ‖d‖ ≤ ‖g' t‖ * A) :
    ‖f x‖ ≤ A := by
  by_contra! contra
  obtain ⟨L, hl, hn, he, hp⟩ := norming (f x)
  have small y : ‖L y‖ ≤ ‖y‖ := (L.le_of_opNorm_le hn y).trans_eq (one_mul _)
  obtain ⟨r, hr, hi⟩ := exists_between contra
  have r0 := ((norm_nonneg _).trans (base _ hne.some_mem)).trans_lt hr
  obtain ⟨c, hc0, cn⟩ := exists_col_pos r0
  -- The weight is small in size but has derivative large
  -- enough to pay for the transport error.
  let F (t : 𝓡) (y : X) := L (f y) + g t * c
  have ni := ((hl.after hf).comp
    ((NearlyInternalOn.const x).add (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd))
    (show MapsTo _ (Icc 0 1 ×ˢ V) S from fun _ h => cone _ h.1 _ h.2)).add
    ((hg.comp NearlyInternalOn.id.fst fun _ h => h.1).mul (.const c))
  obtain ⟨u, hu, h⟩ := base_max hV hne hc F ni (by
    intro t ht u hu
    obtain ⟨v, hv, d, fd, n⟩ := flux t ht u hu
    obtain ⟨-, gpos, gd⟩ := weight t ht
    have gd₀ : HasDerivAt (fun b => g (t + b)) (g' t) 0 := by
      simpa using! gd.comp_of_eq 0 ((hasDerivAt_id' _).const_add t) (add_zero _).symm
    refine ⟨v, hv, _, (L.hasFDerivAt.comp_hasDerivAt _ fd).add (gd₀.mul_const c), ?_⟩
    rw [← neg_lt_iff_pos_add']
    apply col_lt (mul_pos gpos hc0).le
    rw [norm_neg, norm_mul, cn]
    exact ((small _).trans n).trans_lt
      (mul_lt_mul_of_pos_left hr (norm_pos_iff.mpr gpos.ne')))
  have cheap t (ht : t ∈ Icc 0 1) : ‖g t * c‖ ≤ r := by
    rw [norm_mul, cn]
    exact mul_le_of_le_one_left r0.le (weight t ht).1
  have b := ((small _).trans (base u hu)).trans hr.le
  have b₀ := cheap 0 (left_mem_Icc.mpr zero_le_one)
  have b₁ := cheap 1 (right_mem_Icc.mpr zero_le_one)
  apply hi.not_ge
  rw [← he]
  exact (norm_mono hp (le_sub_iff_add_le.mpr h)).trans (um_sub (um_add b b₁) b₀)

omit [Model X X₀] [ModelVectorSpace X X₀] in
private theorem convex_slopes (d p q : X) {I : Set 𝓡} (hI : Convex 𝓡 I) :
    Convex 𝓡 ((fun a : 𝓡 × 𝓡 => d + a.1 • p + a.2 • q) '' (I ×ˢ I)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r s hr hs h
  refine ⟨r • a + s • b, hI.prod hI ha hb hr hs h, ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  calc
    _ = (r + s) • d + (r * a.1 + s * b.1) • p + (r * a.2 + s * b.2) • q := by rw [h, one_smul]
    _ = _ := by module

variable {h : 𝓡} {e p q : X} {R : ℝ}

variable (hf : NearlyInternalOn f S) (hd : ∀ y ∈ S, DifferentiableAt 𝓡 f y) (hR : 0 < R)
    (cone : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ u v : 𝓡, ‖u‖ ≤ R → ‖v‖ ≤ R →
      x + t • (h • e + u • p + v • q) ∈ S)
include hf hd hR cone

/-- Estimate at the tip of a truncated cone.

Look from `x` in direction `h • e`, with two-dimensional slope
freedom (`p`, `q`). Parameterize the cone by
`x + t • (h • e + u • p + v • q)`, `‖u‖, ‖v‖ ≤ R`. Assume:

* At the base (`t = 1`), value bound `A`.
* At each point of this cone there's some slope strictly within
  the speed limit (here `a`, `b` for normalized direction with
  longitudinal coefficient 1; the condition is `‖h * a‖, ‖h * b‖ < R`).
  In that direction (with longitudinal coefficient `h`)
  the derivative costs at most `A` times a rate.
* This rate is paid by a bounded (`‖·‖ ≤ 1`) increasing weight:
  the rate is the norm of its derivative.

The idea: if the value at the tip is too big, take a supporting
functional there; add a multiple of the weight so as to get positive
derivative toward the base (in *some* direction at each point).
Thus the maximum has to be reached on the base. Contradiction
since there the value is too small!

We use a compact set of slopes for the barrier argument:
pick `c` positive with norm `R` and use intervals `[-c,c]`.
Thus the strict speed limit. -/
theorem transport
    (base : ∀ u v : 𝓡, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖f (x + (h • e + u • p + v • q))‖ ≤ A)
    (hg : NearlyInternalOn g (Icc 0 1))
    (weight : ∀ t ∈ Icc 0 1, ‖g t‖ ≤ 1 ∧ 0 < g' t ∧ HasDerivAt g (g' t) t)
    (flux : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ u v : 𝓡, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ∃ a b : 𝓡, ‖h * a‖ < R ∧ ‖h * b‖ < R ∧
        ‖h‖ * ‖dirDerivWithin univ (e + a • p + b • q) f
          (x + t • (h • e + u • p + v • q))‖ ≤ ‖g' t‖ * A) :
    ‖f x‖ ≤ A := by
  obtain ⟨c, hc, hn⟩ := exists_col_pos hR
  let I := Icc (-c) c
  have hI : I.Nonempty := ⟨0, neg_nonpos.mpr hc.le, hc.le⟩
  have hbound {t : 𝓡} (ht : t ∈ I) : ‖t‖ ≤ R :=
    (norm_le_norm_of_abs_le_abs ((abs_le.mpr ht).trans (le_abs_self c))).trans hn.le
  have mem {t : 𝓡} (ht : ‖t‖ < R) : t ∈ I :=
    abs_le.mp (col_abs_lt hc.le (ht.trans_eq hn.symm)).le
  let V (a : 𝓡 × 𝓡) := h • e + a.1 • p + a.2 • q
  have hv : KSet (V '' (I ×ˢ I)) :=
    (kSet_Icc.prod kSet_Icc).image (by unfold V; fun_prop)
  refine norm_le hv ((hI.prod hI).image V)
    (convex_slopes _ _ _ (convex_Icc _ _)) hf ?_ ?_ hg weight ?_
  · rintro t ht _ ⟨_, hy, rfl⟩
    exact cone t ht _ _ (hbound hy.1) (hbound hy.2)
  · rintro _ ⟨_, hy, rfl⟩
    exact base _ _ (hbound hy.1) (hbound hy.2)
  rintro t ht _ ⟨y, hy, rfl⟩
  obtain ⟨a, b, ha, hb, rate⟩ := flux t ht _ _ (hbound hy.1) (hbound hy.2)
  let d := h • (e + a • p + b • q)
  let z := x + t • V y
  have hz : z ∈ S := cone t ht _ _ (hbound hy.1) (hbound hy.2)
  refine ⟨d, ⟨(h * a, h * b), ⟨mem ha, mem hb⟩, by simp [d, V, smul_add, smul_smul]⟩,
    _, (hd _ hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dc_affine z d 0) (by simp [z]), ?_⟩
  unfold d
  rw [map_smul, norm_smul, ← fderivWithin_univ]
  exact rate

/-- Outside-source vanishing: transport with zero error. -/
theorem zero
    (base : ∀ u v : 𝓡, ‖u‖ ≤ R → ‖v‖ ≤ R →
      f (x + (h • e + u • p + v • q)) = 0)
    (flux : ∀ y ∈ S, ∃ a b : 𝓡, ‖h * a‖ < R ∧ ‖h * b‖ < R ∧
      dirDerivWithin univ (e + a • p + b • q) f y = 0) :
    f x = 0 := by
  refine norm_le_zero_iff.mp (transport (g' := fun _ => 1) hf hd hR cone
    (fun u v hu hv => by simp [base u v hu hv]) NearlyInternalOn.id
    (fun _ ht => ⟨(norm_mono ht.1 ht.2).trans_eq norm_one, zero_lt_one, hasDerivAt_id _⟩)
    (fun t ht u v hu hv => ?_))
  obtain ⟨_, _, ha, hb, he⟩ := flux _ (cone t ht u v hu hv)
  exact ⟨_, _, ha, hb, by rw [he]; simp⟩

end WaveCone

/-! ## Local speed barrier -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- If speed is controlled in a closed ball around the starting point,
escape takes time. -/
theorem NearlyInternalOn.stay {f f' : 𝓡 → Y} {I : Set 𝓡} {a b : 𝓡} {R A : ℝ}
    (hf : NearlyInternalOn f I) (hd : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t)
    (i : uIcc a b ⊆ I) (hr : 0 ≤ R) (ht : ‖b - a‖ * A < R)
    (h : ∀ t ∈ uIcc a b, ‖f t - f a‖ ≤ R → ‖f' t‖ ≤ A) :
    ‖f b - f a‖ < R := by
  refine ((hf.mono i).sub (.const (f a))).bootstrap (by simpa using hr) ?_ b right_mem_uIcc
  intro t tm near
  have j := uIcc_subset_uIcc_left tm
  have k := j.trans i
  refine ((hf.mono k).norm_sub_le' (fun u hu => (hd u (k hu)).mono k)
    (fun u hu => h u (j hu) (near u hu))).trans_lt ?_
  have hA := (norm_nonneg _).trans (h t tm (near t right_mem_uIcc))
  exact (mul_le_mul_of_nonneg_right (col_step tm) hA).trans_lt ht

end AsymptoticField

end

end OAI.Analysis
