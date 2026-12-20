module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Marks
import OAI.NumberTheory.BSD.RADCOM.C12.ParaSeminorm
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Product
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import Mathlib.Analysis.Convex.Continuous

/-! # Soundness of gauges by accounting -/

namespace OAI.NumberTheory.BSD.RADCOM.C12

private theorem cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) : Continuous p :=
  continuousOn_univ.mp (p.convexOn.continuousOn isOpen_univ)

namespace Gauges

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {S : FrameSet a I} (g : Gauges S Z) (ρ τ : Setting Z)

private theorem deg_continuous (E) : Continuous (fun u : (I → ℝ) × (I → ℝ) =>
    g.deg ρ τ E u.1 u.2) :=
  continuous_const.mul ((cont _).pow 2)

private theorem deg_smul (E) (r : ℝ) (x y) :
    g.deg ρ τ E (r • x) (r • y) = r ^ 2 * g.deg ρ τ E x y := by
  rw [deg, deg, ← Prod.smul_mk, map_smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem isClosed_exists {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] {P : A → B → Prop} (h : IsClosed {p : A × B | P p.1 p.2}) :
    IsClosed {a | ∃ b, P a b} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext
  simp

open scoped Quaternion

/-- Extend the coarse bound by maximizing over the closure. -/
private theorem max_extend (z w : ℍ) (E) {H : Set S.PairVal} (hne : H.Nonempty)
    (hint : ∀ x y : I → ℤ, ∀ c,
      (∀ p ∈ H, ‖S.pairRead z w p (fun i => x i) (fun i => y i)‖ ^ 2 ≤ c) →
        g.deg ρ τ E (fun i => x i) (fun i => y i) ≤ g.mass E * c)
    : ∀ x y, ∃ p ∈ closure H,
        g.deg ρ τ E x y ≤ g.mass E * ‖S.pairRead z w p x y‖ ^ 2 := by
  refine of_scaled_integers_prod _ ?_ ?_
  · exact isClosed_exists ((isClosed_closure.preimage continuous_snd).inter
      (isClosed_le ((g.deg_continuous ..).comp continuous_fst)
        (continuous_const.mul ((S.continuous_pairRead z w continuous_snd
          continuous_fst.fst continuous_fst.snd).norm.pow 2))))
  · intro r _ x y
    have hc : Continuous (fun p => ‖S.pairRead z w p (fun i => x i) (fun i => y i)‖ ^ 2) :=
      (S.continuous_pairRead z w continuous_id continuous_const continuous_const).norm.pow 2
    obtain ⟨p,hp,max⟩ := isClosed_closure.isCompact.exists_isMaxOn hne.closure hc.continuousOn
    refine ⟨p,hp,?_⟩
    rw [deg_smul, S.pairRead_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_left_comm (g.mass E)]
    exact mul_le_mul_of_nonneg_left (hint x y _ fun q hq => max (subset_closure hq)) (sq_nonneg _)

end Gauges
end OAI.NumberTheory.BSD.RADCOM.C12

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

namespace Accounts

variable (ha : Accounts L d g)
include ha

public theorem mass_nonneg (E) : 0 ≤ g.mass E := by
  rw [ha.mass]
  exact Cut.len_nonneg _

public theorem weight_nonneg (J) : 0 ≤ g.weight J := by
  rw [ha.weight]
  exact Cut.len_nonneg _

public theorem weight_add {J K} (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (h : Disjoint J K) : g.weight (J ∪ K) = g.weight J + g.weight K := by
  rw [ha.weight, ha.weight, ha.weight, L.cut_union hJ hK, Cut.len_sup (L.cut_disjoint h)]

variable [D.Core]

private theorem mass_rect {J K} (hJ : MeasurableSet J) (hK : MeasurableSet K) :
    g.mass (J ×ˢ K) = g.weight J * g.weight K := by
  rw [ha.mass, ha.weight, ha.weight, L.cut_tensor L hJ hK]
  exact Cut.len_mul (L.cut_le_full _) (L.cut_le_full _)

variable [D.C.Linear KB] (hd : d.Good L)
include hd

private theorem deg_add (ρ τ) {E F} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) :
    ∀ x y, g.deg ρ τ (E ∪ F) x y = g.deg ρ τ E x y + g.deg ρ τ F x y := by
  refine of_scaled_integers_prod _
    (isClosed_eq (g.deg_continuous ..) ((g.deg_continuous ..).add (g.deg_continuous ..))) ?_
  intro r _ x y
  rw [g.deg_smul, g.deg_smul, g.deg_smul, ← mul_add,
    ← ha.pair, ← ha.pair, ← ha.pair,
    ← ((hd.pair ..).ex.bundle _).slope_moment, hd.add_pair ρ τ hE hF h,
    SLaw.moment_add, ((hd.pair ..).ex.bundle _).slope_moment,
    ((hd.pair ..).ex.bundle _).slope_moment]

section
variable (ρ τ : Setting Z) {J K : Set c.S.Fine} (hJ : g.Thick J) (hK : g.Thick K)
include hJ hK

private theorem left :
    ∀ x, g.pair ρ τ (J ×ˢ K) (x,0) = g.unary ρ J x := by
  refine of_scaled_integers _
    (isClosed_eq ((cont _).comp (continuous_id.prodMk continuous_const)) (cont _)) ?_
  intro r _ x
  rw [← smul_zero r, ← Prod.smul_mk, map_smul_eq_mul, map_smul_eq_mul]
  apply congrArg
  refine (sq_eq_sq₀ (apply_nonneg ..) (apply_nonneg ..)).mp ?_
  apply mul_left_cancel₀ (mul_pos hJ.pos hK.pos).ne'
  obtain ⟨_,p⟩ := hd.product ρ τ hJ.meas hK.meas
  have e := p.d (hd.unary ρ J).ex (c.unaryLine x) 0
  rw [AG.Line.pull_zero, add_zero, ← c.pairLine_left, ha.rect hd ρ τ hJ.meas hK.meas,
    Gauges.deg, ha.mass_rect hJ.meas hK.meas,
    (hd.unary τ K).neutral.eq, mul_zero, zero_add, ha.unary, ha.rank hd] at e
  simp only [Pi.zero_apply, Int.cast_zero] at e
  exact e.trans (mul_right_comm ..)

private theorem right :
    ∀ x, g.pair ρ τ (J ×ˢ K) (0,x) = g.unary τ K x := by
  refine of_scaled_integers _
    (isClosed_eq ((cont _).comp (continuous_const.prodMk continuous_id)) (cont _)) ?_
  intro r _ x
  rw [← smul_zero r, ← Prod.smul_mk, map_smul_eq_mul, map_smul_eq_mul]
  apply congrArg
  refine (sq_eq_sq₀ (apply_nonneg ..) (apply_nonneg ..)).mp ?_
  apply mul_left_cancel₀ (mul_pos hJ.pos hK.pos).ne'
  obtain ⟨_,p⟩ := hd.product ρ τ hJ.meas hK.meas
  have e := p.d (hd.unary ρ J).ex 0 (c.unaryLine x)
  rw [AG.Line.pull_zero, zero_add, ← c.pairLine_right, ha.rect hd ρ τ hJ.meas hK.meas,
    Gauges.deg, ha.mass_rect hJ.meas hK.meas,
    (hd.unary ρ J).neutral.eq, zero_mul, add_zero, ha.unary, ha.rank hd] at e
  simp only [Pi.zero_apply, Int.cast_zero] at e
  exact e.trans (mul_assoc ..).symm

end

public theorem sound (hs : ∀ z, s z ≠ 0)
    (hc : c.Good s) (hl : c.FineAction L) : g.Sound s where
  ne := hs
  full := ⟨.univ, by rw [ha.weight, L.cut_univ]; exact hc.pos⟩
  mass_nonneg := ha.mass_nonneg
  mass_rect := ha.mass_rect
  mass_add hE hF h := by
    rw [ha.mass, ha.mass, ha.mass, (L.tensor L).cut_union hE hF,
      Cut.len_sup ((L.tensor L).cut_disjoint h)]
  deg_add := ha.deg_add hd
  left := ha.left hd
  right := ha.right hd
  coarse ρ τ H hH x y b _ h := by
    rcases Set.eq_empty_or_nonempty H with rfl|hne
    · simp [Gauges.deg, ha.mass]
    obtain ⟨p,hp,max⟩ := g.max_extend ρ τ (ρ.val s) (τ.val s) (c.S.rough ⁻¹' H) hne
      (fun x' y' b' hb' => by
        rw [← ha.pair, (hd.pair ..).d, ha.mass, ← Label.cut_map _ c.S.measurable_rough hH,
          hl.coarse]
        exact hc.coarse_bound ρ τ x' y' H hH b' hb') x y
    refine max.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (ha.mass_nonneg _))
    exact (isClosed_le
      (c.S.continuous_pairRead _ _ continuous_id continuous_const continuous_const).norm
      continuous_const).closure_subset_iff.mpr (fun q hq => h q hq) hp

end Accounts
end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
