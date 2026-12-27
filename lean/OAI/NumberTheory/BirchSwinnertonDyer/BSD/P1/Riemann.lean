module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Zeta.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Level


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common Complex Filter
open scoped Topology

variable {s : ℂ}

open Zeta (Z Z_eq)

local notation "Tr" => (1 : Irr Gal(ℚ/ℚ))

open ArtinRep in
private lemma xi_triv : xi (Tr).artin = Z := by
  rw [xi_eq (A' := triv ℚ) (by intro; simp)]
  exact Zeta.xi_triv

/-- Order in Mathlib's normalization away from trivial zeros and the pole. -/
theorem riemann_order (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = ((if s.re = 1/2 then mult Tr s.im else 0 : ℕ) : ℕ∞) := by
  rcases eq_or_ne s 0 with rfl|h0
  · rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [riemannZeta_zero]; norm_num))]
    norm_num
  have hΓ : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨(_|n), hn⟩
    · exact h0 (by simpa using hn)
    · exact ht ⟨n, by rw [hn]; push_cast; ring⟩
  let u := fun w : ℂ => (Gammaℝ w)⁻¹ / (w * (w-1))
  have hd := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hu : AnalyticAt ℂ u s :=
    (differentiable_Gammaℝ_inv.analyticAt _).div
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) hd
  have un : meromorphicOrderAt u s = 0 :=
    hu.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (div_ne_zero (inv_ne_zero hΓ) hd)
  have he : riemannZeta =ᶠ[𝓝[≠] s] (fun w => u w * Z w) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw hw'
    rw [riemannZeta_def_of_ne_zero hw, Z_eq hw hw', div_eq_mul_inv]
    unfold u
    field_simp [sub_ne_zero.mpr hw']
  have hh := meromorphicOrderAt_congr (show riemannZeta =ᶠ[𝓝[≠] s] u * Z.toFun from he)
  rw [(analyticOn_riemannZeta s h1).meromorphicOrderAt_eq,
     meromorphicOrderAt_mul hu.meromorphicAt (Z.meromorphic s),
     un, zero_add, Z.order_eq, ← xi_triv, xi_ord_irr] at hh
  have inj : Function.Injective (ENat.map (Nat.cast (R := ℤ))) :=
    (WithTop.map_injective (Nat.cast_injective (R := ℤ)))
  apply inj
  rw [hh]
  split <;> simp

theorem riemann_hypothesis : RiemannHypothesis := by
  intro s hs ht h1
  by_contra hr
  exact (analyticOn_riemannZeta s h1).analyticOrderAt_ne_zero.mpr hs
    (by rw [riemann_order ht h1, _root_.ite_eq_right hr]; rfl)

namespace Riemann

/-- Nontrivial zeros (the conditions from `RiemannHypothesis`). -/
def zeros : Set ℂ :=
  {s | riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1}

/-- Multiplicity. -/
def multiplicity (s : zeros) : ℕ := analyticOrderNatAt riemannZeta s

theorem real_part (s : zeros) : s.val.re = 1/2 :=
  riemann_hypothesis s s.property.1 s.property.2.1 s.property.2.2

theorem order_eq_multiplicity (s : zeros) :
    analyticOrderAt riemannZeta s = multiplicity s := by
  rw [multiplicity, analyticOrderNatAt, riemann_order s.property.2.1 s.property.2.2]
  rw [_root_.ENat.toNat_natCast]

theorem multiplicity_pos (s : zeros) : 0 < multiplicity s := by
  have h := (analyticOn_riemannZeta s s.property.2.2).analyticOrderAt_ne_zero.mpr s.property.1
  rw [order_eq_multiplicity] at h
  exact Nat.pos_of_ne_zero fun e => h (by rw [e, Nat.cast_zero])

/-- Sum reindexed, with multiplicity. -/
theorem sum (f : ℂ → ℝ) (t : ℝ) :
    HasSum (fun s : zeros => multiplicity s * f s) t ↔
    HasSum (fun y : ℝ => mult Tr y * f (center y)) t := by
  have inj : Function.Injective fun s : zeros => s.val.im :=
    fun s z h => Subtype.ext (Complex.ext (by rw [real_part, real_part]) h)
  rw [← inj.hasSum_iff]
  · simp only [Function.comp_def]
    congr! 2 with s
    have hm := order_eq_multiplicity s
    rw [riemann_order s.property.2.1 s.property.2.2, _root_.ite_eq_left (real_part s)] at hm
    rw [center_im_eq (real_part s), _root_.ENat.natCast_inj.mp hm]
  · intro y hy
    have ht : ¬∃ n : ℕ, center y = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      linarith [(n.cast_nonneg (α := ℝ))]
    have h1 : center y ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hz : riemannZeta (center y) ≠ 0 :=
      fun e => hy ⟨⟨_,e,ht,h1⟩,center_im _⟩
    have m := (analyticOn_riemannZeta _ h1).analyticOrderAt_eq_zero.mpr hz
    rw [riemann_order ht h1] at m
    simp at m
    rw [m, Nat.cast_zero, zero_mul]

end Riemann
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
