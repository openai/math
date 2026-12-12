module

import Mathlib.Analysis.Complex.Convex
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix hiding zpow_add zpow_sub
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace NearbyMark

open scoped Real ContinuousMap

variable (b : NearbyMark B) (V : ArithmeticSystem 2 B.U n)

lemma convex_fiber (y) : Convex ℝ {z | ‖Puiseux.q z‖ ≤ 2 * b.rad y} := by
  have yr : 0 < 2 * b.rad y := by have := b.pos y; positivity
  rw [show {z | ‖Puiseux.q z‖ ≤ 2 * b.rad y} =
    {z : ℂ | Real.log (2 * b.rad y) / (-2 * π) ≤ z.im} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [Puiseux.norm_q, ← Real.le_log_iff_exp_le yr,
        div_le_iff_of_neg (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos),
        mul_comm]]
  exact convex_halfSpace_im_ge _

lemma path_argument (y) (τ τ' : ℂ)
    (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) (h' : ‖Puiseux.q τ'‖ ≤ 2 * b.rad y) :
    ∃ p : Path τ τ', ∀ i, ‖Puiseux.q (p i)‖ ≤ 2 * b.rad y :=
  ((b.convex_fiber y).isPathConnected ⟨τ, h⟩).joinedIn τ h τ' h'

private def cshift (k : ℤ) : GL n ℚ :=
  V.shift _ _ (b.turn_loc _ _ (b.bound_home B.D.zero) k)

private lemma common_shift (k : ℤ) (y τ)
    (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    V.shift _ _ (b.turn_loc _ _ h k) = cshift b V k := by
  let S := {p : B.D.Mark × ℂ | ‖Puiseux.q p.2‖ ≤ 2 * b.rad p.1}
  have : SimplyConnectedSpace S := Puiseux.simplyConnected_fibers S b.convex_fiber
    b.home b.continuous_home b.bound_home
  let s : C(S,B.U.Mark) := ⟨_, b.cont.domRestrict⟩
  let t : C(S,B.U.Mark) := ⟨_, b.cont.comp_continuous
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.add continuous_const))
      (fun p => b.add_turn _ _ p.prop k)⟩
  exact V.shift_eq s t (fun p => b.turn_loc _ _ p.prop k)
    ⟨(y,τ),h⟩ ⟨(_, _), b.bound_home _⟩

lemma turn_shift (k : ℤ) (y τ)
    (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    V.shift _ _ (b.turn_loc _ _ h k) = (turn b V)^k := by
  have add (i j : ℤ) : cshift b V (i+j) = cshift b V i * cshift b V j := by
    rw [← common_shift b V j _ _ h, ← common_shift b V i _ _ (b.add_turn _ _ h j),
      ← V.shift_trans, ← common_shift b V (i+j) _ _ h]
    have e : τ + ↑(i+j) = τ + (j : ℂ) + (i : ℂ) := by push_cast; ring
    congr 2
  rw [b.common_shift V k y τ h]
  change cshift b V k = cshift b V 1 ^ k
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    simpa using (add 0 0).symm
  | succ i ih => rw [add, ih, zpow_add, zpow_one]
  | pred i ih =>
    apply mul_right_cancel (b := cshift b V 1)
    rw [← add, zpow_sub, zpow_one, sub_add_cancel, inv_mul_cancel_right, ih]

variable {s t : B.D.Mark} (e : B.D.loc s = B.D.loc t)

include e

lemma home_eq : b.home s = b.home t := by
  rw [home, home, b.same_rad e]

lemma nearby_ok {τ} (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad s) :
    ‖Puiseux.q τ‖ ≤ 2 * b.rad t := by rwa [← b.same_rad e]

lemma nearby_eq {τ} (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad s) :
    B.U.loc (b.seat s τ) = B.U.loc (b.seat t τ) := by
  apply B.open.injective_coord
  rw [b.coord _ _ h, b.coord _ _ (b.nearby_ok e h), center, center, e]

lemma nearby_shift [Tangent.Current] {τ} (h : ‖Puiseux.q τ‖ ≤ 2 * b.rad s) :
    V.shift _ _ (b.nearby_eq e h) = (b.funnel.pull V).shift _ _ e := by
  let S := {z | ‖Puiseux.q z‖ ≤ 2 * b.rad s}
  have : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp ((b.convex_fiber s).isPathConnected ⟨τ, h⟩)
  let f : C(S,B.U.Mark) := ⟨fun z => b.seat s z,
    b.cont.comp_continuous (continuous_const.prodMk continuous_subtype_val) fun z => z.prop⟩
  let g : C(S,B.U.Mark) := ⟨fun z => b.seat t z,
    b.cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun z => b.nearby_ok e z.prop⟩
  refine (V.shift_eq f g (fun z => b.nearby_eq e z.prop) ⟨τ,h⟩
    ⟨b.home s, b.bound_home s⟩).trans ?_
  rw [Tangent.PathPullback.pull_shift]
  congr 1
  change b.seat t (b.home s) = b.seat t (b.home t)
  rw [b.home_eq e]

lemma shift_commutes [Tangent.Current] :
    Commute ((b.funnel.pull V).shift _ _ e) (turn b V) := by
  let h := b.bound_home s
  let ht := b.nearby_ok e h
  have hs' := b.add_turn _ _ h 1
  have h1 := V.shift_trans _ _ _ (b.turn_loc _ _ h 1) (b.nearby_eq e hs')
  have h2 := V.shift_trans _ _ _ (b.nearby_eq e h) (b.turn_loc _ _ ht 1)
  have eq := h1.symm.trans h2
  rwa [b.turn_shift V 1 _ _ h, b.turn_shift V 1 _ _ ht, zpow_one,
    b.nearby_shift V e hs', b.nearby_shift V e h] at eq

end NearbyMark

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
