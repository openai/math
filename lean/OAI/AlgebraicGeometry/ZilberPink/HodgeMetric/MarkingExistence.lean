module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Perturbation
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open scoped ContinuousMap

theorem nonempty_nearbyMark (B : BoundaryPair E ι) : Nonempty (NearbyMark B) := by
  classical
  obtain ⟨a,-,h⟩ := perturb_mass B
  let R (y) := 2*(bulk B y^a)⁻¹
  let r (y) := (bulk B y^(a+1))⁻¹
  have c : Continuous R :=
    continuous_const.mul <| ((continuous_bulk B).pow a).inv₀ fun _ =>
      (pow_pos (bulk_pos _ _) _).ne'
  have l (y) : 2*r y < R y :=
    mul_lt_mul_of_pos_left ((inv_lt_inv₀ (pow_pos (bulk_pos _ _) _)
      (pow_pos (bulk_pos _ _) _)).mpr (pow_lt_pow_right₀ (by linarith [two_le_bulk B y])
        (Nat.lt_succ_self _))) (by norm_num)
  have p (y) : 0 < R y := mul_pos (by norm_num) (inv_pos.mpr (pow_pos (bulk_pos _ _) _))
  have P (y w) (h' : ‖w‖ ≤ R y) := h _ (good_center B y) (splice (center B y) w) (by
    rw [norm_splice_sub, sub_self, sub_zero, norm_zero, max_eq_right (norm_nonneg _)]
    exact h')

  let S := {q : B.D.Mark × ℂ | ‖Puiseux.q q.2‖ < R q.1}
  have : SimplyConnectedSpace S := Puiseux.simplyConnected_sectors c p
  have op : IsOpen S := isOpen_lt (Puiseux.continuous_q.norm.comp continuous_snd)
    (c.comp continuous_fst)
  have := Analytic.CManifold.slc ℂ
  have := op.locallyPathConnectedSpace
  let f : C(S,B.U.Pt) :=
    { toFun := fun q => B.open.point (splice (center B q.val.1) (Puiseux.q q.val.2))
        ((B.good_open _).mpr ⟨(P _ _ (le_of_lt q.prop)).1, Puiseux.q_ne _⟩)
      continuous_toFun := by
        apply B.open.continuous_of_coord
        simp_rw [B.open.coord_point]
        exact continuous_splice ((continuous_center B).comp continuous_subtype_val.fst)
          (Puiseux.continuous_q.comp continuous_subtype_val.snd) }
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨x,hx⟩ := B.U.surjective (f s)
  obtain ⟨g, ⟨-,hg⟩, -⟩ := B.U.covering.existsUnique_continuousMap_lifts f s x hx
  let q y z := if h : (y,z) ∈ S then g ⟨(y,z),h⟩ else B.U.zero
  have con : ContinuousOn (Function.uncurry q) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine g.continuous.congr fun t => ?_
    symm
    change q t.val.1 t.val.2 = _
    exact dite_eq_left (show (t.val.1, t.val.2) ∈ S from t.prop)
  refine ⟨⟨a+1, r, fun _ => rfl, q, fun y w h => P _ _ (h.trans (l y).le),
    con.mono (fun t h => lt_of_le_of_lt h (l t.1)), ?_⟩⟩
  intro y z h
  have mem : (y,z) ∈ S := h.trans_lt (l y)
  rw [show q y z = _ from dite_eq_left mem, ← Function.comp_apply (f := B.U.loc), hg]
  simp only [f, ContinuousMap.coe_mk, B.open.coord_point]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
