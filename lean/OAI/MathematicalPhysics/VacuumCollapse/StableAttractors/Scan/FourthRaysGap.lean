module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Phase gap estimates via linear momentum coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false
public section
open scoped Dominance Price

namespace Node
open scoped VPrice

theorem freq_dist_bound (u v : Node) :
    |u.freq - v.freq| ≤ 2 * dist u.p v.p := by
  rw [dist_eq_norm]
  exact (abs_len_sub_len_le ..).trans (len_le_double _)

variable {u v : Node} (hu : u.ok) (hv : v.ok)
include hu hv

private theorem slope :
    (u.lf - v.lf) * v.freq ≤ u.freq - v.freq := by
  have h := Real.add_one_le_exp (u.lf - v.lf)
  rw [Real.exp_sub, exp_lf hu, exp_lf hv] at h
  price only [h, hv.pos]

private theorem mix :
    u.freq * dist u.dir v.dir ≤ dist u.p v.p + |u.freq - v.freq| ∧
    dist u.p v.p ≤ u.freq * dist u.dir v.dir + |u.freq - v.freq| := by
  have hn := (norm_le_len v.dir).trans (len_dir hv).le
  rw [← freq_smul_dir hu, ← freq_smul_dir hv]
  vprice only [hu.pos, hn]

theorem mom_bound :
    dist u.p v.p ≤ 10 * (u.freq + v.freq) * u.gap v := by
  price only [(mix hu hv).2, hu.pos, hv.pos, slope hu hv, slope hv hu,
    gap_le_iff.mp (le_refl (u.gap v))]

theorem gap_bound :
    u.gap v ≤ dist u.pt v.pt + 10 * (u.freq⁻¹ + v.freq⁻¹) * dist u.p v.p := by
  rw [gap_le_iff]
  price only [hu.pos, hv.pos, slope hu hv, slope hv hu, (mix hu hv).1, freq_dist_bound u v]

end Node

open Ep (K)
open Node

variable {u v : ℋ Node} {q m : ℝ}

/-- Coordinate bounds to gap bound, at negative error exponent. -/
theorem gap_of_mom (hu : K.Lo m u.freq) (hq : q < 0)
    (hx : K.Bd q (u.pt - v.pt)) (hp : K.Bd (m + q) (u.p - v.p)) :
    K.Lo m v.freq ∧ Ev u.ok ∧ Ev v.ok ∧ K.Bd q (u.gap v) := by
  have hu' : K.Lo m u.p := Scale.Lo.of_len hu
  have hv' : K.Lo m v.p := by dominance only [hu', hp, hq]
  have hv : K.Lo m v.freq := hv'.len
  have uok := hu'.ne_zero.mono fun h => ok_iff.mpr h
  have vok := hv'.ne_zero.mono fun h => ok_iff.mpr h
  refine ⟨hv, uok, vok, ?_⟩
  have hg : Ev (‖u.gap v‖ ≤
      ‖u.pt - v.pt‖ + 10 * (u.freq⁻¹ + v.freq⁻¹) * ‖u.p - v.p‖) := by
    evt [uok, vok]
    rw [Real.norm_of_nonneg gap_nonneg, ← dist_eq_norm, ← dist_eq_norm]
    exact gap_bound uok vok
  dominance only [hg, hx, hp, hu, hv]

theorem PJump.of_mom (hu : K.Lo m u.freq)
    (hx : ¬ K.Lo 0 (u.pt - v.pt)) (hp : ¬ K.Lo m (u.p - v.p)) :
    PJump u v := by
  obtain ⟨a, ha, hx⟩ := Scale.not_lo_iff.mp hx
  obtain ⟨b, hb, hp⟩ := Scale.not_lo_iff.mp hp
  have h : max a (b - m) < 0 := by price only [ha, hb]
  obtain ⟨_, uok, vok, hg⟩ := gap_of_mom hu h (hx.mono (le_max_left ..))
    (hp.mono (by price only))
  exact pjump_iff.mpr ⟨uok, vok, Scale.not_lo_iff.mpr ⟨_, h, hg⟩⟩

theorem PJump.ratio (h : PJump u v) :
    K.Mag 0 (v.freq / u.freq) := by
  rw [mag_freq_iff h.left h.right]
  have hs : Ev (‖v.lf - u.lf‖ ≤ v.gap u) := Ev.all abs_lf_le_gap
  exact K.mag_exp_zero (by dominance only [hs, h.symm.gap])

private theorem PJump.cost (h : PJump u v) (hu : K.Bd m u.freq) :
    K.Bd m (u.freq + v.freq) := by
  dominance only [hu, h.ratio]

theorem mom_of_gap (uok : Ev u.ok) (vok : Ev v.ok)
    (hu : K.Bd m u.freq) (hq : q < 0) (hg : K.Bd q (u.gap v)) :
    K.Bd q (u.pt - v.pt) ∧ K.Bd (m + q) (u.p - v.p) := by
  have h : PJump u v := pjump_iff.mpr ⟨uok, vok, Scale.not_lo_iff.mpr ⟨_, hq, hg⟩⟩
  have hx : Ev (‖u.pt - v.pt‖ ≤ u.gap v) :=
    Ev.all ((dist_eq_norm ..).symm.le.trans dist_pt_le_gap)
  have hp : Ev (‖u.p - v.p‖ ≤ 10 * (u.freq + v.freq) * u.gap v) := by
    evt [uok, vok]
    rw [← dist_eq_norm]
    exact mom_bound uok vok
  exact ⟨by dominance only [hx, hg], by dominance only [hp, hg, h.cost hu]⟩

theorem pjump_iff_mom (hu : K.Mag m u.freq) :
    PJump u v ↔ ¬ K.Lo 0 (u.pt - v.pt) ∧ ¬ K.Lo m (u.p - v.p) := by
  refine ⟨fun h => ?_, fun h => .of_mom hu.lo h.1 h.2⟩
  obtain ⟨q, hq, hg⟩ := Scale.not_lo_iff.mp h.gap
  obtain ⟨hx, hp⟩ := mom_of_gap h.left h.right hu.bd hq hg
  exact ⟨Scale.not_lo_iff.mpr ⟨_, hq, hx⟩,
    Scale.not_lo_iff.mpr ⟨_, by price only [hq], hp⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
