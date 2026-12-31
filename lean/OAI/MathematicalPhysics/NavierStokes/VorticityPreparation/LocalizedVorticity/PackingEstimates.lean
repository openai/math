module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-! # Packing estimates

Packing periodizes an individual component after spatial scaling and placement.
Mostly we work with a small packet placed in the central box (`Cell.Fits`).
There is then no need to count translates.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Function Set Metric

namespace VorticityPreparation.LocalizedVorticity

open scoped FastNormed FastVector

variable {p : Cell} {c : R3} {R : ℝ} {f g : VF}

theorem Sol.period {L : ℝ} (h : Sol f) (hL : 0 < L) (hr : R < L / 2)
    (supp : support f ⊆ closedBall 0 R) : WellField L (periodize L f) where
  smooth := contDiff_periodize hL hr supp h.smooth
  div := by rw [coordDivergence_periodize hL hr supp, h.div, periodize_zero]
  per := isPer_periodize _ _

namespace Port

variable {r : Room} {d : Port}

theorem raw_sol (d : Port) (hf : Sol f) : Sol (d.raw f) :=
  (hf.comp_smul _).shift _

theorem raw_zero (hh : 0 < d.h) (hf : Confined R f) {x : R3}
    (hx : d.h * R < dist x d.center) : d.raw f x = 0 :=
  hf (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), lt_inv_mul_iff₀ hh]; exact hx)

theorem raw_confined (hh : 0 < d.h) (hf : Confined R f) :
    Confined (‖d.center‖ + d.h * R) (d.raw f) := fun _ hx =>
  raw_zero hh hf ((lt_sub_iff_add_lt'.mpr hx).trans_le (norm_sub_norm_le _ _))

theorem raw_compact (hh : 0 < d.h) (hf : HasCompactSupport f) :
    HasCompactSupport (d.raw f) := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).mp hf.isCompact.isBounded
  have hh' : Confined R f :=
    fun _ hx => by_contra fun h =>
      hx.not_ge (mem_closedBall_zero_iff.mp (hR (subset_tsupport f h)))
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (d.raw_confined hh hh').support

theorem packet_zero (r : Room) (d : Port) : d.packet r 0 = 0 :=
  periodize_zero _

theorem packet_smul (r : Room) (d : Port) (z : ℂ) (f : VF) :
    d.packet r (z • f) = z • d.packet r f :=
  periodize_smul _ _ (d.raw f)

theorem packet_add (hL : 0 < r.L) (hh : 0 < d.h)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    d.packet r (f + g) = d.packet r f + d.packet r g :=
  periodize_add hL (raw_compact hh hf) (raw_compact hh hg)

theorem packet_sum {ι : Type*} {f : ι → VF} {s : Finset ι}
    (hL : 0 < r.L) (hh : 0 < d.h) (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    d.packet r (∑ i ∈ s, f i) = ∑ i ∈ s, d.packet r (f i) := by
  have : d.raw (∑ i ∈ s, f i) = ∑ i ∈ s, d.raw (f i) :=
    funext fun x => by simp only [raw, Finset.sum_apply]
  rw [packet, this]
  exact periodize_sum hL fun i hi => raw_compact hh (hf i hi)

end Port

namespace Cell

structure Fits (p : Cell) (c : R3) (R : ℝ) : Prop where
  L_pos : 0 < p.L
  h_pos : 0 < p.h
  small : ‖c‖ + p.h * R < p.L / 2

theorem pack_eq (p : Cell) (c : R3) (f : VF) :
    p.pack c f = periodize p.L ((p.port c).raw f) := rfl

theorem pack_smul (p : Cell) (c : R3) (z : ℂ) (f : VF) :
    p.pack c (z • f) = z • p.pack c f :=
  Port.packet_smul p.toRoom (p.port c) z f

theorem pack_per (p : Cell) (c : R3) (f : VF) :
    IsPer p.L (p.pack c f) :=
  isPer_periodize _ _

theorem dist_point (hh : 0 < p.h) (c x : R3) :
    dist (c + p.h • x) c = p.h * ‖x‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]

theorem coord_point (hh : 0 < p.h) (c x : R3) :
    p.h⁻¹ • ((c + p.h • x) - c) = x := by
  rw [add_sub_cancel_left, inv_smul_smul₀ hh.ne']

theorem point_coord (hh : 0 < p.h) (c x : R3) :
    c + p.h • (p.h⁻¹ • (x - c)) = x := by
  rw [smul_inv_smul₀ hh.ne', add_sub_cancel]

namespace Fits

variable (h : p.Fits c R) {x : R3} {A : ℝ}
include h

theorem mono (hle : A ≤ R) : p.Fits c A :=
  ⟨h.L_pos, h.h_pos, (add_le_add_right
    (mul_le_mul_of_nonneg_left hle h.h_pos.le) _).trans_lt h.small⟩

theorem box_mem (hx : dist x c ≤ p.h * R) : x ∈ perBox p.L :=
  ball_subset_perBox _ (mem_ball_zero_iff.mpr
    (((sub_le_iff_le_add'.mp (norm_sub_norm_le x c)).trans
      (add_le_add_right hx _)).trans_lt h.small))

theorem point_mem (hx : ‖x‖ ≤ R) : c + p.h • x ∈ perBox p.L :=
  h.box_mem ((dist_point h.h_pos c x).trans_le
    (mul_le_mul_of_nonneg_left hx h.h_pos.le))

theorem raw_support (hf : Confined R f) :
    support ((p.port c).raw f) ⊆ closedBall 0 (‖c‖ + p.h * R) :=
  (Port.raw_confined (d := p.port c) h.h_pos hf).support

theorem pack_box (hf : Confined R f) (hx : x ∈ perBox p.L) :
    p.pack c f x = f (p.h⁻¹ • (x - c)) :=
  (periodize_eventuallyEq h.L_pos h.small (h.raw_support hf) hx).eq_of_nhds

theorem pack_point (hf : Confined R f) (hx : ‖x‖ ≤ R) :
    p.pack c f (c + p.h • x) = f x := by
  rw [h.pack_box hf (h.point_mem hx), coord_point h.h_pos]

theorem pack_eq_zero_box (hf : Confined R f) (hx : x ∈ perBox p.L)
    (hfar : p.h * R < dist x c) : p.pack c f x = 0 := by
  rw [h.pack_box hf hx]
  exact Port.raw_zero (d := p.port c) h.h_pos hf hfar

theorem pack_eq_zero (hf : Confined R f) (hfar : p.h * R < perDist p.L c x) :
    p.pack c f x = 0 := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.L_pos x
  rw [perDist_comm] at hfar
  rw [← (p.pack_per c _).perShift x k]
  exact h.pack_eq_zero_box hf hk (hfar.trans_le (perDist_le_shift ..))

theorem pack_field (hf : IsPacket R f) : WellField p.L (p.pack c f) :=
  ((p.port c).raw_sol hf.toSol).period h.L_pos h.small (h.raw_support hf.supp)

/-- A common sample point for any packet, at arbitrary x. -/
theorem select (x : R3) : ∃ y, ∀ ⦃f⦄, Confined R f → p.pack c f x = f y := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.L_pos x
  exact ⟨_, fun _ hf => ((p.pack_per c _).perShift x k).symm.trans (h.pack_box hf hk)⟩

theorem sup_pack (hf : Confined R f) (hA : SupLe f A) : SupLe (p.pack c f) A := by
  intro x
  obtain ⟨y, hy⟩ := h.select x
  rw [hy hf]
  exact hA _

theorem sup_pack_sub (hf : Confined R f) (hg : Confined R g)
    (hA : SupLe (f - g) A) : SupLe (p.pack c f - p.pack c g) A := by
  intro x
  obtain ⟨y, hy⟩ := h.select x
  rw [Pi.sub_apply, hy hf, hy hg]
  exact hA _

theorem hol_pack {f : ℂ → VF} {U : Set ℂ} (hf : ∀ z ∈ U, Confined R (f z))
    (hol : ∀ y, DifferentiableOn ℂ (fun z => f z y) U)
    (x : R3) : DifferentiableOn ℂ (fun z => p.pack c (f z) x) U := by
  obtain ⟨y, hy⟩ := h.select x
  exact (hol y).congr fun z hz => hy (hf z hz)

end Fits
end Cell

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
