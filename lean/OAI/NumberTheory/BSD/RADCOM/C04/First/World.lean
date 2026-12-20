module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLim
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Delta

/-!
# First tapes in outer limit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Filter Tape OAI.NumberTheory.HeckeWeil.AR C04.Lift

variable {ι : Type}

/-- Outer ultralimit of a first tape. -/
structure World (U : Ultrafilter ι) (T : ι → First) (d : ∀ i, Dim (T i).M) (w : ℝ) where
  L : Type 1
  [rank : RankLat L]
  cone : RankCone U (fun i => (T i).L (d i) w) L
  surj : Function.Surjective cone.lim

attribute [instance] World.rank

namespace World

variable {U : Ultrafilter ι} {T : ι → First}
variable {d e : ∀ i, Dim (T i).M} {w u : ℝ}
variable (X : World U T d w) (Y : World U T e u)


abbrev cost := X.cone.relax (fun i => ((T i).arith (d i) w).eht)

abbrev delta : SectorData X.L := X.cone.delta (fun i => ((T i).arith (d i) w).delta)

theorem cost_lim (x) : X.cost (X.cone.lim x) = fee U T x := by
  unfold cost RankCone.relax fee
  simp only [X.cone.eq_iff_dist']


def rep := Function.invFun X.cone.lim

theorem lim_rep (x) : X.cone.lim (X.rep x) = x := Function.rightInverse_invFun X.surj x

variable (A : ∀ i, IMat (d i) (e i))

private def pull : Pull X.L Y.L where
  map x := Y.cone.lim (fun i => ((T i).mat (A i) w u).map (X.rep x i))
  comap y := X.cone.lim (fun i => ((T i).mat (A i) w u).comap (Y.rep y i))
  gap_map x y := by
    have hx := X.cone.tendsto_gap' (X.rep x)
      (fun i => ((T i).mat (A i) w u).comap (Y.rep y i))
    have hy := Y.cone.tendsto_gap'
      (fun i => ((T i).mat (A i) w u).map (X.rep x i)) (Y.rep y)
    rw [X.lim_rep] at hx
    rw [Y.lim_rep] at hy
    simp_rw [Pull.gap_map] at hy
    exact tendsto_nhds_unique hy hx

private theorem pull_map (x) :
    (X.pull Y A).map (X.cone.lim x) = Y.cone.lim (fun i => ((T i).mat (A i) w u).map (x i)) :=
  (Y.cone.eq_iff_dist' ..).mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => Pull.dist_map_le ..)
      ((X.cone.eq_iff_dist' _ x).mp (X.lim_rep _)))

private theorem pull_comap (y) :
    (X.pull Y A).comap (Y.cone.lim y) = X.cone.lim (fun i => ((T i).mat (A i) w u).comap (y i)) :=
  (X.cone.eq_iff_dist' ..).mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => Pull.dist_comap_le ..)
      ((Y.cone.eq_iff_dist' _ y).mp (Y.lim_rep _)))

/-- Integral action of a matrix. -/
@[no_expose, irreducible] def mat : Paid X.cost Y.cost where
  toPull := X.pull Y A
  pay x y := by
    obtain ⟨x, rfl⟩ := X.surj x
    obtain ⟨y, rfl⟩ := Y.surj y
    rw [pull_map, pull_comap, ← X.cone.lim_inf, ← Y.cone.lim_sup]
    simp only [X.cost_lim, Y.cost_lim]
    exact fee_pay U (fun i => ((T i).mat (A i) w u).toPaid) x y

theorem map_lim (x) :
    (X.mat Y A).map (X.cone.lim x) = Y.cone.lim (fun i => ((T i).mat (A i) w u).map (x i)) := by
  unfold mat
  exact X.pull_map Y A x

theorem comap_lim (y) :
    (X.mat Y A).comap (Y.cone.lim y) = X.cone.lim (fun i => ((T i).mat (A i) w u).comap (y i)) := by
  unfold mat
  exact X.pull_comap Y A y

end World
end OAI.NumberTheory.BSD.RADCOM.First
