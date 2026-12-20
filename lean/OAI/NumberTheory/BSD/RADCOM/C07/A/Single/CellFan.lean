module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisTest
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank

/-!
# Cell rectangle formulas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

variable {Λ L : Type*} {m a c : ℝ} {r : L → ℝ} {B : Box}
  {F : Frame Λ L}

namespace Frame
variable [Lattice L]

def pulse (F : Frame Λ L) (D : Cell) (s : Side) (g : Λ) (x : ℝ) : L :=
  F.onCell (F.slab s g x) D

/-- The pack optionally charged a vertical pulse. -/
def trial [InfSet L] (F : Frame Λ L) (g : Λ) (d : ℝ) (s : Finset Λ)
    (y z : Λ → ℝ) (A : Box) : L :=
  F.slab .vert g d A ⊓ F.pack s y z A

namespace Regular
variable [SupSet L] [InfSet L] (f : F.Regular B r m a c)
  {D : Cell} (hD : D.box ≤ B)
include f

theorem nested_trial {g d s y z} : F.Nested B (F.trial g d s y z) :=
  f.nested_slab.inf f.nested_pack

include hD

theorem cell_rank : IsRankOn (F.box D.box) (F.box D.floor) r :=
  (f.isRank.above (f.grid.bound hD)).below
    ⟨f.grid.anti D.floor_le hD, (f.grid.bound (D.floor_le.trans hD)).2⟩

theorem cell_mass : r (F.box D.floor) - r (F.box D.box) = m * D.area := by
  rw [← f.mass.amount_box f.grid hD, Grid.amount, f.grid.onCell_box hD]

variable [IsModularLattice L]

private theorem stable_floor (s : Side) :
    FanStable (F.box D.box) F.hi (s.width a c)
      (fun g t => F.box D.box ⊔ F.packet s g t) (F.box D.floor) :=
  ((f.fan s).stable_upper_iff (f.stable_box s hD)).mpr
    ⟨f.stable_box s (D.floor_le.trans hD), f.grid.anti D.floor_le hD⟩

theorem cell_fans :
    CompatibleFans (F.box D.box) (F.box D.floor) a c (F.pulse D .vert) (F.pulse D .horiz) :=
  (f.fans.upper (f.stable_y hD) (f.stable_z hD)).lower
    (f.stable_floor hD .vert) (f.stable_floor hD .horiz)

theorem cell_fan (s : Side) :
    IsFan (F.box D.box) (F.box D.floor) (s.width a c) (F.pulse D s) := by
  cases s
  · exact (f.cell_fans hD).left
  · exact (f.cell_fans hD).right

variable [Infinite Λ]

theorem cell_rect (g y z) :
    F.onCell (F.rect g y z) D = F.pulse D .vert g y ⊔ F.pulse D .horiz g z := by
  have up := f.fans.upper (f.stable_y hD) (f.stable_z hD)
  unfold Grid.onCell rect
  rw [← sup_idem (a := F.box D.box), sup_assoc, sup_sup_sup_comm]
  exact up.right.inf_sup_left (f.stable_floor hD .horiz) (up.stable_left ..) ..

theorem cell_trial (g d s y z) :
    F.onCell (F.trial g d s y z) D =
      axisTest (F.pulse D .vert) (F.pulse D .horiz) g d s y z := by
  simp_rw [axisTest, ← f.cell_rect hD, pulse]
  refine eq_of_forall_le_iff fun _ => ?_
  unfold Grid.onCell trial
  rw [f.pack_eq hD]
  simp only [le_inf_iff, le_fmeet_iff]
  exact ⟨fun ⟨h,k,_,le⟩ => ⟨⟨h,k⟩,fun i hi => ⟨h,le i hi⟩⟩,
    fun ⟨⟨h,k⟩,le⟩ => ⟨h,k,h.trans (f.grid.bound (D.floor_le.trans hD)).2,
      fun i hi => (le i hi).2⟩⟩

theorem amount_slab {s : Side} (g) {d} (hd : d ∈ Icc 0 (s.width a c)) :
    F.amount r (F.slab s g d) D = m * D.area * (d / s.width a c) := by
  rw [← f.cell_mass hD]
  exact (f.cell_fan hD s).rank (f.cell_rank hD).toIsValOn g hd

theorem amount_rect (g) {y z} (hy : y ∈ Icc 0 a) (hz : z ∈ Icc 0 c) :
    F.amount r (F.rect g y z) D = m * D.area * (y / a * (z / c)) := by
  have h := f.cell_fans hD
  have v := (f.cell_rank hD).toIsValOn
  rw [Grid.amount, f.cell_rect hD, h.right.rank_sup v (h.stable_left ..),
    h.left.rank v g hy, f.cell_mass hD, max_eq_left hz.1, min_eq_left hz.2, mul_assoc]

theorem trial_upper {g s y z} {d : ℝ} (pk : Pack D.band a c d s y z) :
    F.amount r (F.trial g d s y z) D ≤
      m * D.area * (d / a + ∑ i ∈ s, y i / a * (z i / c)) := by
  have h := f.cell_fans hD
  have v := (f.cell_rank hD).toIsValOn
  have mem := h.left.mem g d
  rw [Grid.amount, ← rankGap_of_ge r Grid.onCell_le, f.cell_trial hD]
  refine (v.gap_fmeet_right v.right mem
    (fun i _ => sup_mem_Icc (h.left.mem ..) (h.right.mem ..))).trans ?_
  rw [rankGap_of_ge _ mem.2, h.left.rank v g ⟨pk.d_nonneg,
    pk.d_le.trans (half_le_self f.a_pos.le)⟩, f.cell_mass hD, mul_add, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
  have yn := pk.y_nonneg i hi
  have zp : z i ≤ c :=
    (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le yn)).trans
      ((pk.small _ ⟨le_rfl,D.band.lo_lt_hi.le⟩ i hi).trans
        (cap_lt_horiz (by linarith only [pk.d_le,f.a_pos]) f.c_pos _).le)
  rw [← f.cell_rect hD, rankGap_of_ge r Grid.onCell_le]
  exact (f.amount_rect hD i ⟨yn,(pk.y_le i hi).trans (half_le_self f.a_pos.le)⟩
    ⟨pk.z_nonneg i hi,zp⟩).le

end Regular
end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
