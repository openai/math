module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Grow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

/-- Route with matched job totals, redemption stock and few fast steps,
from cheap initial cargo (see `budget`). -/
structure Schedule (r : B.Play) where
  units : ℕ
  large : P.s.G^8 ≤ units
  few : units ≤ P.s.G^9
  runs : ℕ
  runs_le : runs ≤ P.s.l^2
  last : P.Cargo
  route : r.Route (r.start units) last units units runs
  due : units • r.due ≤ last

private theorem level (P : Palette) :
    ∃ n ≤ P.s.J, P.s.G^8 ≤ 2^n ∧ 2^n ≤ 2 * P.s.G^8 := by
  have h := (show P.s.G^8 ≤ P.s.M by pay).trans P.s.M_le
  generalize P.s.J = j at h ⊢
  induction j with
  | zero =>
    exact ⟨0,le_rfl,h,by rw [pow_zero]; pay⟩
  | succ j ih =>
    by_cases g : P.s.G^8 ≤ 2^j
    · obtain ⟨n,l,e⟩ := ih g
      exact ⟨n,Nat.le_succ_of_le l,e⟩
    · exact ⟨_,le_rfl,h,by rw [pow_succ]; omega⟩

/-- Use growth to reach order G^8 or more units in at most J stages. -/
theorem schedule (r : B.Play) : Nonempty (Schedule r) := by
  obtain ⟨n,le,lo,up⟩ := level P
  obtain ⟨u,e,m,ge,route⟩ := r.stages n
  exact ⟨⟨u,by pay [lo,e],by pay [up,e],_,by pay [le],m,route,
    le_add_self.trans ge⟩⟩

namespace Schedule

variable (s : Schedule r)

abbrev first := r.start s.units

/-- Total basket copies. -/
def mass := s.units * stride P

/-- Total bulk: expense/error scale for the execution. -/
def tank := s.mass * r.bulk

theorem mass_le : s.mass ≤ P.s.T^15 := by
  unfold mass stride; pay [s.few]

theorem mass_ge : P.s.T^12 ≤ s.mass := by
  unfold mass stride; pay [s.large]

theorem tank_ge : (P.s.T : ℝ)^12 ≤ s.tank := by
  unfold tank
  pay (products := 2) [s.mass_ge,r.bulk_one]

theorem tank_le : s.tank ≤ (P.s.T : ℝ)^20 := by
  unfold tank
  pay (products := 2) [s.mass_le,r.bulk_high]

theorem dues : s.mass • r.lots ≤ s.last := by
  rw [mass,mul_smul]; exact s.due

theorem forces_step : 0 < s.units := by pay [s.large]

theorem on : B.On s.first :=
  (((r.unload_on _).copies _).add ((r.unload_on _).copies _)).add
    ((((r.demand_on.copies _).sub r.deficit_le).copies _).copies _)

theorem fuel : s.units • r.injection ≤ s.mass • r.demand := by
  rw [mass,stride,mul_smul,mul_smul]
  exact nsmul_le_nsmul_right (nsmul_le_nsmul_right r.deficit_le _) _

theorem card : s.first.card ≤ P.s.T^25 := by
  have f := Multiset.card_le_card s.fuel
  unfold first start seed stride
  rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul]
  refine (add_le_add le_rfl f).trans ?_
  rw [Multiset.card_nsmul]
  pay (products := 2) [r.unload_card false,r.unload_card true,s.mass_le,r.demand_card]

theorem route_card {b i j k} (p : r.Route s.first b i j k)
    (hi : i ≤ s.units) (hj : j ≤ s.units) :
    b.card ≤ P.s.T^30 := by
  pay [p.card,hi,hj,s.few,s.card] unfold [stride]

theorem seed_vol : volume (r.seed false + r.seed true) ≤ s.tank / (P.s.G : ℝ)^8 := by
  rw [seed,seed,← smul_add,map_nsmul,nsmul_eq_mul]
  unfold tank mass stride
  pay (products := 2) [r.unloads,s.large,r.bulk_nn]

theorem vol : volume s.first ≤ 2 * s.tank := by
  have f := volume_mono s.fuel
  have t : volume (s.mass • r.demand) ≤ s.tank := by
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left r.demand_vol (Nat.cast_nonneg _)
  rw [first,start,map_add]
  pay [f,t,s.seed_vol,s.tank_ge]

/-- Initial stock respects the debt budget with a little extra for seeds. -/
theorem budget :
    dot P.credit s.first ≤ s.mass * r.burden + s.tank / (P.s.G : ℝ)^5 := by
  have e : dot P.credit (s.units • r.injection) = s.mass * r.burden := by
    rw [mass,stride,injection,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,r.deficit_price]
    pay
  rw [first,start,map_add,e]
  pay [dot_credit (r.seed false + r.seed true),s.seed_vol]

end Schedule
end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
