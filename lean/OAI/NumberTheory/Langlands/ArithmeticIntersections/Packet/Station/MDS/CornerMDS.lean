module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Fresh unit packets are equipartition corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

open Corner
open scoped ENNReal
namespace MDS

open Langlands

variable {A : Station G ι K} (m : A.MDS) (n : ℕ)

local notation "sx" => A.slot n
local notation "D" => stationSize n

private theorem bound (n : ℕ) : 1 ≤ stationSize n := by
  unfold stationSize; exact_mod_cast (show 1 ≤ max 2 n by omega)

include m

theorem full {x : MP G ι} (h : x.mass = D) : sx x = ⊤ := by
  by_contra hn
  have := mul_lt_mul_of_pos_left ((K.sys _).strict (lt_top_iff_ne_top.mpr hn)) (stationSize_pos n)
  rw [m.len, (K.sys _).len_one, h, min_self, mul_one] at this
  exact lt_irrefl _ this

theorem disj {x y : MP G ι} (e : x + y = x ⊔ y) (h : x.mass + y.mass ≤ D) :
    Disjoint (sx x) (sx y) := by
  rw [disjoint_iff]
  by_contra hn
  have hi := mul_lt_mul_of_pos_left
    ((K.sys _).strict (bot_lt_iff_ne_bot.mpr hn)) (stationSize_pos n)
  rw [RawPP.Length.bot, mul_zero] at hi
  have el := congrArg (D * ·) ((K.sys _).len.sup_add_inf (sx x) (sx y))
  have hx : x.mass ≤ D := (le_add_of_nonneg_right (MP.mass_nonneg y)).trans h
  have hy : y.mass ≤ D := (le_add_of_nonneg_left (MP.mass_nonneg x)).trans h
  rw [mul_add, mul_add, ← m.sup, ← e, m.len, m.len, m.len, MP.mass_add,
    min_eq_right h, min_eq_right hx, min_eq_right hy] at el
  exact (add_lt_add_right hi (x.mass + y.mass)).ne (by rw [el, add_zero])

variable [NoMinOrder ι] [T2Space G] (i : ι)

omit m in
theorem reserve (x y : MP G ι) {a : ℝ} (ha : 0 ≤ a) :
    ∃ z : MP G ι, (∀ j ∈ z.support, j < i) ∧ z.mass = a ∧ x + z = x ⊔ z ∧ y + z = y ⊔ z := by
  obtain ⟨f,_,hf⟩ := exists_jordan_mass (G := G) ha
  obtain ⟨k,hk,h₀⟩ := (Set.Iio_infinite i).exists_notMem_finset (x.support ∪ y.support)
  rw [Finset.mem_union, not_or] at h₀
  have e (b : MP G ι) (hb : k ∉ b.support) :
      b + Finsupp.single k f = b ⊔ Finsupp.single k f := by
    simp at hb
    ext1 j
    rcases eq_or_ne k j with rfl | h
    · simp [hb]
    · simp [h]
  refine ⟨_,fun j hj => ?_, (MP.mass_single k f).trans hf, e x h₀.1, e y h₀.2⟩
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]
  exact hk

local notation "g" => A.gauge i (stationWord n)

theorem complement (x y : MP G ι) (e : x.mass = y.mass) (hx : x.mass ≤ D) :
    ∃ z : MP G ι, g (sx z) = 0 ∧ IsCompl (sx x) (sx z) ∧ IsCompl (sx y) (sx z) := by
  obtain ⟨z,hz,hzm,h₁,h₂⟩ := reserve i x y (sub_nonneg.mpr hx)
  have aux (b : MP G ι) (hb : b.mass = x.mass) (he : b + z = b ⊔ z) : IsCompl (sx b) (sx z) := by
    have hd : b.mass + z.mass = D := by rw [hb,hzm,add_sub_cancel]
    refine ⟨m.disj n he hd.le, ?_⟩
    rw [codisjoint_iff, ← m.sup, ← he]
    exact m.full n ((MP.mass_add ..).trans hd)
  exact ⟨z,m.flat n i z hz,aux x rfl h₁,aux y e.symm h₂⟩

theorem equal {v : P K (stationWord n) → ℝ≥0∞} (hv : Additive g v) {x y}
    (hx : g (sx x) = 0) (hy : g (sx y) = 0)
    (e : x.mass = y.mass) (hb : x.mass ≤ D) :
    v (sx x) = v (sx y) := by
  obtain ⟨z,hz,h₁,h₂⟩ := m.complement n i x y e hb
  apply (ENNReal.add_left_inj (hv.finite (sx z))).mp
  rw [← hv.add h₁.disjoint hx hz, ← hv.add h₂.disjoint hy hz, h₁.sup_eq_top, h₂.sup_eq_top]

private theorem multiple {v : P K (stationWord n) → ℝ≥0∞} (hv : Additive g v) {x}
    (hx : g (sx x) = 0) (e : x.mass = 1) (k : ℕ) (hk : k ≤ max 2 n) :
    ∃ y : MP G ι, y.mass = k ∧ g (sx y) = 0 ∧ v (sx y) = k * v (sx x) := by
  induction k with
  | zero =>
    refine ⟨0,by simp,by rw [m.zero, RawPP.Height.bot],?_⟩
    rw [m.zero, Nat.cast_zero, zero_mul]
    apply (ENNReal.add_left_inj (hv.finite ⊥)).mp
    rw [zero_add, ← hv.add disjoint_bot_left (RawPP.Height.bot _) (RawPP.Height.bot _), sup_bot_eq]
  | succ k ih =>
    obtain ⟨y,ym,yf,yv⟩ := ih (by omega)
    obtain ⟨z,hz,zm,h,_⟩ := reserve i y y zero_le_one
    have zf := m.flat n i z hz
    have zv := m.equal n i hv hx zf (e.trans zm.symm) (e.le.trans (bound n))
    have hd : y.mass + z.mass = k.succ := by rw [ym,zm,Nat.cast_succ]
    refine ⟨y+z,(MP.mass_add ..).trans hd,?_,?_⟩
    · have hh := (g).submod (sx y) (sx z)
      rw [yf,zf,add_zero] at hh
      rw [h,m.sup]
      exact nonpos_iff_eq_zero.mp (le_self_add.trans hh)
    · have hj := m.disj n h (hd.le.trans (Nat.cast_le.mpr hk))
      rw [h,m.sup,hv.add hj yf zf,yv,← zv,Nat.cast_succ,add_mul,one_mul]

/-- A corner given by any flat unit slot. -/
def piece {x} (hx : g (sx x) = 0) (e : x.mass = 1) : Piece g where
  n := max 2 n
  cell := sx x
  len := (m.len n x).trans (by rw [e, min_eq_right (bound n)])
  flat := hx
  average v hv := by
    obtain ⟨y,ym,_,yv⟩ := m.multiple n i hv hx e (max 2 n) le_rfl
    rw [← yv, m.full n ym]

end MDS
end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
