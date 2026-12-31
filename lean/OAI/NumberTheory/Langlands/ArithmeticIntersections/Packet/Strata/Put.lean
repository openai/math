module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Single slot lemmas for strata
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
  {ι : Type} [LinearOrder ι] {T : Stage G ι S}
open _root_.MeasureTheory TimeGroup Filter Topology
variable (T) (p : Pack)

def put (i : ι) (f : Profile G) := T.slot p (.single i f)

theorem put_sup (i : ι) (f g) :
    put T p i (f ⊔ g) = put T p i f ⊔ put T p i g := by
  unfold put; rw [MP.single_sup, T.mds.sup]

theorem put_mono (i : ι) : Monotone (put T p i) :=
  fun _ _ h => sup_eq_right.mp (by rw [← put_sup, sup_eq_right.mpr h])

theorem put_len (i : ι) (f) :
    p.size * S.len (put T p i f) = min p.size f.mass := by
  rw [put, T.mds.len, MP.mass_single]

theorem put_zero (i : ι) : put T p i 0 = ⊥ := by
  rw [put, Finsupp.single_zero, T.mds.zero]

theorem put_full (i : ι) (f) (h : p.size ≤ f.mass) : put T p i f = ⊤ :=
  T.mds.full p S.len_one (by rwa [MP.mass_single])

theorem put_congr (i : ι) {f g} (h : f ≤ g) (hm : f.mass = g.mass) :
    put T p i f = put T p i g :=
  S.strict.eq_of_le (put_mono T p i h)
    ((mul_le_mul_iff_right₀ p.size_pos).mp (by rw [put_len, put_len, hm]))

theorem put_join (i : ι) {K : Type} (s : Finset K) (f : K → Profile G) :
    put T p i (s.sup f) = s.sup (fun k => put T p i (f k)) := by
  classical
  induction s using Finset.induction with
  | empty => exact put_zero T p i
  | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, put_sup, ih]

theorem put_pack (i : ι) (B : StripPack G) :
    put T p i B.profile = Finset.univ.sup (fun k => put T p i (B.strip k).profile) := by
  rw [B.profile_eq_sup, put_join]

theorem pack_len_sum (i : ι) (B : StripPack G) (h : B.profile.mass ≤ p.size) :
    S.len (put T p i B.profile) = ∑ k, S.len (put T p i (B.strip k).profile) := by
  apply mul_left_cancel₀ p.size_pos.ne'
  rw [put_len, min_eq_right h, Finset.mul_sum, B.mass_profile]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [put_len, min_eq_right]
  · rfl
  · apply le_trans _ h
    exact Profile.mass_le_mass (by
      rw [B.profile_eq_sup]
      exact Finset.le_sup (f := fun i => (B.strip i).profile) (Finset.mem_univ k))

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
