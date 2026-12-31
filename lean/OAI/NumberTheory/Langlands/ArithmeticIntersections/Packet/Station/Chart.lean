module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic

/-!
# Quotient chart calculations and a.e. congruence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

namespace MDS

variable {A : Station G ι K} (m : A.MDS) (n : ℕ)

include m

theorem mono : Monotone (A.slot n) := fun f g h => by
  rw [← sup_eq_right, ← m.sup, sup_of_le_right h]

theorem same_of_le {f g : MP G ι} (h : f ≤ g) (e : f.mass = g.mass) :
    A.slot n f = A.slot n g := by
  by_contra hn
  have := mul_lt_mul_of_pos_left
    ((K.sys _).strict (lt_of_le_of_ne (m.mono n h) hn)) (stationSize_pos n)
  rw [m.len, m.len, e] at this
  exact lt_irrefl _ this

open _root_.MeasureTheory in
theorem ae {f g : MP G ι} (h : ∀ i, (f i).toFun =ᵐ[kappa G] (g i).toFun) :
    A.slot n f = A.slot n g := by
  have key {x y : MP G ι} (e : ∀ i, (x i).toFun =ᵐ[kappa G] (y i).toFun) :
      A.slot n (x ⊔ y) = A.slot n y := by
    refine (m.same_of_le n le_sup_right ?_).symm
    have hz : (x - y).mass = 0 :=
      Finset.sum_eq_zero fun i _ => (Profile.mass_sub_eq_zero_iff _ _).mpr (e i).le
    rw [MP.mass_sup, hz, zero_add]
  exact (key (fun i => (h i).symm)).symm.trans (by rw [sup_comm, key h])

theorem zero : A.slot n 0 = ⊥ := by
  by_contra hn
  have := mul_lt_mul_of_pos_left
    ((K.sys _).strict (bot_lt_iff_ne_bot.mpr hn)) (stationSize_pos n)
  simp [m.len] at this

theorem flat (i : ι) (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) :
    A.gauge i (stationWord n) (A.slot n b) = 0 := by
  classical
  suffices ∀ (s : Finset ι) (x : MP G ι), x.support ⊆ s → (∀ j ∈ s, j < i) →
      A.gauge i (stationWord n) (A.slot n x) = 0 from this b.support b (by rfl) hb
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx _
    have : x = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hx)
    simp [this, m.zero]
  | @insert j s hj ih =>
    intro x hx he
    have hi := ih (x.erase j) (by
      rw [Finsupp.support_erase]
      exact (Finset.erase_subset_erase j hx).trans (by simp [hj]))
      (fun k hk => he k (Finset.mem_insert_of_mem hk))
    have e : x = (x.erase j) ⊔ Finsupp.single j (x j) := by
      ext1 k
      obtain rfl | h := eq_or_ne k j <;> simp [*]
    have hm := (A.gauge i (stationWord n)).submod (A.slot n (x.erase j))
      (A.slot n (Finsupp.single j (x j)))
    rw [hi, A.fresh n _ (he j <| Finset.mem_insert_self ..), add_zero,
      ← m.sup, ← e] at hm
    exact le_antisymm ((le_self_add).trans hm) bot_le

end MDS

open scoped ENNReal

variable [T2Space G]

set_option backward.isDefEq.respectTransparency.types false in
theorem formula_of_cost [NoMinOrder ι] {A : Station G ι K} (m : A.MDS) (T : K.Stabilization)
    {h : ℝ → Profile G → ℝ≥0∞} {E : (TimeGroup G → ℝ) → ℝ≥0∞}
    (affine : HasAffineHeight h E) (energy : IsEnergy E)
    (cost : ∀ (i : ι) (p : Pack), 2 ≤ p.level →
      ∀ b : MP G ι, (∀ j ∈ b.support, j < i) → ∀ f : Profile G,
      ENNReal.ofReal (stationSize p.level) *
        T.gauge (A.gauge i) (A.placed T p (b + Finsupp.single i f)) =
      h (stationSize p.level - b.mass) f) :
    A.Formula T h E := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cost, affine, energy⟩
  · intro i w _
    obtain ⟨n, hn⟩ := exists_nat_gt w
    let p : Pack := ⟨max 2 n, default⟩
    have hw : w ≤ stationSize p.level :=
      hn.le.trans (Nat.cast_le.mpr ((le_max_right 2 n).trans (le_max_right ..)))
    obtain ⟨f, _, hf⟩ := exists_jordan_mass (G := G) (sub_nonneg.mpr hw)
    obtain ⟨j, hj⟩ := exists_lt i
    refine ⟨p, Finsupp.single j f, le_max_left .., fun l hl => ?_, by rw [MP.mass_single, hf]; ring⟩
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
  · intro p b f
    exact (T.put_le_put ..).mpr (m.mono _ le_self_add)
  · intro p b f g
    have add : b + (f ⊔ g) = (b + f) ⊔ (b + g) := by
      ext
      simp [add_sup]
    simp only [placed, add, m.sup, RawPP.Hom.app_sup]
  · intro p b hb
    rw [T.space.len_one, placed, T.len_put, mul_sub, mul_one, m.len, min_eq_right hb]
  · intro p b hb f
    simp only [placed, T.len_put, mul_sub, m.len, min_eq_right hb, MP.mass_add]
    rw [← min_sub_sub_right, add_sub_cancel_left]
  · intro i p b hb
    exact le_antisymm ((T.upper ..).trans (m.flat _ i b hb).le) bot_le

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
