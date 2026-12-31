module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.Calibrate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSizeFinite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Local criterion to cover a packet by calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable {T : PreForum G ι S} {p : Pack} {c : Cell G} {F : MP G ι}

local notation "seatOf" => T.slots.atPack p

namespace Calibrated

open Langlands

variable (h : T.Calibrated p c) {I : Set ι} {D : Cut S} {ε : ℝ}

private theorem gap_sup {κ : Type} (s : Finset κ) (A : κ → Cut S) (D : Cut S) :
    (s.sup A).gap D ≤ ∑ i ∈ s, (A i).gap D :=
  (Cut.gap_mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).trans
    (Cut.gap_finset_sup s A (fun _ => D))

include h

private theorem pack (B : StripPack G) {j}
    (reach : ∀ k, (seatOf (.single j (B.strip k).profile)).gap D ≤ ε * (B.strip k).mass) :
    (seatOf (.single j B.profile)).gap D ≤ ε * B.profile.mass := by
  have expand (s : Finset B.ι) :
      seatOf (.single j (s.sup fun k => (B.strip k).profile)) =
        s.sup (fun k => seatOf (.single j (B.strip k).profile)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      change seatOf (.single j 0) = ⊥
      rw [Finsupp.single_zero, h.zero]
    | insert _ _ _ ih => rw [Finset.sup_insert, MP.single_sup, h.sup, ih, Finset.sup_insert]
  rw [B.mass_profile, Finset.mul_sum, B.profile_eq_sup, expand]
  exact (gap_sup ..).trans (Finset.sum_le_sum fun k _ => reach k)

private theorem pave [T2Space G]
    (reach : ∀ z, ∀ᶠ s in thin z, s.cell.set ⊆ c.set → ∀ j ∈ I,
      (seatOf (.single j s.profile)).gap D ≤ ε * s.mass) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j ∈ I,
      (seatOf (.single j (c.strip a))).gap D ≤ ε * (c.strip a).mass := by
  obtain ⟨L, r⟩ := c.exists_subdivision (Cell.fine_iff.mpr fun z => eventually_thin.mp (reach z))
  have each (k : L.ι) :
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j ∈ I,
        (seatOf (.single j ((L.part k).strip a))).gap D ≤ ε * ((L.part k).strip a).mass := by
    obtain ⟨δ, hd, t⟩ := Cell.eventually_tiny.mp (r k)
    filter_upwards [Ioo_mem_nhdsGT hd] with a ha
    exact t a ha.1 ha.2 (L.subset k)
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr each] with a ha r j hj
  let B := L.pack (fun _ => a) (fun _ => ha)
  have e : seatOf (.single j B.profile) = seatOf (.single j (c.strip a)) := by
    apply h.eq_of_dist
    rw [MP.dist_single, Profile.dist_eq_zero_iff]
    exact L.pack_ae ha
  have m : B.profile.mass = (c.strip a).mass := integral_congr_ae (L.pack_ae ha)
  rw [← e, ← m]
  exact h.pack B (fun k => r k j hj)

omit h in
theorem strip_zero (c : Cell G) : c.strip 0 = 0 := by
  ext x
  simp [Cell.strip_apply]

private theorem many (L : Finset ι) (a : ℝ)
    (num : L.card * (c.strip a).mass = p.size)
    (reach : ∀ j ∈ L, (seatOf (.single j (c.strip a))).gap D ≤ ε * (c.strip a).mass) :
    p.size ≤ D.rk + ε * p.size := by
  let f : MP G ι := Finsupp.onFinset L (fun i => if i ∈ L then c.strip a else 0)
    (by simp; exact fun _ hi _ => hi)
  have fi (i) (hi : i ∈ L) : f i = c.strip a := ite_eq_left hi
  have fo (i) (hi : i ∉ L) : f i = 0 := ite_eq_right hi
  have supp : f.support ⊆ L := fun i hi => by_contra fun k =>
    Finsupp.mem_support_iff.mp hi (fo i k)
  have mass : f.mass = p.size := by
    rw [MP.mass_eq_sum supp,
      Finset.sum_congr rfl (g := fun _ => (c.strip a).mass) (fun i hi => by rw [fi i hi]),
      Finset.sum_const, nsmul_eq_mul, num]
  have r : (seatOf f).rk = p.size := by
    refine (h.pulse f (fun i => ?_) mass.le).trans mass
    by_cases hi : i ∈ L
    · exact ⟨_, fi i hi⟩
    · exact ⟨0, by rw [fo i hi, strip_zero]⟩
  have g : (seatOf f).gap D ≤ ε * p.size := by
    rw [h.expand f, ← mass, MP.mass_eq_sum le_rfl, Finset.mul_sum]
    refine (gap_sup ..).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [fi i (supp hi)]
    exact reach i (supp hi)
  rw [Cut.gap_eq] at g
  exact r.ge.trans ((Cut.rk_mono le_sup_left).trans (sub_le_iff_le_add'.mp g))

/-- If D nearly covers local probes uniformly,
D fills at least the packet rank. -/
theorem fill [T2Space G] (inf : I.Infinite)
    (reach : ∀ ε : ℝ, 0 < ε → ∀ z, ∀ᶠ s in thin z, s.cell.set ⊆ c.set → ∀ j ∈ I,
      (seatOf (.single j s.profile)).gap D ≤ ε * s.mass) :
    p.size ≤ D.rk := by
  apply le_of_forall_pos_le_add
  intro δ hd
  rw [← div_mul_cancel₀ δ p.size_pos.ne']
  let r := p.size / c.area
  have rp : 0 < r := div_pos p.size_pos c.area_pos
  have t : Tendsto (fun n : ℕ => r / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono fun _ hn => div_pos rp (by exact_mod_cast hn)⟩
  obtain ⟨n, hn, g⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (h.pave (reach _ (div_pos hd p.size_pos))))).exists
  obtain ⟨L, sub, card⟩ := inf.exists_subset_card_eq n
  refine h.many L (r/n) ?_ (fun j hj => g j (sub hj))
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [card, Cell.mass_strip, max_eq_left (div_pos rp np).le, ← mul_div_assoc,
    mul_div_cancel₀ _ np.ne', show r = p.size / c.area from rfl, mul_div_cancel₀ _ c.area_pos.ne']

end Calibrated
end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
