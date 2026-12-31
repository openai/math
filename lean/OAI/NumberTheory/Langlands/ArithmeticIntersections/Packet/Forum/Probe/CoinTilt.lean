module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinCharge
public import OAI.NumberTheory.Langlands.PacketSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Tilted seat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum.Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)

/-- A fills all but width s.mass. J complements A, as does X.
The crucial last condition lets A absorb the price of that residual width. -/
structure Tilt (r : ℝ) (s : Strip G) (A J : Cut S) : Prop where
  a : Upright p A
  j' : Upright p J
  flat : (T.gauge j).Flat A
  passive : (T.gauge j).Split J
  rk : J.rk = s.mass
  d : Disjoint J A
  le : J ≤ P.X s ⊔ A
  absorb : (T.gauge j).Budget r (fun W => W.Rect ∧ W.cut (P.X s) ≤ W.cut A)

private theorem shift_tilt {k i : ι} (ek : k < i) (ei : i < j) (r : ℝ)
    (s : Strip G) (hs : s.mass ≤ p.size) (f : Profile G) (hf : f.mass = p.size - s.mass)
    (h : (T.gauge j).Budget r (fun W =>
      W.Rect ∧ W.cut (P.X s) ≤ W.cut (T.slots.atPack p (.single i f)))) :
    P.Tilt r s (T.slots.atPack p (.single i f)) (T.seat p k s) := by
  have m (l) (ne : l ≠ i) := T.slotMDS.atPack_compl p
    (f := .single l s.profile) (g := .single i f)
    (by rw [MP.mass_single, MP.mass_single, Strip.mass_profile, max_eq_left (sub_nonneg.mpr hs), hf])
    (MP.mass_sup_epochs (Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset
      (by simp [ne])))
  have a := T.flat_atPack_single p ei f
  obtain ⟨d, u⟩ := m k ek.ne
  refine ⟨T.mobile.upright .., T.mobile.upright .., a,
    ((T.gauge j).split_axis _).of_slice
      (T.flat_atPack_single p (ek.trans ei) _) ⟨_, a, u, d⟩,
    ?_, d, ?_, h⟩
  · rw [PreForum.seat, T.slotMDS.rk_atPack, MP.mass_single, Strip.mass_profile, min_eq_right hs]
  · exact (T.slots.atPack_le ..).trans (m j ei.ne').2.ge

variable [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]

theorem tilt {r : ℝ} (hr : 0 ≤ r) (e : r < p.size * scale z) :
    ∀ᶠ s in thin z, ∃ A J, P.Tilt r s A J := by
  obtain ⟨i, ei⟩ := exists_lt j
  obtain ⟨k, ek⟩ := exists_lt i
  have q := scale_pos z
  obtain ⟨x, xl, xu⟩ := exists_between ((div_lt_iff₀ q).mpr e)
  obtain ⟨f, hf, rfl⟩ := exists_jordan_mass (G := G) ((div_nonneg hr q.le).trans xl.le)
  have h := P.late_budget ei (Q := fun _ _ => True)
    ((T.bins_late p hf z).mono fun _ _ _ k => k.mono fun _ t => ⟨t, trivial⟩)
    ((div_lt_iff₀' q).mp xl)
  filter_upwards [h, Strip.tendsto_mass_thin z (ge_mem_nhds (sub_pos.mpr xu)),
    Strip.tendsto_mass_thin z (ge_mem_nhds p.size_pos)] with s hs le le'
  change s.mass ≤ p.size - f.mass at le
  obtain ⟨g, _, mg⟩ := exists_jordan_mass (G := G)
    (show 0 ≤ p.size - s.mass - f.mass by linarith only [le])
  refine ⟨_, _, P.shift_tilt ek ei r s le' (f + g)
    (by rw [Profile.mass_add, mg, add_sub_cancel]) (hs.mono fun W w =>
      ⟨w.1, w.2.1.trans (W.cut_mono (T.mono_atPack p
        (Finsupp.single_le_single.mpr le_self_add)))⟩)⟩

end Forum.Probe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
