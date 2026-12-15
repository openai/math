module

public import OAI.NumberTheory.Beal.Calibration.SweepReduction
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Packet.Bounds

public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep WindowPrice

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable (r : L.SweepPack s.P.angle.cut (span g) (g.r 12000))

private def tags : s.Tags L.series where
  N := r.N
  probe j := r.jet (s.reb j).slot
  markers := (s.P.markers s.slots s.top).read L

private def slotEmb (hs : s.Valid g) : J ↪ Slot K :=
  ⟨fun j => (s.reb j).slot, hs.slot_injective⟩

private theorem joint (hs : s.Valid g) (a : A) :
    (s.atomTap (tile v) L.series ⊔ (tags r).single (tile v) (g.r 12000) a).cost =
      (s.atomTap (tile v) L.series).cost +
        Asymptotic.const L.U (s.P.angle.ω *
          ∑ j ∈ s.labels a, 2 * (s.band j).len * (g.r 12000 - s.base)) := by
  let b := (s.labels a).map (slotEmb hs)
  have hle : ∀ i ∈ b, i.band ≤ span g := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hs.slot_le j
  have hd : (b : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) := by
    intro i hi j hj hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
    exact hs.slot_disjoint (fun hij => hne (congrArg _ hij))
  have h := r.joint (tile v).play (ModO.modO_rep _) hle hd hs.base_nonneg hs.base.2
  simp only [b, Finset.sup_map, Finset.sum_map, Angle.cut_J,
    Angle.mass_mid, mul_assoc] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  exact h

private theorem tags_valid (hs : s.Valid g)
    (hm : ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost)) :
    (tags r).Valid (tile v) (g.r 12000) where
  markers := hm
  supply {W x} hx {a j} ha {d} hd i := by
    have hread := (s.P.sees_markers).mp hx
    have hmem : (s.reb j).slot ∈ s.slots a := by
      rw [hs.slots_eq]
      exact Multiset.mem_sum.mpr ⟨j, ha, by simp⟩
    have hfeed := s.P.feeds_out x a
      (show 4 * d ≤ s.top from le_trans (by gcongr; exact hd.2) hs.spacious)
      (hread.2 a _ hmem) i
    exact r.supply _ hfeed (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  joint := joint r hs
  ceil j _ hd := r.ceil _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  stable j _ hd a := r.stable _ a (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  defect j d hd := by
    refine (r.defect _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2 le_rfl).le.trans ?_
    simp [band, mul_assoc]

private theorem marker_bound [L.WindowLaws] (hs : s.Valid g) :
    ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost) := by
  refine Read.UB.bound (Read.UB.mono ?_ le_rfl (s.P.read_markers_le_tap L s.slots))
  simp only [hs.markers_eq, Test.read_sum, markerCost, Finset.mul_sum,
    map_sum, ← mul_assoc]
  exact Read.ub_finset_sup fun _ _ =>
    Read.ub_finset_sup fun _ _ => s.P.read_marker_ub L _ _ hs.base_le_top

theorem tagEstimate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (g : Rate) : TagEstimate K g := by
  intro q A J _ _ _ s hs v hp hu κ hk L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut (span g) (span_simple hp)
    (g.r 12000) (g.r_pos _)
  exact ⟨tags r, tags_valid r hs (marker_bound hs), rfl⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration
