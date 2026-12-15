module

public import OAI.NumberTheory.Beal.Calibration.SweepInstantiate
public import OAI.NumberTheory.Beal.WindowPrice.System
import OAI.NumberTheory.Beal.Calibration.SweepDither
import OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
import OAI.NumberTheory.Beal.Packet.Laws

public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

variable {g : Rate} {v : FinPlace K}

/-- The rebate part of the estimate: saturated tags and affordable
markers supplying them. -/
@[expose] def TagEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K}
    (_ : PrimeOK g v) (_ : v.abv (discr K) = 1)
    {κ : ℝ} (_ : 0 < κ) (L : ScaledModel v κ),
    ∃ t : s.Tags L.series,
      t.Valid (tile v) (g.r 12000) ∧
      t.markers = (s.P.markers s.slots s.top).read L

variable [Fintype A]
variable {κ : ℝ} {s : SweepData K q A J}

private theorem raw_read (s : SweepData K q A J) (L : ScaledModel v κ) :
    (s.P.taps s.B s.h).read L = s.raw L.series := by
  simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
  rfl

private theorem pure (s : SweepData K q A J) : s.test.Pure :=
  (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure⟩

private theorem st_le_sub {ι : Type} {u : Ultrafilter ι}
    {x : Asymptotic u} {a b : ℝ} (hx : 0 ≤ x)
    (h : x + Asymptotic.const u a ≤ Asymptotic.const u b) :
    Asymptotic.st x + a ≤ b := by
  rw [← le_sub_iff_add_le, ← map_sub] at h
  rwa [← le_sub_iff_add_le, ← Asymptotic.const_le (u := u), Asymptotic.const_st_of_nonneg hx h]

variable [DecidableEq A] [Nonempty A] [Fintype J]

private theorem warm_bound
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1)
    (hk : 0 < κ) (L : ScaledModel v κ) :
    L.testPrice.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  obtain ⟨c, e, hc, herr, hb⟩ := hn s hs hp L.series
  obtain ⟨t, ht, hm⟩ := ht s hs hp hu hk L
  have hd := Tags.dither hs ht hb le_rfl
  rw [hm, ← raw_read, ← Test.read_add] at hd
  refine (dither_testPrice hs hs.base_le_top ?_ hc (st_le_sub (Read.cost_nonneg _) hd)).trans
    (add_le_add le_rfl herr)
  exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])

private theorem cold_bound (S : WindowPrice.System K)
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1) :
    S.C.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  apply (div_le_iff₀ hd).mpr
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ)) ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hb : (S.W v κ).cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred + g.r 7500 := by
    transfer_price S.W_transfer v hk
    exact warm_bound hn ht hs hp hu hk
  exact (sub_le_sub_left ((div_le_iff₀ hd).mp hb) _).trans (S.pf_single v hk s.pure)

/-- Reduction of the cold sweep bound to tag and noise estimates. -/
theorem sweepUpper_of_estimates (S : WindowPrice.System K)
    (hn : ∀ᶠ g in atTop, NoiseEstimate K g)
    (ht : ∀ᶠ g in atTop, TagEstimate K g) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [hn, ht, prime_unramified K] with g hn ht hp
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  exact cold_bound S hn ht hs hp hu

end SweepData
end OAI.NumberTheory.Beal.Calibration
