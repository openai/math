module

public import OAI.NumberTheory.Beal.Sensor.Formula
public import OAI.NumberTheory.Beal.Sensor.Raise
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.WindowPrice.Local

/-! Boundedness of the protocol reading's price. -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  (v : FinPlace K) (κ : ℝ) (δ : D → ℝ)

private theorem tap_le_id {Y : Type} {a t : ℝ} (h : a ≤ t) {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) (fun _ => f) : Read L.series (fun _ => A)) ≤
      Read.tap (up t) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  exact World.sees_tap.mpr ⟨hx.assigns, (ht.map (fun _ => f)).cool (by simp [h])⟩

private theorem eventually_list (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) (fun _ => id) := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] with t ht L
    rw [TapList.read_ask]
    exact tap_le_id _ _ ht f
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    rw [TapList.read_add]
    exact sup_le (h₁ L) (h₂ L)

variable [Profiles]

private theorem eventually_slot (i : D) (j : Fin N) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap (up t) (fun _ => id) := by
  obtain ⟨a, ha⟩ :=
    ((P.band i j).window_lid 0 (P.top i j) (δ i + (P.win i).slope v κ)).bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  unfold slot
  refine ((P.win i).read_le_tap_top L ?_).trans (tap_le_id _ _ ht _)
  intro r hr
  specialize ha r ((P.band i j).pos.trans_le hr.1)
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact (le_max_right ..).trans ha

variable [Fintype D] [Costs]

theorem read_bounded (s : J) :
    ∃ M, ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U M := by
  obtain ⟨t, ht, hb, hw⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_list (A := A) v κ (P.tap s)).and
      (eventually_all.mpr fun i => eventually_all.mpr (P.eventually_slot v κ δ i)))).exists
  refine ⟨A.drift (up t), fun L => ?_⟩
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le (hb L) (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · exact hw i j L
  · exact bot_le

variable [Fintype J] {v κ}

theorem cost_eq (L : ScaledModel v κ) :
    const L.U (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  rw [cost, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨M, h⟩ := P.read_bounded v κ δ s
  exact const_st_of_nonneg (Read.cost_nonneg _) (h L)

theorem bounded : P.Bounded := by
  intro v κ δ
  choose M hM using P.read_bounded v κ δ
  refine ⟨∑ s, M s, fun L => (const_le (u := L.U)).mp ?_⟩
  rw [const_abs, cost_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Read.cost_nonneg _), map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L

end OAI.NumberTheory.Beal.WindowPrice.Mux
