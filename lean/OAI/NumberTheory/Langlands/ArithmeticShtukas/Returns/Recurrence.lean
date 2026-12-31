module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous returns by common-time rounding

Planned use: donor comparison (`price:donors`), possibly extreme detection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns

open Filter Topology

abbrev I := ℕ × ℕ
def frame : UFrame I := UFrame.omega.prod UFrame.omega
def time (i : I) : ℝ := i.2 - (i.1 : ℝ)

lemma tendsto_time : Tendsto time frame.f atTop := by
  rw [tendsto_atTop]
  intro b
  rw [frame, UFrame.eventually_prod]
  apply Eventually.of_forall
  intro m
  obtain ⟨n, hn⟩ := exists_nat_ge (b + m)
  apply UFrame.omega_le_atTop
  filter_upwards [eventually_ge_atTop n] with k hk
  exact le_sub_iff_add_le.mpr (hn.trans (Nat.cast_le.mpr hk))

variable {p : ℝ}

/-- Number of returns of period p. -/
def laps (p : ℝ) (i : I) : ℤ :=
  ⌊i.2 / p⌋ - ⌊i.1 / p⌋

private lemma fst_lim {Y : Type*} {g : ℕ → Y} {f : Filter Y}
    (h : Tendsto g UFrame.omega.f f) : Tendsto (fun i => g i.1) frame.f f :=
  h.comp (UFrame.omega.prodFst UFrame.omega).tendsto

private lemma snd_lim {Y : Type*} {g : ℕ → Y} {f : Filter Y}
    (h : Tendsto g UFrame.omega.f f) : Tendsto (fun i => g i.2) frame.f f :=
  h.comp (UFrame.omega.prodSnd UFrame.omega).tendsto

lemma tendsto_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (x : G) (p : ℝ) :
    Tendsto (fun i => x ^ laps p i) frame.f (𝓝 1) := by
  let g (n : ℕ) := x ^ ⌊n / p⌋
  let y := (UFrame.omega.ultra.map g).lim
  have h : Tendsto g UFrame.omega.f (𝓝 y) :=
    (UFrame.omega.ultra.map g).le_nhds_lim
  simpa only [laps, g, zpow_sub, mul_inv_cancel] using (snd_lim h).mul (fst_lim h).inv

lemma tendsto_laps_mul_sub (hp : 0 < p) :
    Tendsto (fun i => laps p i * p - time i) frame.f (𝓝 0) := by
  let g (n : ℕ) := ⌊n / p⌋ * p - n
  have hg (n : ℕ) : g n ∈ Set.Icc (-p) 0 := by
    refine ⟨?_, sub_nonpos.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))⟩
    have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (n / p))
    dsimp only [g]
    linarith
  obtain ⟨y, _, h⟩ := (isCompact_iff_ultrafilter_le_nhds'.mp
    (show IsCompact (Set.Icc (-p) 0) from isCompact_Icc))
    (UFrame.omega.ultra.map g) (Eventually.of_forall hg : ∀ᶠ n in UFrame.omega.f, _)
  change Tendsto g UFrame.omega.f (𝓝 y) at h
  rw [← sub_self y]
  convert (snd_lim h).sub (fst_lim h) using 1
  ext i
  simp only [laps, time, Int.cast_sub, g]
  ring

lemma tendsto_laps (hp : 0 < p) : Tendsto (laps p) frame.f atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [tendsto_time.eventually (eventually_ge_atTop (k*p + 1)),
    (tendsto_laps_mul_sub hp).eventually (le_mem_nhds (show (-1:ℝ) < 0 by norm_num))]
    with i ht hi
  rw [← Int.cast_le (R := ℝ), ← mul_le_mul_iff_of_pos_right hp]
  change -1 ≤ laps p i * p - time i at hi
  linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns
