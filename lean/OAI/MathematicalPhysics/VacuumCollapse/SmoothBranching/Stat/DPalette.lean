module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Backstage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
import Mathlib.Data.ZMod.Basic

/-!
# Reserving noise for echoes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open Ultra Micro

section
variable {Ω I : Type} [Finite Ω] {d : Dye Ω} {s : Set I} {T : Op Ω I}

theorem Tag.bd (h : Tag d s T) : Bd 1 1 T 1 := by
  refine ⟨zero_le_one, fun {x r} hx => .of_dual fun y _ hy => ?_⟩
  have fs (z : Arr Ω) : FinSupp z := Set.toFinite _
  rw [← conj_pair, ← (fs x).pair_adj, conj_pair]
  refine Ball.pair_le ?_ hx
  rw [inv_one]
  refine ((fs _).fits _).ball_iff_wpair.mpr ⟨zero_le_one, ?_⟩
  rw [wpair_one, (fs _).pair_adj, ← LinearMap.comp_apply, h.white]
  have pb := (bd_projOp (1⁻¹) s).ap hy
  exact (Complex.re_le_norm _).trans (by simpa using pb.pair_le (by rwa [inv_one] at hy))

end

variable [Freq]
local notation "N" => Freq.N

/-- Allocate independent tags under a total size condition. -/
theorem reserve_tags (side : Bool) {J I : Hy Type} {s : Family (Set I)}
    (hJ : Ev (Finite J)) (hs : Ev s.Finite)
    (h : ↑(Nat.card J) * ↑s.ncard ≺ₛ N ^ 12) :
    ∃ (d : Family (J → Dye NoiseSlot)) (T : Family (J → Op NoiseSlot I)),
      Ev ((∀ j, Tag (d j) s (T j)) ∧
        (∀ j ω, ω ∈ (d j).labels → ω.1 = side) ∧
        Pairwise (fun j k => Disjoint (d j).labels (d k).labels)) := by
  let pool : Family (Set NoiseSlot) := {ω | ω.1 = side}
  have pool_card [UIdx] : pool.ncard = ⌈N ^ 12⌉₊ + 1 := by
    let e : pool ≃ Fin _ := ⟨fun ω => ω.val.2, fun k => ⟨(side,k), rfl⟩,
      fun ω => Subtype.ext (Prod.ext (Eq.symm ω.property) rfl), fun _ => rfl⟩
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_congr e
  have hb : ↑(Nat.card J) * ↑s.ncard * 4 ≺ₛ N ^ 12 := by fgrow [h]
  have he : Ev (↑(Nat.card J) * ↑s.ncard * 4 ≤ N ^ 12) := by
    by_contra hn
    exact hb (.of_le (.of_forall (show 0 ≤ N^12 by positivity))
      ((ev_not.mpr hn).mono fun hn => le_of_not_ge hn))
  have ha : Ev (∃ (d : J → Dye NoiseSlot) (T : J → Op NoiseSlot I),
      (∀ j, Tag (d j) s (T j)) ∧
      (∀ j ω, ω ∈ (d j).labels → ω.1 = side) ∧
      Pairwise (fun j k => Disjoint (d j).labels (d k).labels)) := by
    filter_upwards [hJ, hs, he] with i hJ hs he
    have hj : Nat.card J * s.ncard * 4 ≤ pool.ncard := by
      rw [pool_card]
      apply Nat.le_succ_of_le
      exact_mod_cast he.trans (Nat.le_ceil (N ^ 12))
    obtain ⟨d, T, ht, hs, hp⟩ := exists_tags J hs (Set.toFinite _) hj
    exact ⟨d, T, ht, fun j _ hw => hs j hw, hp⟩
  obtain ⟨d,h⟩ := ev_exists'.mp ha
  exact ⟨d, ev_exists'.mp h⟩

namespace D
open scoped Ultra.Grow

structure Palette (Ω I : Type) where
  dye : ℤ → Dye Ω
  tag : ℤ → Op Ω I

structure Palette.Ok {Ω I : Type} (P : ℕ) (s : Set I) (pool : Set Ω)
    (p : Palette Ω I) : Prop where
  tags (j) : Tag (p.dye j) s (p.tag j)
  reserve (j) : (p.dye j).labels ⊆ pool
  disjoint (j k : ℤ) : ¬ (P : ℤ) ∣ 2 * (j - k) → Disjoint (p.dye j).labels (p.dye k).labels
  echo (k : ℤ) : (P : ℤ) ∣ k → ∀ j, p.tag (k + j) = p.tag j

variable {K : Hy (Set Core)} {P : Hy ℕ}

theorem Regime.palette (h : Regime K P) {I : Hy Type} {s : Family (Set I)}
    (hs : Ev s.Finite) (hc : ↑s.ncard ≺ₛ N ^ 12) :
    ∃ p : Family (Palette NoiseSlot I), Ev (p.Ok P s {ω | ω.1 = false}) := by
  have hp : Ev (P ≠ 0) := h.huge.one_lt.mono fun hz he => by
    rw [he, Nat.cast_zero] at hz; norm_num at hz
  have hfin : Ev (Finite (ZMod P)) := hp.mono fun hn => by
    have : NeZero P := ⟨hn⟩
    infer_instance
  have hz : Ev ((Nat.card (ZMod P) : ℝ) = P) := hp.mono fun hn => by
    have : NeZero P := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨d, T, ha⟩ := reserve_tags false hfin hs (by fgrow [hc, hz, h.small])
  refine ⟨⟨fun j => d j, fun j => T j⟩, ?_⟩
  filter_upwards [ha] with _ ha
  obtain ⟨ht, hr, hd⟩ := ha
  refine ⟨fun j => ht _, fun j _ => hr _ _, fun j k hjk => hd ?_, fun k hk j => ?_⟩
  · intro e
    apply hjk
    apply dvd_mul_of_dvd_right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, e, sub_self]
  · change T _ = T _
    rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hk, zero_add]

theorem Regime.span [Later] (h : Regime K P) {c : Hy Chart} (hc : Chart.Valid c) :
    Ev (4*c.span < (P:ℤ)) := by
  have he : Ev (4*(c.span:ℝ) < (P:ℝ)) := by
    ugrow [h.size, sharp_huge Later.huge.log, hc.dSize, hc.span_size]
  filter_upwards [he] with _ hi
  exact_mod_cast hi

theorem Regime.apart_window [Later] (h : Regime K P) {c : Hy Chart} (hc : Chart.Valid c) :
    Ev (∀ j, Backstage.Apart P (c.window j)) :=
  (h.span hc).mono Backstage.apart_window

theorem Regime.apart_rows [Later] (h : Regime K P) {c : Hy Chart} (hc : Chart.Valid c) :
    Ev (∀ x, Backstage.Apart P (c.rowsAt x)) :=
  D.apart_rows hc (h.span hc)

end D

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
