module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Altimeter
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ladder
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow

/-!
# Outpost seams thick on paired bands

Geometry and repricing for moving backwards on such a seam.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc


open ENV Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable (K) in
structure Outpost where
  e : Seam K
  l : ℝ
  h : ℝ
  b : ℝ
  card : Postcard e
  pos : 0 < b
  sash : e.Sash l h b

abbrev spanRatio : ℝ := 101/100

theorem outpost (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {u v c a}
    (hu : 0 < u) (hv : v ≤ spanRatio * u) (hc : 0 < c) (ha : 0 < a) :
    ∃ P : Outpost K, Aglow.Thick P.e a u v c (spanRatio*c) := by
  let d := a * (spanRatio * u)
  have hd : 0 < d := by unfold d spanRatio; positivity
  obtain ⟨L⟩ := lookout K hu hv hc hd.le
  have half := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  let P : Outpost K := {
    e := L.p
    l := L.l
    h := L.l+1/25
    b := d
    card := by
      refine ⟨L.l,d,L.nn,by linarith,by linarith,by linarith,L.bound,?_⟩
      intro z hz
      obtain ⟨i,j⟩ := L.short z hz
      exact ⟨by linarith,by linarith⟩
    pos := hd
    sash := ⟨L.nn,by linarith,by linarith,by linarith,L.bound,
      fun z hz => Ioo_subset_Icc_self (L.short z hz)⟩
  }
  refine ⟨P,?_⟩
  intro q hq w hw z hz
  change a*q ≤ L.p z
  rw [log_div (hc.trans hw.1).ne' (hu.trans hq.1).ne'] at hz
  rw [L.full q (Ioc_subset_Icc_self hq) w (Ioc_subset_Icc_self hw) z hz]
  exact mul_le_mul_of_nonneg_left (hq.2.trans hv) ha.le

namespace Outpost

variable (P : Outpost K)

abbrev revB := exp P.h * P.b

/-- Target cutoff `t` large enough to serve `r`. -/
def Ready (r t : ℝ) := P.revB < t ∧ r < exp (-P.h) * t
omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
theorem ready (r) : ∀ᶠ t in atTop, P.Ready r t := by
  filter_upwards [eventually_gt_atTop P.revB,eventually_gt_atTop ((exp (-P.h))⁻¹ * r)]
    with t hb h using ⟨hb,(inv_mul_lt_iff₀ (exp_pos _)).mp h⟩

/-- Uniform pin payment at `x` for the movement into `z`. -/
def bump (D : Finset (Place ℚ)) (c : ℝ) :=
  transferFee D c * (exp (-P.l) * P.revB)

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
theorem nonneg (D c) : 0 ≤ P.bump D c :=
  mul_nonneg (transferFee_nonneg ..)
    (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le P.pos.le))

variable {R : Type} [Ring R] {X : Warp R (Paint K)}
    {p : ℕ} [Fact p.Prime] {n : ℕ} {T : ENV.Staff X Unit}
    (O : Coat (Shader.plus p n) T)
    {x z : ℕ} (D : Finset (Place ℚ))

theorem price (ne : x ≠ z) {r t} (ok : P.Ready r t)
    {B : Bed (Pole K) (Seam K) ℝ}
    (loom : ∀ m, ((T.patch z t 0).F m).Loom B (shortRoad K))
    (chord : ∀ m, ((T.patch z t 0).F m).Chord)
    (nn : 0 ≤ O.c) :
    O.Price D z x P.e.flip t 0 r 0 (-P.h) (-P.l) P.revB
      (tack K x (dye D (P.bump D O.c))) where
  ne := ne.symm
  sash := P.sash.flip
  pos := mul_pos (exp_pos _) P.pos
  eligible := .inr (.inl ⟨rfl,ok⟩)
  oars := .right
  grants m := (chord m).grantsStampY (loom m) ne.symm P.sash.flip D nn le_rfl

end Outpost

variable (K) in
/-- Finite family for the Near projection argument. -/
structure Viewpoints (δ r c a : ℝ) extends Ladder δ r where
  t : ℝ
  high : spanRatio*c ≤ t
  eye : Fin levels → Outpost K
  thick (i) : Aglow.Thick (eye i).e a (rail i) (rail (i+1 : ℕ)) c (spanRatio*c)
  ready (i) : (eye i).Ready r t

variable (K)
theorem viewpoints {δ r c a} (hδ : 0 < δ) (hr : δ ≤ r) (hc : 0 < c) (ha : 0 < a) :
    Nonempty (Viewpoints K δ r c a) := by
  obtain ⟨L⟩ := ladder hδ hr
  choose eye thick using fun i : Fin L.levels => outpost K (L.pos i) (L.ratio i) hc ha
  have ev : ∀ᶠ t in atTop, ∀ i, (eye i).Ready r t :=
    eventually_all.mpr fun i => (eye i).ready r
  obtain ⟨t,h,ht⟩ := (ev.and (eventually_ge_atTop (spanRatio*c))).exists
  exact ⟨L,t,ht,eye,thick,h⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
