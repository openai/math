module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendSlide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrush
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendFlashKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import Mathlib.Data.Multiset.Fintype
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum

/-!
# Fast glyphs and their speeds

This module develops shared tools for both the analysis of the ideal
shots and the decomposition of actual runs in terms of these shots.

* Fast glyphs in admissible spots are `Lit`, i.e., have the right
  cap, price and footprint, and pass a slide test. `Spin` is the
  moving version; both serve to define test inputs.
* An additive response with suitable slide tests is negligible even
  on these many-atom glyphs (`Spot.Ready.quench`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance Price
open Ep

variable [Epoch]

namespace Tint

/-- The shoulder cap used for testing a single fast beam. -/
@[price_unfold] def shoulder (c : Tint) : ℝ := c.x - c.rf

/-- The paired cap, allowing tighter velocity tolerances. -/
@[price_unfold] def joint (c : Tint) : ℝ := c.x - l

theorem margin [Ladder] (c : Tint) :
    q ≤ c.x ∧ c.x ≤ p ∧ r' ≤ c.rf ∧ c.rf ≤ 0.01 * c.x := by
  cases c <;> simp only [x, rf] <;> price

end Tint

namespace Send
open scoped EvRW

/-- Support in a label footprint. -/
def Covers (w : ℝ) (Y : ℋ (X 3)) (J : ℋ Glyph) : Prop :=
  ∀ y : ℋ (X 3), ¬ K.Bd (-w) (y-Y) → K.Negl (J y)

/-- The slide test in physical label space. -/
def Spark (c : Tint) (s : ℋ Spot) (b : Bool) (δ : ℋ ℝ) (J : ℋ (ℝ → Glyph)) : Prop :=
  ∀ v : ℋ (X 3), K.Fine c.shoulder v → Ev (s.fastDir b ⬝ᵥ v = δ) →
    K.Plots .arc (fun t Y => J t (Y + t • v))

/-- Disk of fast glyphs (no ink attenuation here).
`good`: ordinary label cap and price;
`covers`: supported in a narrow footprint;
`spark`: slide test, frozen input. -/
structure Lit (c : Tint) (s : ℋ Spot) (b : Bool) (J : ℋ Glyph) : Prop where
  good : Glyph.Good c.x (-2000) J
  covers : Covers (1.5*r) (spotY s b) J
  spark : Spark c s b 0 (fun _ => J)

/-- Test curve on this disk, moving at the specified label speed. -/
structure Spin (c : Tint) (s : ℋ Spot) (b : Bool) (δ : ℋ ℝ)
    (J : ℋ (ℝ → Glyph)) : Prop where
  at_t (t : ℋ ℝ) : K.Bd 0 t → Lit c s b (J t)
  spark : Spark c s b δ J

derive_ev Glyph.Good, Covers, Spark, Lit, Spin

/-! ## Footprints and disks -/

section
omit [Epoch]

/-- Standard footprint pad. -/
def pad (w : ℝ) : ℋ (X 3 → Glyph) :=
  fun O y => spotMask (K.val^w • (y-O))

namespace Covers

variable {w w' : ℝ} {Y : ℋ (X 3)} {J J' : ℋ Glyph}

theorem pad : Covers w Y (pad w Y) := by
  intro y h
  refine Scale.Negl.zero.congr ((Scale.Bump.zero spotMask h).mono fun h => ?_)
  simp [Send.pad, h.self_of_nhds]

theorem mono (h : Covers w Y J) (hw : w' ≤ w) : Covers w' Y J :=
  fun y hn => h y fun hh => hn (hh.mono (neg_le_neg hw))

theorem zero : Covers w Y 0 := fun _ _ => .zero

theorem add (h : Covers w Y J) (h' : Covers w Y J') : Covers w Y (J+J') :=
  fun y hn => (h y hn).add (h' y hn)

theorem smul {𝕜 : Type} [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    (h : Covers w Y J) {z : ℋ 𝕜} (hz : K.Modt z) : Covers w Y (z • J) :=
  fun y hn b => by
    obtain ⟨c, hc⟩ := hz
    exact (hc.smul (h y hn (b-c))).mono (add_sub_cancel ..).le

end Covers

theorem pad_good {w : ℝ} {Y : ℋ (X 3)} : Glyph.Good w 0 (pad w Y) := by
  intro y
  rw [neg_zero]
  exact (Scale.Bump.sym K spotMask w Y y).clm Complex.ofRealCLM

theorem pad_one {w : ℝ} {Y y : ℋ (X 3)} (h : K.Fine w (y-Y)) :
    Ev (pad w Y y = 1) :=
  (Scale.Bump.one spotMask h).mono fun h => by simp only [pad, h, Complex.ofReal_one]

end

variable {s : ℋ Spot} {b : Bool}

theorem bias_good : Glyph.Good r 0 (bias s b) := pad_good

theorem bias_covers : Covers r (spotY s b) (bias s b) := .pad

variable {c : Tint} {J J' : ℋ Glyph}

theorem Lit.zero : Lit c s b 0 :=
  ⟨.zero, .zero, fun _ _ _ _ => .zero⟩

variable {δ : ℋ ℝ} {u v : ℋ (ℝ → Glyph)}

theorem Spark.add (h : Spark c s b δ u) (h' : Spark c s b δ v) :
    Spark c s b δ (fun t => u t + v t) :=
  fun w hw he y => (h w hw he y).add (h' w hw he y)

theorem Lit.add (h : Lit c s b J) (h' : Lit c s b J') : Lit c s b (J + J') :=
  ⟨h.good.add h'.good, h.covers.add h'.covers, h.spark.add h'.spark⟩

theorem Spin.add (h : Spin c s b δ u) (h' : Spin c s b δ v) :
    Spin c s b δ (fun t => u t + v t) :=
  ⟨fun t ht => (h.at_t t ht).add (h'.at_t t ht), h.spark.add h'.spark⟩

variable {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {z : ℋ 𝕜}

theorem Spark.smul (h : Spark c s b δ u) (hz : K.Modt z) :
    Spark c s b δ (fun t => z • u t) :=
  fun v hv he y => (Scale.Plot.const hz).smul (h v hv he y)

theorem Lit.smul (h : Lit c s b J) (hz : K.Bd 0 z) : Lit c s b (z • J) :=
  ⟨h.good.smul_zero hz, h.covers.smul hz.modt, h.spark.smul hz.modt⟩

theorem Spin.smul (h : Spin c s b δ u) (hz : K.Bd 0 z) : Spin c s b δ (fun t => z • u t) :=
  ⟨fun t ht => (h.at_t t ht).smul hz, h.spark.smul hz.modt⟩

theorem Lit.spin (h : Lit c s b J) : Spin c s b 0 (fun _ => J) := ⟨fun _ _ => h, h.spark⟩

end Send

/-! ## Linear phases -/

open Carrier (cis norm_cis cis_add cis_neg)

namespace Send

omit [Epoch]

theorem bd_cis (x : ℋ ℝ) : K.Bd 0 (cis x) :=
  (K.const_bd (1:ℝ)).mono_left (Ev.all (by simp))

variable {d : ℕ} {g : ℋ (X d)} {u : ℋ ℝ}

theorem sym_linear {w : ℝ} (hu : K.Bd w u) (hg : K.Bd 0 g) (x : ℋ (X d)) :
    K.Sym w 0 (fun y => cis (u * (g ⬝ᵥ y))) x := by
  let L : ℋ (X d →ₗ[ℝ] ℝ) := u • dotProductBilin ℝ ℝ g
  refine Gauge.Drift.kcis (Gauge.Drift.of_linear L.toContinuousLinearMap ?_)
  intro i
  change K.g.Dom (u * (g ⬝ᵥ axis (X d) i)) _
  simp only [Real.rpow_zero, one_mul]
  exact ((hu.mul (hg.dot (K.const_bd (axis (X d) i)))).mono (by price)).dom

end Send

namespace FlashAtom

open Send

def rate [Cur] (c : Tint) (a : FlashAtom) : ℝ :=
  K.val ^ c.x * a.ω

/-- Velocity compensator. -/
def spin [Cur] (c : Tint) (a : FlashAtom) (δ t : ℝ) : ℂ :=
  cis (-(a.rate c * (t * δ)))

theorem reassemble [Cur] (c : Tint) (a : FlashAtom) (g : X 3) (Y : X 3) :
    cis (a.phase c g Y) * a.amp c g Y = a.p Y := by
  change _ * (cis (-_) * _) = _
  rw [← mul_assoc, ← cis_add, add_neg_cancel, Carrier.cis_zero, one_mul]

variable {s : ℋ Spot} {c : Tint} {b : Bool} {a : ℋ FlashAtom}

theorem Valid.rate_mag {g Y : ℋ (X 3)} (h : Valid c g Y a) :
    K.Mag c.x (a.rate c) := by
  unfold rate
  dominance only [h.mag]

theorem Valid.good [Ladder] (hs : Spot.Ready c s)
    (h : Valid c (s.fastDir b) (spotY s b) a) :
    Glyph.Good c.x (-1000) a.p := by
  let J : ℋ Glyph := fun Y => cis (a.phase c (s.fastDir b) Y)
  have hj : Glyph.Good c.x 0 J := by
    intro Y
    rw [neg_zero]
    exact sym_linear h.rate_mag.bd (hs.dir b).bd Y
  have ha : Glyph.Good c.shoulder (-1000) (a.amp c (s.fastDir b)) := by
    intro Y; rw [neg_neg]; exact h.sym Y
  exact ((hj.mul (ha.mono (by price only [c.margin]) le_rfl)).mono le_rfl (by price)).congr
    (Ev.all (funext fun _ => reassemble ..))

theorem Valid.spark_spin (h : Valid c (s.fastDir b) (spotY s b) a) (δ : ℋ ℝ) :
    Spark c s b δ (fun t => a.spin c δ t • a.p) := by
  intro v hv he Y
  refine ((Scale.Plot.const_bd (bd_cis (a.phase c (s.fastDir b) Y))).mul
    (Scale.plot_shift (x := Y) (fun y _ => h.sym y) hv)).congr ?_
  intro t _
  evt [he]
  simp only [spin, Pi.smul_apply, smul_eq_mul]
  rw [← reassemble c a (s.fastDir b), ← mul_assoc, ← cis_add]
  congr 2
  simp only [phase, dotProduct_add, dotProduct_smul, smul_eq_mul, he, rate]
  ring

theorem Valid.spark (h : Valid c (s.fastDir b) (spotY s b) a) :
    Spark c s b 0 (fun _ => a.p) := by
  simpa only [spin, mul_zero, neg_zero, Carrier.cis_zero, one_smul] using h.spark_spin 0

theorem Valid.lit [Ladder] (hs : Spot.Ready c s)
    (h : Valid c (s.fastDir b) (spotY s b) a) :
    Lit c s b a.p where
  good := (h.good hs).mono le_rfl (by price)
  covers Y hY := h.support Y (by rwa [neg_mul])
  spark := h.spark

theorem Valid.spins [Ladder] (hs : Spot.Ready c s)
    (h : Valid c (s.fastDir b) (spotY s b) a) (δ : ℋ ℝ) :
    Spin c s b δ (fun t => a.spin c δ t • a.p) where
  spark := h.spark_spin δ
  at_t _ _ := (h.lit hs).smul (bd_cis _)

end FlashAtom

/-! ## A linear annihilation test -/

namespace Spot.Ready
open Send

variable {s : ℋ Spot} {c : Tint} {b : Bool}
variable {i : ℋ (FlashAtom × ℕ)} {t : ℋ (Finset (FlashAtom × ℕ))}

open scoped Classical in
private def list (s : Spot) (b : Bool) : Finset (FlashAtom × ℕ) :=
  (s.atoms b).toEnumFinset

omit [Epoch] in
private theorem glyph_eq (s : Spot) (b : Bool) :
    s.glyph b = ∑ i ∈ list s b, i.1.p := by
  classical
  rw [glyph, ← Multiset.map_toEnumFinset_fst (s.atoms b), Multiset.map_map]
  rfl

private theorem list_card (hs : Ready c s) (b : Bool) :
    K.Bd 1000 ((list s b).card : ℋ ℝ) := by
  classical
  simpa only [list, Multiset.card_toEnumFinset] using hs.card b

private theorem list_atom (hs : Ready c s) (hi : Ev (i ∈ list s b)) :
    FlashAtom.Valid c (s.fastDir b) (spotY s b) i.1 := by
  classical
  exact hs.atom _ _ (hi.mono Multiset.mem_of_mem_toEnumFinset)

variable [Ladder]

private theorem list_lit (hs : Ready c s) (ht : Ev (t ⊆ list s b)) :
    Lit c s b (∑ i ∈ t, i.1.p) := by
  have hn : K.Bd 1000 (t.card : ℋ ℝ) := by
    refine (list_card hs b).mono_left ?_
    evt [ht]
    simpa only [Real.norm_natCast, Nat.cast_le] using Finset.card_le_card ht
  have ha (i : ℋ (FlashAtom × ℕ)) (hi : Ev (i ∈ t)) :
      FlashAtom.Valid c (s.fastDir b) (spotY s b) i.1 :=
    list_atom hs (by evt [ht, hi]; exact ht hi)
  exact {
    good := (Token.Target.hsum (u := fun i => i.1.p) hn
      (fun i hi => (ha i hi).good hs)).mono le_rfl (by price)
    covers := fun Y hY => by
      simp only [Finset.sum_apply]
      exact Scale.Negl.hsum hn.modt fun i hi => ((ha i hi).lit hs).covers Y hY
    spark := fun v hv he Y => by
      simp only [Finset.sum_apply]
      exact Scale.Plot.hsum hn (f := fun i t => i.1.p (Y + t • v))
        (fun i hi => (ha i hi).spark v hv he Y) }

theorem lit (hs : Ready c s) (b : Bool) : Lit c s b (s.glyph b) := by
  simp only [glyph_eq]
  exact list_lit hs (Ev.all (fun h => h))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℋ (Glyph → E)}
variable (hs : Ready c s)
  (add : ∀ J J' : ℋ Glyph, Lit c s b J → Lit c s b J' →
    K.Negl (F (J+J') - (F J + F J')))
  (plot : ∀ δ : ℋ ℝ, K.Bd (-c.x) δ →
    ∀ J : ℋ (ℝ → Glyph), Spin c s b δ J → K.Plot .arc (fun t => F (J t)))

include hs add plot

private theorem vanish_atom (hi : Ev (i ∈ list s b)) : K.Negl (F i.1.p) := by
  have ha := list_atom hs hi
  have hp : K.Plot .arc (fun t => F (cis t • i.1.p)) := by
    refine (plot (-(i.1.rate c)⁻¹) (by dominance only [ha.rate_mag])
      _ (ha.spins hs _)).congr ?_
    intro t _
    evt [ha.rate_mag.lo.ne_zero] with hw
    unfold FlashAtom.spin
    rw [mul_neg, mul_neg, neg_neg, mul_comm t, mul_inv_cancel_left₀ hw]

  have hcπ : cis Real.pi = -1 := by rw [cis, mul_comm, Complex.exp_pi_mul_I]
  have hper : K.Negl (F (cis Real.pi • i.1.p) - F (cis 0 • i.1.p)) := by
    refine hp.period (K.const_bd (Real.pi + Real.pi)) ?_ (fun _ _ => ?_) (K.const_bd _)
    · exact (K.const_mag (by positivity)).lo.not_negl
    · simp only [cis_add, hcπ, neg_mul_neg, mul_one, sub_self]
      exact .zero
  -- Periodic and plots, hence constant; additivity forces zero.
  have h0 : K.Negl (F 0) := by simpa using (add _ _ .zero .zero).neg
  simp only [Carrier.cis_zero, one_smul] at hper
  have hp' := add _ _ (ha.lit hs) ((ha.lit hs).smul (bd_cis Real.pi))
  simp only [hcπ, neg_one_smul, add_neg_cancel] at hper hp'
  have hsum : K.Negl ((2:ℝ) • F i.1.p) :=
    ((h0.sub hp').sub hper).congr (by evt []; rw [two_smul ℝ]; abel)
  dominance only [hsum]

/-- A response in a single fast glyph. Additivity need only hold on a
disk; and one only tests the rotation plot with speeds as slow as
K^(−x) on the label form. Then the actual many-atom response is zero.
-/
theorem quench : K.Negl (F (s.glyph b)) := by
  have hn := (list_card hs b).modt
  have hsum : K.Negl (∑ i ∈ list s b, F i.1.p) :=
    Scale.Negl.hsum hn (fun _ hi => vanish_atom hs add plot hi)
  have he := Scale.map_hsum_of_add (f := F) (u := fun i => i.1.p) add hn
    (fun _ ht => list_lit hs ht)
  simp only [glyph_eq]
  exact (he.add hsum).congr (Ev.all (sub_add_cancel ..))

end Spot.Ready

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
