module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.OneSlotEstimatesCriterion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.NI

/-!
# Witnesses and GX insertion

Describes subtracting out the ordinary tests by way of the clamp offset.

## High-order cancellation

The model history `e` has some raw representative with **exact** compact
primitives to order `jmax`. Needed for the through-memory argument: there
are super-exponential costs that preclude only tracking rapid errors.

`g` is a price factor ≥1 (sharp norm), not necessarily internal. The
specially quantified `price` is for use even at nonstandard orders. It says
that at each hypertime `t`, all positive primitives
$P_{j+1}(t)$ through order `jmax` are small,
$e_{204.1}^j \|P_{j+1}(t)\| \preceq T^{-\log(g(t))}$.
No control on $P_0$ here (use ordinary history sup/peak prices directly).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests
open Analysis.AsymptoticField Set

variable [Scale] [p : Params]

abbrev jmax (i : ℕ) : ℕ := ⌊scalePower (p.S 207) i⌋₊

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure IsWitness (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) (e : CCad E)
    (w : ℕ → ℕ → Cad E) : Prop where
  rep : Represents (fun i => w i 0) e
  support : Ev i, ∀ j ≤ jmax i, ∀ t, t ∉ Icc (a.seq i) (b.seq i) → w i j t = 0
  prim : Ev i, ∀ j < jmax i, ∀ t, w i (j + 1) t = ∫ s in 0..t, w i j s
  price (t : RepresentativeSequence ℝ) {z : ℝ} (hz : -Real.log (g (Hyper.mk t)) < z) :
    Ev i, ∀ j < jmax i, scalePower (p.S 204.1) i ^ j * ‖w i (j + 1) (t i)‖ ≤ scalePower z i

/-- Admits a witness of high-order cancellation (`IsWitness`). -/
def Witness (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) (e : CCad E) : Prop :=
  ∃ w, IsWitness a b g e w

/-! ### Witness calculus -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a b : Hyper ℝ} {g : Hyper ℝ → ℝ} {e : CCad E}

/-- Witness transfer, e.g. taking any ordinary coordinate in an
aperture after resize. -/
theorem Witness.post [FiniteDimensional 𝓡 (Col E)] [CompleteSpace E] [CompleteSpace F]
    (h : Witness a b g e) (L : Col E →L[𝓡] Col F) (hL : ‖L‖ ≤ 1) :
    Witness a b g (MCad.post L e) := by
  obtain ⟨L₀, h₀⟩ := ILinear.clm L
  have hN : L₀ ≼ scalePower 0 := (norm_CLM_repOn h₀).mp (by rwa [Real.exp_zero])
  obtain ⟨w, hw⟩ := h
  refine ⟨fun i j => Cad.map (L₀ i) (L₀ i).continuous (w i j), ⟨?_, ?_, ?_, ?_⟩⟩
  · exact MCad.represents_post h₀ _ hw.rep (fun _ => trivial)
  · exact hw.support.mono fun i h j hj t ht => by rw [Cad.map_apply, h _ hj _ ht, map_zero]
  · exact hw.prim.mono fun i h j hj t => by
      rw [Cad.map_apply, h _ hj]
      exact ((L₀ i).intervalIntegral_comp_comm ((w i j).intervalIntegrable ..)).symm
  · intro t z hz
    obtain ⟨s, hs, hz⟩ := exists_between hz
    filter_upwards [hw.price t hs, hN.lt_scalePower (sub_pos.mpr hz)] with i h h' j hj
    rw [Cad.map_apply]
    have hpos := scalePower_pos (p.S 204.1) i
    grw [(L₀ i).le_opNorm, h'.le]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h j hj) (scalePower_pos ..).le).trans_eq
      (by rw [← scalePower_add_apply, sub_add_cancel])

theorem eventually_lt_jmax (j : ℕ) : Ev i, j < jmax i :=
  (holds_le_scalePower (p.S_pos 207) ↑(j + 1 : ℕ)).mono fun _ h => Nat.le_floor h

variable {w : ℕ → ℕ → Cad E}

theorem IsWitness.growth (h : IsWitness a b g e w) (j : ℕ) (t : RepresentativeSequence ℝ) :
    (fun i => w i (j + 1) (t i)) ≼ scalePower (-Real.log (g (Hyper.mk t)) - p.S 204.1 * j) := by
  rw [growth_iff_le_scalePower]
  intro z hz
  filter_upwards [h.price t (sub_lt_iff_lt_add'.mp hz), eventually_lt_jmax j] with i h' hj
  have hp := h' j hj
  rw [scalePower_add_apply, scalePower_mul_natCast, Pi.pow_apply] at hp
  exact le_of_mul_le_mul_left hp (pow_pos (scalePower_pos ..) _)

private theorem support_of_witness (h : IsWitness a b g e w) {f : CCad E}
    (j : ℕ) (hf : Represents (fun i => w i j) f) {t : Hyper ℝ} (ht : t ∉ Icc a b) :
    f t = 0 := by
  have hx : Ev i, t.seq i ∉ Icc (a.seq i) (b.seq i) := by
    simp only [mem_Icc] at *
    transfer i [ht]
    exact ht
  refine ((Rep.atSeq hf t).congr ?_).eq Represents.zero
  filter_upwards [h.support, hx, eventually_lt_jmax j] with i h' hi hj
  exact h' _ hj.le _ hi

theorem Witness.support (h : Witness a b g e) {t : Hyper ℝ} (ht : t ∉ Icc a b) :
    e t = 0 :=
  support_of_witness h.choose_spec 0 h.choose_spec.rep ht

/-- Compact iterated primitives of every standard order.
This is enough to use a witness as a late spray. -/
theorem Witness.ordinary (h : Witness a b g e) (hg : ∀ t, 0 < g t) :
    ∃ f : ℕ → CCad E, f 0 = e ∧
      (∀ j t, t ∉ Icc a b → f j t = 0) ∧
      (∀ j (t : Hyper ℝ), t.Moderate → f (j + 1) t = MCad.ii 0 t.col (f j)) ∧
      (∀ j t, g t * ‖f (j + 1) t‖ ≤ Real.exp (-(p.S 204.1) * j)) := by
  obtain ⟨w, hw⟩ := h
  have hall (j : ℕ) : ∃ f : CCad E, Represents (fun i => w i j) f := by
    cases j with
    | zero => exact ⟨_, hw.rep⟩
    | succ j =>
      exact poly_iff_represents.mp (MCad.poly_iff.mpr fun t => (hw.growth j t).polyGrowth)
  choose f hf using hall
  refine ⟨f, (hf 0).eq hw.rep, fun j _ => support_of_witness hw j (hf j), ?_, ?_⟩
  · intro j t ht
    refine ((Rep.atSeq (hf _) t).congr ?_).eq (MCad.represents_ii Represents.zero ht.rep (hf _))
    filter_upwards [hw.prim, eventually_lt_jmax j] with i h' hj
    exact h' j hj _
  · intro j t
    have hl := (Rep.atSeq (hf (j + 1)) t).norm_le_exp_iff.mpr (hw.growth j t.seq)
    rw [Hyper.mk_seq] at hl
    refine (mul_le_mul_of_nonneg_left hl (hg t).le).trans_eq ?_
    conv_lhs => lhs; rw [← Real.exp_log (hg t)]
    rw [← Real.exp_add]; ring_nf

end

/-!
## Inserting GX readout into the pose

Through the ordinary offset, split remainder histories into dark (`d`),
early/memory (`e`), late (`l`). The `Witness` hypotheses let the early
part through even the sensitive activation; for late we just need ordinary
orders (`Witness.ordinary`).
-/

open FrameRegistration
open scoped FastCol

abbrev darkEnd : Hyper ℝ := 0.1461
abbrev foamStart : Hyper ℝ := 0.1459
abbrev lateEnd : Hyper ℝ := 0.30 - 3 * margin

/-- Free/weighted unit peak through test interval, zero off it. -/
structure Holds (g : Hyper ℝ → ℝ) (h : H) : Prop where
  small (t) : g t * ‖h t‖ ≤ Ball.kHeight t
  off (t) : t ∉ I → h t = 0

variable [Cuts]

abbrev foamEnd : Hyper ℝ := tb + (3 / 4) * margin
abbrev lateStart : Hyper ℝ := tb + (1 / 4) * margin

variable [Width] [Instrument] [Weight] [Registry]

/-- Witnessed partition. Aim to use on the two peak regimes (`g=1`, `g=G`). -/
structure Pass (g : Hyper ℝ → ℝ) (k d e l : H) : Prop where
  dark : Holds g d
  early : Holds g e
  late : Holds g l
  dark_off (t) : darkEnd < t → d t = 0
  foam_witness : Witness foamStart foamEnd g e
  late_witness : Witness lateStart lateEnd g l
  eq (t) :
    φ t • resize (Registry.y k t) - (offset (embed (extract k))).2 t =
    cpowN (p.B 548) • resize (d t + e t + l t)

/-- Effect of subtracting the ordinary offset of a trial extraction. -/
class Insertion [Beacon] : Prop where
  scalar (k : H) : (offset (embed (extract k))).1 = (Beacon.beat k).sigma
  pass {g} (k : H)
    (hg : g = 1 ∨ g = G)
    (hk : ∀ t ∈ I, g t * ‖Registry.y k t‖ ≤ Real.exp (p.B 547) * Ball.kHeight t) :
    ∃ d e l, Pass g k d e l

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
