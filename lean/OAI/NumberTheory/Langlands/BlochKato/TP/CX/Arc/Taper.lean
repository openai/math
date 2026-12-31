module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Drape
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Loaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Throughput

/-!
# Kernel meters for taps and pages

We need rather sharp kernel-length control on two different tower maps:
* restoration from a negative patch to ordinary, at fixed prices,
* raise ordinary into a small positive patch, also paying a small width at infinity.

Deep prices freeze both H¹ towers. We can therefore meter kernels from level one.
There, composing once more (via probes) factors an ordinary slot upward-price
map (in the first case on a negative patch). Thus kernel length is controlled
by sections after one extra pin cut. In the negative patch case we may decode
on that cut to get the same section length as unpatched. Thus length costs
at most some fixed constant times the cutoff (in the second case also times the
extra fee in the sense of an additional summand).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  {X Y : Warp E.R (Paint K)} {x : ℕ}
  {U : Finset ℕ} {k : Set (Paint K)}
  {S : Finset (Place ℚ)}

private theorem shifted_slice {F : Fabric E.R (Paint K)} {C}
    (h : Slice F k x C) (S : Finset (Place ℚ))
    (d e : ℝ) {q : Pin} (hq : 0 ≤ q) :
    E.length ((F.slot (insert (tack K x q) k) (slipway S x d e + tack K x q)).H 0)
      ≤ C * ENNReal.ofReal (Pin.width q) := by
  unfold slipway
  rw [← map_neg,← map_add]
  exact h _ q hq

namespace Hall

variable {h : Hall p X x} (T : Zoom E)

def penny (h : Hall p X x) : Pin :=
  (tuner p).arrow (h.rent 1)

theorem Lit.penny_nonneg (hh : h.Lit) : 0 ≤ h.penny :=
  map_nonneg _ (hh.good 1).nonneg

theorem penny_width (h : Hall p X x) :
    Pin.width h.penny = h.rent 1 * Real.log p := by
  simp [penny,Tuner.eq_arrow]
  exact .inl rfl


variable [Fabric.ForestTheorem]

theorem Drop.rate {a} (ha : h.Drop a) (hh : h.Lit)
    (hp : (rat p).toPlace ∈ S) (tr : Tree U k) (hx : x ∈ U) (cl : Climate p X U)
    {C} (hc : C ≠ ∞) (hb : Slice (X.F 1) k x C)
    {e : ℝ → ℝ} {r : ℝ} (he : ∀ᶠ d in atTop, r ≤ e d) :
    ∀ᶠ d in atTop, Meter T.target ↥(send T (tap p a S x k d (e d))).ker p
      (kilo * (C * ENNReal.ofReal (h.rent 1 * Real.log p))) := by
  have cy := hh.climate U hx
  have ds := erased_nonempty hp
  filter_upwards [cl.frozen tr hx ds he, cy.frozen tr hx ds he] with d f g
  rw [← penny_width]
  refine stretch T ((a.cut (empty_subset k)).map (add_zero _).le) g.flat f.flat
    (tack K x h.penny) ((h.veil 1 k).map le_rfl)
    (cy.tack_monic tr hh.penny_nonneg x 1) ?_ ?_ (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top)
  · refine ((Chirp.map ..).post (.map ..)).eq (.up ..) (cy.silent tr 1) ?_
    rw [ha.cut]
    exact hh.hid_look ..
  · have b := (hh.good 1).decode_bij k (hh.good 1).nonneg (slipway S x d (e d) + tack K x h.penny)
    exact (E.length_equiv ((DC.Hom.quasi_of_bijective _ b).equiv 0)).le.trans
      (shifted_slice hb S d (e d) hh.penny_nonneg)


theorem Drop.meter {a} (ha : h.Drop a) (hh : h.Lit)
    (hp : (rat p).toPlace ∈ S) (tr : Tree U k) (hx : x ∈ U) (cl : Climate p X U)
    {C} (hc : C ≠ ∞) (hb : Slice (X.F 1) k x C) (e : ℝ) :
    ∀ᶠ d in atTop, Meter T.target ↥(send T (tap p a S x k d e)).ker p
      (kilo * (C * ENNReal.ofReal (h.rent 1 * Real.log p))) :=
  ha.rate T hh hp tr hx cl hc hb (e := fun _ => e)
    (Eventually.of_forall fun _ => le_rfl)

theorem Raise.meter {a} (ha : h.Raise a) (hh : h.Lit)
    (hp : (rat p).toPlace ∈ S) (arch : archPin ∈ S)
    (tr : Tree U k) (hx : x ∈ U) (cl : Climate p X U)
    {C} (hc : C ≠ ∞) (hb : Slice (X.F 1) k x C) {e e' : ℝ} (he : e' ≤ e) :
    ∀ᶠ d in atTop, Meter T.target ↥(send T (page p a S x k d he)).ker p
      (kilo * (C * ENNReal.ofReal ((e-e') + h.rent 1 * Real.log p))) := by
  have cy := hh.climate U hx
  have ds := erased_nonempty hp
  filter_upwards [cl.frost tr hx ds e, cy.frost tr hx ds e'] with d f g
  let q := ink S d e - ink S d e' + h.penny
  have hq : 0 ≤ q := add_nonneg (sub_nonneg.mpr (ink_mono S le_rfl he)) hh.penny_nonneg
  have w : Pin.width q = (e-e') + h.rent 1 * Real.log p := by
    have : S ∩ {archPin} = {archPin} := Finset.inter_eq_right.mpr (by simp [arch])
    simp [q,ink,this,dye_width,penny_width]
  rw [← w]
  have price : slipway S x d e' + h.fee 1 ≤ slipway S x d e + tack K x q := by
    change _ + tack K x h.penny ≤ _
    simp only [q,slipway,map_add,map_sub]
    exact le_of_eq (by abel)

  refine stretch T ((a.cut (empty_subset k)).map ((add_zero _).le.trans (slipway_le S x le_rfl he)))
    f.flat g.flat (tack K x q) ((h.peek 1 k).map price)
    (cl.tack_monic tr hq x 1) ?_ (shifted_slice hb S d e hq)
    (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top)
  refine ((Chirp.map ..).post (.map ..)).eq (.up ..) (cl.silent tr 1) ?_
  rw [ha.cut]
  exact hh.look_hid ..

end Hall

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
