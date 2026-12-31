module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Frost
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# A finite-price margin

We use a fee with an infinite-place component. To transmit a finite shave
we will aim to get up to the shaving price *plus that component*. Then
we'll need injectivity of rising by that amount (`Tiny`, later obtained
using `tiny_inj`).

Here we work out the fees and ready-made applications of `see_inj`, `ready`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Filter Studio Scale Gait
open scoped Studio.Slices Studio.RowGrowth

section

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R]

/-- Depth used in our fee. -/
abbrev delta : HB I := HB.invScale ^ 2

def tagInf : HP I K := HP.tag (fun _ _ => .infinite default) delta

/-- Price with a negative stamp on the finite places of our window of stamps. -/
def finitePrice (d : Desk K) (x : ℕ) (t : HB I) : HD I K :=
  d.base I - mark x (HP.stamp (window d.S) t)

theorem finitePrice_anti (d : Desk K) (x : ℕ) :
    Antitone (finitePrice d x (I := I)) :=
  fun _ _ h => sub_le_sub_left (mark_le_mark.mpr (HP.stamp_mono _ h)) _

/-- A fixed-depth shaving price. -/
abbrev price (d : Desk K) (I : Batch) (x : ℕ) (t : ℝ) :=
  d.leaf x (HP.const I (d.flush x t))

theorem price_eq (d : Desk K) (x : ℕ) (t : ℝ) :
    price d I x t = finitePrice d x (HB.const I t) := d.leaf_flush ..

def raised (d : Desk K) (I : Batch) (x : ℕ) (t : ℝ) :=
  price d I x t + mark x tagInf

theorem delta_nonneg : 0 ≤ (delta : HB I) :=
  pow_nonneg HB.invScale_nonneg _

theorem tagInf_nonneg : 0 ≤ (tagInf : HP I K) :=
  HP.tag_nonneg _ delta_nonneg

theorem price_le (d : Desk K) (x : ℕ) (t : ℝ) :
    price d I x t ≤ raised d I x t :=
  le_add_of_nonneg_right (mark_nonneg.mpr tagInf_nonneg)

def Tiny (d : Desk K) (F : Fabric R (HD I K)) : Prop :=
  ∀ (x : ℕ) (t : ℝ), d.width x ≤ t →
    Function.Injective ((F.up ∅ (price_le d x t)).H 1)

theorem raised_rect (d : Desk K) (x : ℕ) (t : ℝ) : (raised d I x t).2 = 0 := by
  rw [raised, price_eq]
  have a : (d.base I).2 = 0 := rfl
  simp [finitePrice, a]

open scoped Classical in
private theorem split_fee (d : Desk K) (g : Place.infinite default ∈ d.S) (a : HB I) :
    HP.stamp d.S delta - HP.stamp (window d.S) (a + delta) =
      - HP.stamp (window d.S) a + (tagInf : HP I K) := by
  rw [HP.stamp_add]
  have j : HP.stamp d.S delta = HP.stamp (window d.S) delta + (tagInf : HP I K) := by
    symm
    apply Finset.sum_erase_add _ _ g
  rw [j]; abel

end

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)} {p : Panel K} {E : HS I K}
  {d : Desk K} {x y : ℕ} {t : ℝ}

/-- From large finite y depth b to finite x depth t: relay via the finite
places against depth t+δ on x. This absorbs the finite part of the fee;
the part at infinity comes out of our target price increase. -/
theorem ready_raise [PaletteAPI K] (u : p.Use F) (xy : x ≠ y)
    {M} (sl : Slim p.P E M)
    (g : Place.infinite default ∈ d.S)
    (ht : 0 ≤ t) {b : HB I} (hb : HB.natScale ^ 8 ≤ b) :
    Ready F {seam x y E} (mark x (HP.stamp d.S delta))
      (raised d I x t) (finitePrice d y b) := by
  let a := HB.const I t
  have ha : 0 ≤ a + delta := add_nonneg (HB.nonneg_const ht) delta_nonneg
  have ha' : a + delta ≤ HB.natScale := by unfold a delta; row_growth []
  apply ready u xy sl (window d.S) _ _ ha ha' hb
  apply le_of_eq
  have j := congrArg (fun p : HP I K => (mark x p : HD I K)) (split_fee d g a)
  dsimp only [a] at *
  rw [map_sub, map_add, map_neg] at j
  rw [raised, price_eq]
  unfold finitePrice
  rw [show ∀ b x y z, (b : HD I K) - y + (y - x + z) = b + (z - x) from
    fun _ _ _ _ => by abel, j, sub_eq_add_neg]
  abel

theorem freeze [Fabric.ForestTheorem] (u : p.Use F) (pd : p.b = d.b)
    (h : d.Valid) (xy : x ≠ y) (sl : Slim p.P E (HB.const I (d.width y)))
    (ht : d.width x + 2 ≤ t) {a} (ha : a ≤ raised d I x t) (rect : a.2 = 0) :
    Function.Injective (see {seam x y E} : Gait.Voice F J a →ₗ[R] _) := by
  apply see_inj u xy sl rect
  · apply (u.loom.ok.w_mono ha x).trans
    rw [Panel.bed, pd, raised, price_eq, finitePrice, Bed.w_add, Bed.w_sub, d.base_width]
    simp [tagInf]
    have b : (1 : ℝ) ≤ (window d.S).card := by
      exact_mod_cast Finset.card_pos.mpr h.openWindow
    have c : t ≤ ↑(window d.S).card * t :=
      le_mul_of_one_le_left (by linarith [h.warm x]) b
    have a : delta ≤ (1 : HB I) := by unfold delta; row_growth []
    ultra [a] with n hn i
    linarith only [ht, c, hn i]
  · apply (u.loom.ok.w_mono ha y).trans
    rw [Panel.bed, pd, raised, price_eq, finitePrice, Bed.w_add, Bed.w_sub, d.base_width]
    simp [xy]

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
