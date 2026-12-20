module

public import OAI.NumberTheory.HeckeWeil.AR.Transfer
public import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Rescaling heights

Costs, charges and objectives all transported in squared distance units;
thus height data and HN transport as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

namespace Rescale

open Filter

section
variable (c : ℝ) {X Y : Type*}

section
variable {g : X → WithTop ℝ}

lemma convex_cost [Cat X] (hg : GeoConvex g) :
    GeoConvex (cost c g) := by
  apply GeoConvex.mul _ (sq_nonneg _)
  intro x y u
  simp only [val_chord]
  exact hg ..

lemma submod_cost [Lattice X] (hg : Submod g) :
    Submod (cost c g) := by
  intro x y
  simp only [cost, val_inf, val_sup, ← WT.mul_add]
  exact WT.mul_le (sq_nonneg _) (hg ..)

lemma coneCost [Cone X] (hg : ConeCost g) : ConeCost (cost c g) where
  convex := convex_cost c hg.convex
  lsc := (hg.mul (sq_nonneg _)).lsc.comp continuous_val
  homog _ ht x := hg.homog.mul _ ht x.val

lemma objective_cost [Cat X] :
    objective (cost c g) = cost c (objective g) := by
  funext x
  simp only [objective, cost, WT.mul_add, ← WithTop.coe_mul, size_eq, mul_pow, mul_div_assoc]

lemma hn_cost [Cone X] (hg : ConeCost g) :
    hn (cost c g) = rescale c (hn g) := by
  apply (coneCost c hg).unique
  intro y
  rw [objective_cost]
  exact WT.mul_le (sq_nonneg _) (hg.isHN y.val)

end

lemma charge_map_eq [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
    (x : Rescale c X) (y : Rescale c Y) :
    charge (map c R) x y = factor c ^ 2 * charge R x.val y.val := by
  apply tendsto_nhds_unique_of_eventuallyEq ((isSolar_map c hR).tendsto_pair ..)
    ((hR.tendsto_pair ..).const_mul _)
  exact .of_forall fun t => by simp only [pair_val, mul_div_assoc, map, val_rescale, val_dil]

end

variable (c : ℝ) {X : Type*} {P : Type*} {Y : P → Type*}
variable {ν : P → ℝ} {R : ∀ v, X → Y v} {h : X → WithTop ℝ}

lemma aug_eq [Cone X] [∀ v, Cat (Y v)] (hR : ∀ v, IsSolar (R v))
    (s : Finset P) (z : ∀ v, Rescale c (Y v)) (f : Rescale c X) :
    aug ν (fun v => map c (R v)) (cost c h) s z f =
      cost c (aug ν R h s (fun v => (z v).val) f.val) := by
  funext x
  simp only [aug, cost, reward, pair_val, fun v => charge_map_eq c (hR v),
    WT.mul_add, ← WithTop.coe_mul, mul_neg, mul_add, Finset.mul_sum,
    mul_left_comm _ (factor c ^ 2)]

lemma good [AxialCone X] [∀ v, Axial (Y v)] (H : GoodHeight ν R h) :
    GoodHeight ν (fun v => map c (R v)) (cost c h) where
  weights := H.weights
  solar v := axialSolar_map c (H.solar v)
  nonneg _ := WT.mul_nonneg (sq_nonneg _) (H.nonneg _)
  anchor t := by simp [cost, H.anchor]
  homog := (coneCost c H.coneCost).homog
  lsc := (coneCost c H.coneCost).lsc
  aug_convex _ _ := by
    rw [aug_eq c H.isSolar]
    exact convex_cost c (H.aug_convex _ _)

lemma arithmetic_cost [BTCone X] [∀ v, WBT (Y v)] (H : Arithmetic ν R h) :
    Arithmetic ν (fun v => map c (R v)) (cost c h) where
  toGoodHeight := good c H.toGoodHeight
  mono v _ _ le := H.mono v (le_iff_val.mp le)
  aug_submod _ _ := by
    rw [aug_eq c H.isSolar]
    exact submod_cost c (H.aug_submod _ _)

end Rescale

theorem rescaleAPI : RescaleAPI where
  charge_map := Rescale.charge_map_eq
  good_height := fun c => fun H => Rescale.good c H
  arithmetic := fun c => fun H => Rescale.arithmetic_cost c H
  hn_aug := fun c => fun H _ _ _ => by
    rw [Rescale.aug_eq c H.isSolar]
    exact Rescale.hn_cost c (H.aug_cost ..)

end OAI.NumberTheory.HeckeWeil.AR
