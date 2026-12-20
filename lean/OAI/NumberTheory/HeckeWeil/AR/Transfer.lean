module

public import OAI.NumberTheory.HeckeWeil.AR.UltraCost
public import OAI.NumberTheory.HeckeWeil.AR.Rescale

/-!
# Height transfer: interfaces for ultraproducts and rescaling

All costs scale quadratically.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology

universe u v

namespace Rescale

/-- Transported cost (units of squared distance). -/
def cost (c : ℝ) {X : Type*} (g : X → WithTop ℝ) (x : Rescale c X) : WithTop ℝ :=
  ↑(factor c ^ 2 : ℝ) * g x.val

def map (c : ℝ) {X Y : Type*} (f : X → Y) (x : Rescale c X) : Rescale c Y :=
  rescale c (f x.val)

lemma isSolar_map (c : ℝ) {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R) :
    IsSolar (map c R) where
  size x := by rw [map, size_rescale, hR.size, size_eq]
  dist_le x y := mul_le_mul_of_nonneg_left (hR.dist_le x.val y.val) (factor_pos _).le

lemma axialSolar_map (c : ℝ) {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y}
    (hR : AxialSolar R) : AxialSolar (map c R) :=
  ⟨isSolar_map c hR.toIsSolar, fun _ _ => Rescale.ext (hR.shift ..)⟩

end Rescale

/-- Compatibility of height data with metric rescaling. Proved in `RescaleCost`. -/
class RescaleAPI : Prop where
  charge_map (c : ℝ) {X Y : Type u} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
      (x : Rescale c X) (y : Rescale c Y) :
    charge (Rescale.map c R) x y = Rescale.factor c ^ 2 * charge R x.val y.val

  good_height (c : ℝ) {P : Type} {ν : P → ℝ} {X : Type u} [AxialCone X]
      {Y : P → Type u} [∀ v, Axial (Y v)] {R : ∀ v, X → Y v} {h : X → WithTop ℝ}
      (H : GoodHeight ν R h) :
    GoodHeight ν (fun v => Rescale.map c (R v)) (Rescale.cost c h)
  arithmetic (c : ℝ) {P : Type} {ν : P → ℝ} {X : Type u} [BTCone X]
      {Y : P → Type u} [∀ v, WBT (Y v)] {R : ∀ v, X → Y v} {h : X → WithTop ℝ}
      (H : Arithmetic ν R h) :
    Arithmetic ν (fun v => Rescale.map c (R v)) (Rescale.cost c h)
  hn_aug (c : ℝ) {P : Type} {ν : P → ℝ} {X : Type u} [AxialCone X]
      {Y : P → Type u} [∀ v, Axial (Y v)] {R : ∀ v, X → Y v} {h : X → WithTop ℝ}
      (H : GoodHeight ν R h) (s : Finset P)
      (z : ∀ v, Rescale c (Y v)) (f : Rescale c X) :
    hn (aug ν (fun v => Rescale.map c (R v)) (Rescale.cost c h) s z f) =
      rescale c (hn (aug ν R h s (fun v => (z v).val) f.val))

namespace Rescale
export RescaleAPI (charge_map good_height arithmetic hn_aug)
end Rescale

/-- Compatibility of good heights with ultralimits: with countably incomplete
ultrafilter, place weights converging, bounded rates. Use relaxed cost
(`UltraCost`). Also transfer of augmentation submodularity in the WBT cone
setting. Proved in `HeightTransfer`. -/
class HeightTransferAPI : Prop where
  good_height {P : Type} {ι : Type v} (U : Ultrafilter ι) [UL.Free U]
      {ν : ι → P → ℝ} {μ : P → ℝ}
      {X : ι → Type u} [∀ i, AxialCone (X i)] [RateBound U X]
      {Y : ι → P → Type u} [∀ i v, Axial (Y i v)] [∀ v, RateBound U (fun i => Y i v)]
      {R : ∀ i v, X i → Y i v} {h : ∀ i, X i → WithTop ℝ}
      (H : ∀ i, GoodHeight (ν i) (R i) (h i))
      (hμ : ∀ v, Tendsto (fun i => ν i v) U (𝓝 (μ v))) :
    GoodHeight (X := Ultra U X) (Y := fun v => Ultra U (fun i => Y i v))
      μ (fun v => UL.map 0 (fun i => R i v)) (UL.cost U 0 h)
  aug_submod {P : Type} {ι : Type v} (U : Ultrafilter ι) [UL.Free U]
      {ν : ι → P → ℝ} {μ : P → ℝ}
      {X : ι → Type u} [∀ i, WBTCone (X i)] [RateBound U X]
      {Y : ι → P → Type u} [∀ i v, Axial (Y i v)] [∀ v, RateBound U (fun i => Y i v)]
      {R : ∀ i v, X i → Y i v} {h : ∀ i, X i → WithTop ℝ}
      (H : ∀ i, GoodHeight (ν i) (R i) (h i))
      (hμ : ∀ v, Tendsto (fun i => ν i v) U (𝓝 (μ v)))
      (hsub : ∀ i s z, Submod (aug (ν i) (R i) (h i) s z 0))
      (s : Finset P) (z : ∀ v, Ultra U (fun i => Y i v)) :
    Submod (aug (X := Ultra U X) μ (fun v => UL.map 0 (fun i => R i v)) (UL.cost U 0 h) s z 0)

  lim_hn_aug {P : Type} {ι : Type v} (U : Ultrafilter ι) [UL.Free U]
      {ν : ι → P → ℝ} {μ : P → ℝ}
      {X : ι → Type u} [∀ i, AxialCone (X i)] [RateBound U X]
      {Y : ι → P → Type u} [∀ i v, Axial (Y i v)] [∀ v, RateBound U (fun i => Y i v)]
      {R : ∀ i v, X i → Y i v} {h : ∀ i, X i → WithTop ℝ}
      (H : ∀ i, GoodHeight (ν i) (R i) (h i))
      (hμ : ∀ v, Tendsto (fun i => ν i v) U (𝓝 (μ v)))
      (s : Finset P)
      (Z : ∀ i v, Y i v) {z : ∀ v, Ultra U (fun i => Y i v)}
      (hz : ∀ v, UL.Lim (fun i => Z i v) (z v))
      {F : ∀ i, X i} {f : Ultra U X}
      (hf : UL.Lim F f) :
    UL.Lim (fun i => hn (aug (ν i) (R i) (h i) s (Z i) (F i)))
      (hn (aug μ (fun v => UL.map 0 (fun i => R i v)) (UL.cost U 0 h) s z f))

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.UL
export OAI.NumberTheory.HeckeWeil.AR.HeightTransferAPI (good_height aug_submod lim_hn_aug)
end OAI.NumberTheory.Transcendence.Schanuel.CAT.UL
