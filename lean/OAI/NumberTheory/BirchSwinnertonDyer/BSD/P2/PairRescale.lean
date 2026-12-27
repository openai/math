module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresRescale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.P2
open SharedCat

variable {c : ℝ} (hc : 0 < c)
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance 2000] Preorder.smallCategory

namespace Tick

def rescale (x : Tick) (hc : 0 < c) : Tick := ⟨x.cell, c * x.depth, mul_pos hc x.pos⟩

lemma pole_rescale (x : Tick) : (x.rescale hc).pole = c • x.pole :=
  mul_smul c x.depth x.cell.pole

lemma rescale_inv (x : Tick) :
    (x.rescale hc).rescale (inv_pos.mpr hc) = x := by
  refine Tick.ext rfl ?_
  exact inv_mul_cancel_left₀ hc.ne' _

lemma rescale_surjective : Function.Surjective (fun x : Tick => x.rescale hc) :=
  fun y => ⟨y.rescale (inv_pos.mpr hc), Tick.ext rfl (mul_inv_cancel_left₀ hc.ne' _)⟩

end Tick

namespace Profile

lemma Qual.rescale {p : Profile} {x y : Tick} (h : p.Qual x y) (hc : 0 < c) :
    (c • p).Qual (x.rescale hc) (y.rescale hc) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨c * ε, mul_pos hc hε, fun u hu v hv => ?_⟩
  simp only [Tick.rescale, thick_smul]
  linarith only [mul_le_mul_of_nonneg_left (h u hu v hv) hc.le]

lemma qual_rescale (p : Profile) (x y : Tick) (hc : 0 < c) :
    (c • p).Qual (x.rescale hc) (y.rescale hc) ↔ p.Qual x y := by
  refine ⟨fun h => ?_, fun h => h.rescale hc⟩
  simpa only [Tick.rescale_inv, inv_smul_smul₀ hc.ne'] using h.rescale (inv_pos.mpr hc)

end Profile

namespace Rx

lemma Good.rescale {P : Rx} (h : P.Good) (hc : 0 < c) : (c • P).Good :=
  ⟨smul_nonneg hc.le h.nonneg, h.pinned.smul c, h.smooth.smul c, h.compact.smul c⟩

lemma Split.rescale {P Q : Rx} {V : Pole} (h : P.Split Q V) (hc : 0 < c) :
    (c • P).Split (c • Q) (c • V) := by
  refine ⟨h.left.rescale hc, h.right.rescale hc, by simp [h.y_left],
    by simp [h.y_right], ?_, h.guards.smul hc.le⟩
  have : c • (P ⊓ Q) = c • P ⊓ c • Q := (OrderIso.smulRight hc).map_inf _ _
  rw [← this, h.disj, smul_zero]

end Rx

lemma tendsto_smul_wideRects (hc : 0 < c) : Tendsto (c • ·) wideRects wideRects := by
  apply tendsto_wideRects.mpr
  simp only [Prod.smul_fst, Prod.smul_snd, Pole.width_smul]
  exact ⟨tendsto_width_x.const_mul_atTop hc, tendsto_width_y.const_mul_atTop hc⟩

namespace PairSheet

variable (W : PairSheet C)

lemma rescale_swap (hc : 0 < c) : (W.rescale hc).swap = W.swap.rescale hc := rfl

lemma rescale_lower (hc : 0 < c) (D A) :
    (W.rescale hc).lower D A = W.lower (c • D) (c • A) := by
  unfold lower
  change (W.rescale hc).cut _ = W.cut _
  rw [rescale_cut]
  apply W.cut_congr
  exact ((OrderIso.smulRight hc).map_inf (D-A) D).trans
    (congrArg (· ⊓ c • D) (smul_sub c D A))

lemma rescale_test (hc : 0 < c) (D x y) :
    (W.rescale hc).test D x y = W.test (c • D) (x.rescale hc) (y.rescale hc) := by
  unfold test testOn
  simp [rescale_lower, Tick.pole_rescale]

section

variable [SubobjectComplete C]

lemma rescale_vanish (hc : 0 < c) (D p) :
    (W.rescale hc).vanish D p = W.vanish (c • D) (c • p) := by
  apply le_antisymm
  · refine (le_vanish (W := W) (D := c • D) (p := c • p)).mpr ?_
    rintro x y h
    obtain ⟨x, rfl⟩ := Tick.rescale_surjective hc x
    obtain ⟨y, rfl⟩ := Tick.rescale_surjective hc y
    rw [← rescale_test]
    exact (W.rescale hc).vanish_le_test _ ((p.qual_rescale _ _ hc).mp h)
  · refine (le_vanish (W := W.rescale hc) (D := D) (p := p)).mpr (fun x y h => ?_)
    rw [rescale_test]
    exact W.vanish_le_test _ (h.rescale hc)

lemma rescale_kernel (hc : 0 < c) (D P) :
    (W.rescale hc).kernel D P = W.kernel (c • D) (c • P) := by
  simp only [kernel_eq, rescale_vanish, rescale_lower, Rx.seam_smul, Rx.pins_smul]

end

variable {W} {r : ℝ} [Length C]

lemma HasLengths.rescale (h : W.HasLengths r) (hc : 0 < c) :
    (W.rescale hc).HasLengths (c^2 * r) := by
  intro D
  rw [rescale_obj, h, Prod.smul_fst, Prod.smul_snd, Pole.width_smul,
    Pole.width_smul, posPart_mul_of_pos hc, posPart_mul_of_pos hc]
  ring

variable [Length.Complete C]

lemma HasGuard.rescale (h : W.HasGuard) (hc : 0 < c) :
    (W.rescale hc).HasGuard := by
  intro P Q V hs
  filter_upwards [(tendsto_smul_wideRects hc).eventually (h (hs.rescale hc))] with D hD
  rw [rescale_lower, rescale_kernel, rescale_kernel,
    show c • ((0,V) : Pole × Pole) = (0, c • V) from by simp]
  exact hD

lemma IsTight.rescale (h : W.IsTight r) (hc : 0 < c) :
    (W.rescale hc).IsTight (c^2 * r) where
  lengths := h.lengths.rescale hc
  nullLength {p} hp hs hn D := by
    rw [rescale_vanish]
    change size (W.vanish _ _) = _
    rw [h.nullLength (smul_nonneg hc.le hp) (hs.smul c) (hn.smul c)]
    simp only [Prod.smul_fst, Prod.smul_snd, Pole.width_smul, Profile.mu_smul, Profile.nu_smul,
      ← mul_sub, posPart_mul_of_pos hc]
    ring
  pullback {p} hp hs {D E} le := by
    rw [rescale_vanish, rescale_vanish, rescale_incl]
    exact h.pullback (smul_nonneg hc.le hp) (hs.smul c) (smul_le_smul_of_nonneg_left le hc.le)
  eventualLength {p} hp hs hk := by
    filter_upwards [(tendsto_smul_wideRects hc).eventually
      (h.eventualLength (smul_nonneg hc.le hp) (hs.smul c) (hk.smul c))] with D hD
    rw [Rx.ofSeam_smul, Rx.B_smul] at hD
    rw [rescale_vanish]
    change size (W.vanish _ _) = _
    rw [hD]
    ring

lemma IsSharp.rescale (h : W.IsSharp r) (hc : 0 < c) :
    (W.rescale hc).IsSharp (c^2 * r) :=
  ⟨h.toIsTight.rescale hc, HasGuard.rescale h.guardRule hc,
    (HasGuard.rescale (W := W.swap) h.guardSwap hc)⟩

end PairSheet

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
