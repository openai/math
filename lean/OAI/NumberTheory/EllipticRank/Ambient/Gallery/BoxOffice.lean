module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

lemma lineSums (k) :
    z.feed.normOre (z.lot k) = z.strings * z.view.rate (z.view.mask k) ∧
      z.feed.feeOre (z.lot k) = z.strings * z.view.cost (z.view.mask k) := by
  gstd
  let := Fintype.ofFinite F.T
  simp [Frame.normOre,Frame.feeOre,Production.Panel.lot,SlotList.total, SlotList.ofFamily,
    SlotList.wrap, Nat.card_eq_fintype_card]
  exact ⟨.inl rfl,.inl rfl⟩

variable {f : Advert z.toPlayhouse} {k : z.Ticket} {e fee : ℝˢ}

lemma mul_strings {a b : ℝˢ} (h : a ≤ₐ[z.G.v] b) :
    z.strings * a ≤ₐ[z.G.v] z.strings * b := by
  trop +ring [z.strings_spec,z.strings * (a-b)]

lemma le_dim_cable (keeps : f.Keeps z.v k e fee) (m : z.G.Mod e) :
    z.base.unit * z.G.res e ≤ (z.cable k).dim := by
  have l : z.strings * z.view.rate (z.view.mask k) =ₐ[z.G.v] (z.cable k).dim.val := by
    rw [← (z.lineSums k).1]; exact z.press.dim_ingot (z.lot_fine _)
  rw [z.unit,←Scale.res_mul z.strings_spec.2.2 m]
  rtrop only [m,l,z.strings_spec,z.mul_strings keeps.rate]

lemma fee_cable (keeps : f.Keeps z.v k e fee) (m : z.G.Mod fee) :
    z.base.height (z.cable k) ≤ z.base.unit * z.G.res fee := by
  have l : (z.base.height (z.cable k)).val ≤ₐ[z.G.v] z.strings * z.view.cost (z.view.mask k) := by
    rw [← (z.lineSums k).2]; exact z.press.ht_ingot (z.lot_fine _)
  rw [z.unit,←Scale.res_mul z.strings_spec.2.2 m]
  rtrop only [m,l,z.strings_spec,z.mul_strings keeps.cost]

lemma size_mod {x} (h : z.Size x) : z.G.Mod x := by
  trop only [z.v.range,z.facts,h]

variable [PrismAPI] [z.toPlayhouse.OffBook]

lemma le_dim_cube {x} (h : z.Size x) :
    z.base.unit * z.G.res x ≤ (z.cable (z.cubeKey x)).dim :=
  z.le_dim_cable (z.cube_keeps z.v h) (z.size_mod h)

lemma free_axis {x} (h : z.Size x) :
    z.base.height (z.axis x) = 0 := by
  have : z.base.G.Light z.base.primes := z.cfg.g_small
  refine le_antisymm ((z.base.Q.ht_isWeight.image_le ..).trans ?_) (z.base.Q.ht_isWeight.nonneg _)
  simpa only [Scale.res_zero,mul_zero] using z.fee_cable (z.cube_keeps z.v h) (by trop)

end Run

end OAI.NumberTheory.EllipticRank.Casting
