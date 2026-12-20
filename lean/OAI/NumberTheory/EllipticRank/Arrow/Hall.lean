module
public import OAI.NumberTheory.EllipticRank.Arrow.Score
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.Arrow.Chime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)
instance (z : Performance) : (no_index z.G).Light z.input.marks := z.input.marks_light

/-- Zone from mark. -/
def inscription (x : z.Mark) : m.C.Zone z.pairWire :=
  m.useOre _ (z.fine_note x)

@[legal] theorem legal_inscription : Legal (z.inscription m) := by unfold inscription; legal

theorem dim_inscription (x) :
    z.rate x =ₐ[z.G.v] (z.inscription m x).dim.val := by
  rw [← z.norm_note x]; exact m.dim_ingot (z.fine_note x)

theorem ht_inscription (x) :
    (m.ht (z.inscription m x)).val ≤ₐ[z.G.v] z.cost x := by
  rw [← z.fee_note x]; exact m.ht_ingot (z.fine_note x)

/-- First projection of full-pair inscription. Whole since full rate
(two volumes) forces this to saturate the volume bound. -/
@[implicit_reducible] def hall : m.C.Obj :=
  ((z.inscription m z.full).image (@Knobs.fst z.input.knobs z.padWire z.padWire)).obj

theorem cap (U : m.C.Zone z.padWire) :
    U.dim ≤ z.G.res z.volume := by
  rw [← z.pad_sz]; exact m.vol_bound _

private theorem hallVol :
    (z.hall m).num.dim = z.G.res z.volume := by
  let U := z.inscription m z.full
  let Y := U.image (@Knobs.snd z.input.knobs z.padWire z.padWire)
  have vd : U.dim = z.G.res z.volume + z.G.res z.volume := by
    have := z.dim_inscription m z.full
    rw [rate_full] at this
    dsimp [U]; rtrop

  refine (z.cap m _).antisymm ?_
  have h : U ≤ (z.hall m).num.prod Y := by
    intro t a ha
    exact Zone.mem_prod.mpr ⟨Zone.act_mem_image _ ha,Zone.act_mem_image _ ha⟩
  have h := Zone.dim_mono h
  rw [vd, Zone.dim_prod] at h
  exact le_of_add_le_add_right (h.trans (by gcongr; exact z.cap m _))

instance : (z.hall m).Whole where
  den := rfl
  le V := by
    rw [← sup_eq_left]
    symm
    apply Zone.eq_of_le_of_dim_ge le_sup_left
    rw [hallVol]; exact z.cap m _

theorem dim_hall :
    (z.hall m).dim = z.G.res z.volume := (Lucid.dim _).trans (z.hallVol m)

theorem ht_hall :
    m.ht (z.hall m).num = 0 := by
  apply (m.ht_isWeight.nonneg _).antisymm'
  apply (m.ht_isWeight.image_le ..).trans
  have := z.ht_inscription m z.full
  rw [cost_full] at this
  rtrop

/-- Mark as relation on hall. -/
def line (x : z.Mark) : (Du (z.hall m)).Sub :=
  (Du (z.hall m)).subzone (z.inscription m x)

@[legal] theorem legal_line : Legal (z.line m) := by unfold line; legal

theorem zone_line (x) :
    (z.line m x).zone = m.ingot (z.note x) := rfl

theorem dim_line (x) :
    z.rate x =ₐ[z.G.v] (z.line m x).dim.val := by
  rw [Sub.dim_zone]; exact z.dim_inscription m x

end OAI.NumberTheory.EllipticRank.Casting.Performance
