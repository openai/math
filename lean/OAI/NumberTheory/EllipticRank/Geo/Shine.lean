module

public import OAI.NumberTheory.EllipticRank.Geo.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable (σ : Design p) (b : Batch p)

/-- Copy count constraint, using final register capacity. -/
theorem tile_load (u : f.r.YID) :
    (Nat.card ((f.lamp σ b).Pairs u) : ℝ) ≤ p.e.s^21000 * f.r.C := by
  let Pairs := {j : f.Patch // f.tile j = u}
  let addr (j : Pairs) := (j.val.1.2,f.r.tail j.val.1.1 j.val.2)
  have ij : Function.Injective addr := by
    intro j k e
    obtain ⟨pass,rid⟩ := f.r.tail_inj (j.property.trans k.property.symm) (congrArg Prod.snd e)
    exact Subtype.ext (Prod.ext (Prod.ext pass (congrArg Prod.fst e)) rid)
  apply le_trans ((Nat.cast_le (α:=ℝ)).mpr (Nat.card_le_card_of_injective addr ij))
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
  rises [f.r.card_tail]

/-- x tile payload vs slots covered. -/
theorem room (i : f.Columns) (j : f.Patch) :
    Up p.e.margin (p.stock.weight (f.tilesX σ b i j)) (f.lamp σ b).payload := by
  have e := (f.r.tile_retention (atlas f.s).fine σ j.1.1 j.2).up
  rw [tilesX]
  have fw := f.farm_weight b f.source ⟨i.val,i.isLt.trans_le f.r.C_fit⟩ j.1 1
    (Inside f.r.side (f.r.cx σ j.1.1 j.2))
  dsimp only at fw
  rw [fw]
  have pay : (f.lamp σ b).payload = f.r.side^p.e.d *
      (f.s.total b.1.1 ^ p.e.d / f.s.level b.1.1 ^ (p.e.d+8)) := by
    simp [Panel.payload,sw,mul_pow]
    ring
  rw [pay]
  exact (e.widen (by rises)).mul_right (by rises)

theorem cover_x (i : f.Columns) (j : f.Patch) (q)
    (h : (((f.lamp σ b).rx j).core p.e.margin).Mem q) :
    ∃ x ∈ f.tilesX σ b i j,
      (p.stock.place x).tag = f.s.paint ∧ (p.stock.place x).box.Mem q :=
  f.farm_cover b f.source ⟨i.val,i.isLt.trans_le f.r.C_fit⟩ j.1 (mul_one _).symm
    (by rises) (by rises) (by rises) (f.r.cx_bound σ _ _) (f.core_x σ b h)

theorem cover_z (r : f.Rows) (j : f.Patch) (q)
    (h : (((f.lamp σ b).rz j).core p.e.margin).Mem q) :
    ∃ z ∈ f.tilesZ σ b r j,
      (p.stock.place z).tag = f.s.paint + f.i.stripe ∧ (p.stock.place z).box.Mem q := by
  rw [← f.paint]
  exact f.farm_cover b f.target ⟨r.val,r.isLt.trans_le f.r.R_fit⟩ j.1
    ((f.total_h _).trans (mul_comm ..))
    (by rises) (by rises) (by rises) (f.r.cz_bound σ _) (f.core_z σ b h)

theorem cover_y (r : f.Rows) (i : f.Columns) (u : f.r.YID) (q)
    (h : (((f.lamp σ b).ry u).core p.e.margin).Mem q) :
    ∃ y ∈ f.tilesY b r i u, (p.stock.brick y).active = f.i.tag ∧
      (p.stock.brick y).shift = f.i.stripe ∧ (p.stock.brick y).box.Mem q := by
  obtain ⟨d,hd⟩ := f.spark_cover b.1.1 u (x := q) (by
    intro m
    apply (f.core_y_shift σ b h m).trans
    gcongr
    exact mul_le_of_le_one_left (by rises) (sub_le_self _ (by rises)))
  exact ⟨_,⟨d,rfl⟩,rfl,rfl,hd⟩

end Step
end OAI.NumberTheory.EllipticRank.Geo
