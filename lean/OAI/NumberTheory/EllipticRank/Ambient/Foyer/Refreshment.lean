module
public import OAI.NumberTheory.EllipticRank.Ambient.Tuning
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Showpiece
variable {z : Playhouse} (b : Showpiece z) (v : View) (r : Rack)

lemma restrict_roof (x) : (b.plates v r).restrict (z.roofZone v r) x = ⊤ := by
  rw [← Obj.Sub.zone_inj, Obj.Sub.zone_top]
  let X := (b.plates v r).V x
  change z.roofZone v r ⊓ X.num ⊔ X.den = X.num
  rw [inf_eq_right.mpr (z.roof_top ..), sup_eq_left.mpr X.le]

/-- Top supplied by whole rack object from Arrow; synchronizes on every section. -/
theorem sync_roof : Sync (b.plates v r) (z.roofZone v r) where
  ht := z.ht_roof ..
  track _ := z.roof_top ..
  dim_restrict hx := by
    rw [Sheets.mass, restrict_roof, restrict_roof, Obj.Sub.dim_top, Obj.Sub.dim_top,
      (b.plates v r).dim_V_mass hx, (b.plates v r).dim_V_mass (by trop), Scale.res_one,
      mul_one]
  ev _ _ := by rw [restrict_roof, restrict_roof]; exact le_top
  ev_extra _ _ _ := by rw [restrict_roof, restrict_roof]; exact le_top
  br _ _ := by rw [restrict_roof]; exact le_top

theorem rooted (air : ∃ a : Air (b.plates .mid r), AirPage a) :
    Rooted (b.plates .mid r) where
  toPages := b.pages ..
  toPlusPage := b.plus ..
  mesh := z.mesh _
  has_air := air
  top := ⟨_,b.sync_roof _ _, z.roof_top _ _⟩
  prime_small {p} hp := by trop [z.size.num p hp]
  mid := rfl
  sharp := rfl
  roomy := rfl
  sharper := by trop
  large_n := by trop [z.sound.facts]
  lanes := by
    -- As in Desk.Roost.log_volume
    have hl : hlog (hcard (b.plates .mid r).L) ≤ Slack 640000000 := by
      rw [← hlog_Cloud]
      have p : (0 : ℝˢ) < hcard (b.plates .mid r).L := by trop
      have h : (hcard (b.plates .mid r).L : ℝˢ) ≤ Cloud 640000000 := z.size.lanes
      standardize with h p; exact Real.log_le_log p h
    have p : (1 : ℝˢ) ≤ hcard (b.plates .mid r).L := by trop
    have nn : 0 ≤ hlog (hcard (b.plates .mid r).L) := by
      standardize with p; exact Real.log_nonneg p
    trop only [hl,nn,z.sound.facts]

theorem watered_mid (air : ∃ a : Air (b.plates .mid .big), AirPage a)
    (sale : (b.plates .mid .big).Sale) : Watered (b.plates .mid .big) where
  rooted := b.rooted _ air
  unit := rfl
  rebate := z.rebate _
  sale := sale

end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
