module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.VerticalStitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

/-- Vertical offering sufficient for SectionPage; fields outside
the section contract are idle stubs. -/
def stub [Bound z] : Printing z where
  permit := ★[k := z.k, L := z.L](fun _ _ _ _ _ => False)
  vx := vx z
  vy₂ := vy₂ z
  vy := vy z
  ev _ _ := 0
  br _ _ := 0
  res _ _ := 0
  rad _ _ := 0
  Y _ _ _ := (⊥ : z.H.Zone z.w).obj
  ey _ _ _ := 0
  resY _ _ _ _ := 0
  radY _ _ _ _ := 0
  fly _ _ _ _ _ := 0
  cost _ _ _ := 0
  Y₂ _ _ := (⊥ : z.H.Zone z.w).obj
  ey₂ _ _ _ := 0
  ver₂ _ _ _ := 0
  res₂ _ _ _ := 0
  tray _ _ _ _ := ⊥
  pour _ _ _ _ := 0
  Lens _ _ _ := (⊥ : z.H.Zone z.w).obj
  lo _ _ _ := 0
  hi _ _ _ := 0
  focus _ _ _ _ _ := 0
  beam _ _ _ _ _ := 0
  cut _ _ _ := 0
  arc _ _ _ _ := 0
  legal_vx := by legal
  legal_vy₂ := by legal
  legal_vy := by legal
  legal_ev := by legal
  legal_br := by legal
  legal_res := by legal
  legal_rad := by legal
  legal_Y := by legal
  legal_ey := by legal
  legal_resY := by legal
  legal_radY := by legal
  legal_fly := by legal
  legal_cost := by legal
  legal_Y₂ := by legal
  legal_ey₂ := by legal
  legal_ver₂ := by legal
  legal_res₂ := by legal
  legal_tray := by legal
  legal_pour := by legal
  legal_Lens := by legal
  legal_lo := by legal
  legal_hi := by legal
  legal_focus := by legal
  legal_beam := by legal
  legal_cut := by legal
  legal_arc := by legal

/-- The stub fulfills SectionPage. -/
theorem page [Bound z] : SectionPage ⟨z,stub z⟩ where
  unit_nonneg := Bound.unit_nonneg
  dim_V_mass {x} h := by
    change (z.v x).obj.dim = _
    rw [Zone.dim_obj]
    change z.Width _ at h
    exact Bound.dim (by trop)
  dim_V_bound_mass x := by
    change (z.v x).obj.dim ≤ _
    rw [Zone.dim_obj]
    exact Bound.bound _
  ht_v := Bound.height
  ht_den := z.Q.ht_bot
  vx_desc h := ⟨Zone.desc_map _ _ _ (track_pass z h), vx_map z h⟩
  vy₂_desc hp h :=
    ⟨Zone.desc_map _ _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)), vy₂_map z hp h⟩
  slice_vy {p x y A} _ _ := by
    refine ⟨Hom.carries_rollIm .., ?_⟩
    ext t
    rw [Hom.comp_apply,Hom.comp_apply]
    exact (Hom.crop_proj _ _ (vy₂ z p x y A) t).symm
  vx_radix := radix z
