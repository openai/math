module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

theorem zone_double {plain} (z : Plates plain) {x} (p) (U : (z.V x).Sub) :
    (z.onDouble p U).zone = z.red₂ p U.zone := by
  change _ ⊓ z.red₂ p (z.v x) ⊔ z.den₂ p = _
  rw [inf_eq_left.mpr (z.Q.red_mono p U.hi), ← z.red_den,
    sup_eq_left.mpr (z.Q.red_mono p U.lo)]

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

set_option maxHeartbeats 300000
variable [Pages z]

theorem getTrayPage : TrayPage o.out where
  free_Y₂_mass := by
    intro s p h1 h2
    ferry F.tune using @TrayPage.free_Y₂_mass false z _ s p h1 h2
    trop [ρ.bigger]
  ey₂_wide := by
    intro s p x h k e
    have h' := z.ey₂_wide h k e
    rw [← zone_double, HX.Obj.Sub.zone_inj] at h' ⊢
    ferry F.tune using h'
  roll_le_tray := by
    intro s p q h1 h2 h3 m
    ferry F.tune using @TrayPage.roll_le_tray false z _ s p q h1 h2 h3 m
  pour_surj := by
    intro s p q h1 h2 h3 m
    ferry F.tune using @TrayPage.pour_surj false z _ s p q h1 h2 h3 m
  pour_ker := by
    intro s p q h1 h2 h3 m
    ferry F.tune using @TrayPage.pour_ker false z _ s p q h1 h2 h3 m
  tray_unwind := by
    intro s p q h1 h2 h3
    ferry F.tune using @TrayPage.tray_unwind false z _ s p q h1 h2 h3
  tray_dim_mass := by
    intro s p q m h1 h2 h3 h4
    ferry F.tune using @TrayPage.tray_dim_mass false z _ s p q m h1 h2 h3 h4
    all_goals trop [ρ.bigger,z.log_mod _ z.q_mem]
  pour_sub := by
    intro s p q m n h1 h2 h3 h4 h5 h6
    ferry F.tune using @TrayPage.pour_sub false z _ s p q m n h1 h2 h3 h4 h5 (F.flies.mpr h6)
  ey₂_vy₂ := by
    intro s p x y A h1 h2 h3
    ferry F.tune using @TrayPage.ey₂_vy₂ false z _ s p x y A h1 h2 (F.pass h3)
  res₂_ey₂ := by
    intro s t p x h1 h2 h3 h4
    ferry F.tune using @TrayPage.res₂_ey₂ false z _ s t p x h1 h2 h3 h4
  pour_res := by
    intro s t p q m h1 h2 h3 h4 h5
    ferry F.tune using @TrayPage.pour_res false z _ s t p q m h1 h2 h3 h4 h5
  pour_ver := by
    intro s p q m n A h1 h2 h3 h4 h5 h6 h7
    ferry F.tune using @TrayPage.pour_ver false z _ s p q m n A h1 h2 h3 h4 h5 h6 (F.flies.mpr h7)
  pour_ey := by
    intro s p q x h1 h2 h3 h4
    ferry F.tune using @TrayPage.pour_ey false z _ s p q x h1 h2 h3 h4
  pour_more := by
    intro s p q q' m h1 h2 h3 h4 h5 h6
    ferry F.tune using @TrayPage.pour_more false z _ s p q q' m h1 h2 h3 h4 h5 h6

theorem getEdgePage : EdgePage o.out where
  fly_edge_cleared := by
    intro s t p m n A h1 h2 h3 h4 h5 h6 h7
    ferry F.tune using @EdgePage.fly_edge_cleared false z _ s t p m n A h1 h2 h3 h4 h5 (F.flies.mpr h6) (F.flies.mpr h7)

theorem getMaskPage : MaskPage o.out where
  emit_MM := by
    intro s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 h9
    ferry F.tune using @MaskPage.emit_MM false z _ s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 (F.flies.mpr h9)
