module
public import OAI.NumberTheory.EllipticRank.Rebase.CropGap
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true) [Rooted z]

omit [Rooted z] in
theorem onDouble_sup {x p} (hp : z.Has p) {U V : (z.V x).Sub}
    (h : z.onDouble p (U ⊓ V) = z.onDouble p U ⊓ z.onDouble p V) :
    z.onDouble p (U ⊔ V) = z.onDouble p U ⊔ z.onDouble p V := by
  symm
  apply Sub.eq_of_le_of_dim_ge (sup_le (z.onDouble_mono p le_sup_left)
    (z.onDouble_mono p le_sup_right))
  have d := Sub.dim_inf_add_sup (z.onDouble p U) (z.onDouble p V)
  rw [← h,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,(z.free_onDouble hp _).dim,
    ← mul_add,← Sub.dim_inf_add_sup,mul_add] at d
  rw [(z.free_onDouble hp _).dim]
  exact (add_left_cancel d).ge

theorem vx_rebate {x y A p} (hp : z.Has p) (t : z.Pass x y A)
    {U : (z.V x).Sub} {D S : (z.V y).Sub}
    (h : (z.vx x y A).image U ⊔ D = S) :
    (z.onDouble p S).leak ((z.vy₂ p x y A).image (z.onDouble p U) ⊔ z.onDouble p D) ≤
      (1+z.Q.δ)*(z.height U.zone + z.height D.zone) := by
  subst S
  rw [Sub.leak_eq, sup_eq_left.mpr (sup_le (z.onDouble_vy t hp le_sup_left)
    (z.onDouble_mono p le_sup_right))]
  have g :
      2*z.B*((z.vx x y A).image U).leak D -
        ((z.vy₂ p x y A).image (z.onDouble p U)).leak (z.onDouble p D) ≤
      (1+z.Q.δ)*(z.height U.zone + z.height D.zone) := by
    obtain ⟨i,xi⟩ := z.vx_desc t
    obtain ⟨j,yj⟩ := z.vy₂_desc hp t
    rw [← Sub.leak_zone, xi, i.zone_image,Zone.leak_eq,sup_assoc,
      sup_eq_right.mpr D.lo, ← Zone.leak_eq,
      ← Sub.leak_zone,yj,j.zone_image,Zone.leak_eq _ (z.onDouble p D).zone,sup_assoc,
      sup_eq_right.mpr (z.onDouble p D).lo, ← Zone.leak_eq,
      z.zone_onDouble,z.zone_onDouble]
    exact z.Q.rebate_one hp _ _ _
  rw [Sub.leak_eq,mul_sub,Sub.leak_eq,(z.free_onDouble hp _).dim] at g
  rw [(z.free_onDouble hp _).dim]
  linarith only [g]

end Plates

theorem Params.full_powMat (z : Params) (p e) : z.Full (z.powMat p e) := by
  unfold powMat
  apply z.full_scalar
  standardize
  exact zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

theorem flat_restrict (x) : z.height (z.restrict U x).zone = 0 := by
  rw [z.zone_restrict]
  exact z.Q.ht_zero_inf u.ht (z.ht_v x)

theorem ev_red {s p y} (hs : z.Live s) (hp : z.Has p) (hy : z.Wide y) :
    z.onDouble p ((z.ev s y).preimage (z.restrict U s.mu)) =
      (z.ey₂ s p y).preimage (z.knot₂ U s p) := by
  rw [← u.ev_eq hs hy.width (by trop), ← u.ey₂_eq hs hp hy,
    Hom.preimage_image, Hom.preimage_image]
  have e : z.onDouble p (z.ev s y).ker = (z.ey₂ s p y).ker := by
    rw [← Sub.zone_inj,z.zone_onDouble,(z.ey₂_wide hs hp hy).2]
  rw [sup_comm,z.onDouble_sup hp (by rw [e]; exact (u.kernel_eye hs hp hy).1.symm),e,sup_comm]
  rfl

end Sync

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)

/-- Bound this height from below to obtain `GainLaw`.
Inside upper-cut reading, the preimage by evaluation of lower-cut target. -/
def guard (s y) :=
  (z.ev s y).preimage (z.restrict b.L s.mu) ⊓ z.restrict b.U y

theorem guard_gen {s y A} (hs : z.Live s) (hy : z.Width y)
    (t : z.Pass s.mu y A) (f : z.Full A) :
    (z.vx s.mu y A).image (z.restrict b.U s.mu) ⊔ b.guard s y = z.restrict b.U y := by
  have j := b.syncU.vx t
  have i : (z.ev s y).image ((z.vx s.mu y A).image (z.restrict b.U s.mu)) = z.restrict b.U s.mu := by
    refine Sub.eq_of_le_of_dim_ge ((Hom.image_mono _ j).trans (b.syncU.ev hs hy)) ?_
    rw [← Hom.image_comp,z.ev_vx hs t,z.ev_self hs,Hom.comp_id,
      (z.ver_full hs t.cheap f).1.dim_image]
  rw [guard, ← sup_inf_assoc_of_le _ j,inf_eq_right]
  have k := Hom.image_le.mp (b.syncU.ev hs hy)
  rw [← i,Hom.preimage_image,sup_comm] at k
  exact k.trans (sup_le_sup le_rfl (Hom.ker_le_preimage ..))

/-- Pre-quotient single-mask price lower bound, by reduction rebate. -/
theorem guard_floor {s y} (hs : z.Live s) (hy : z.Wide y) :
    z.G.res ((y-s.mu)*s.nu) * b.amount ≤ (1+z.rate)*z.height (b.guard s y).zone := by
  obtain ⟨p,hp⟩ : ∃ p, z.Has p := ⟨_,z.q_mem⟩
  let e := z.step p (y-s.mu)
  have he : z.Seat e := by unfold e; trop
  rw [Scale.res_mul (by trop) (by trop), show z.G.res (y-s.mu) = z.G.res (z.fare p e) by unfold e; rtrop,
    ← Scale.res_mul (by unfold e; trop) (by trop)]
  have t : z.Pass s.mu y (z.powMat p e) := z.pass_power hs.mu hy.width (by unfold e; trop)
  have r := z.vx_rebate hp t (b.guard_gen hs hy.width t (z.full_powMat ..))
  rw [b.syncU.flat_restrict _,zero_add] at r
  apply le_trans (b.wind_gap hs hp he)
  refine le_trans ?_ r
  refine le_trans ?_ ((z.ey₂ s p y).leak_image_le ..)
  rw [← b.syncU.ey₂_eq hs hp hy]
  apply Sub.leak_anti_right
  rw [Hom.image_sup,← Hom.image_comp,z.ey₂_vy₂ hs hp t, Hom.image_comp]
  refine sup_le ((Hom.image_le_range ..).trans le_sup_right) (le_trans ?_ le_sup_left)
  rw [Hom.image_le, ← b.syncL.ev_red hs hp hy]
  exact z.onDouble_mono p inf_le_left

end Span

end OAI.NumberTheory.RankCircuits.Square
