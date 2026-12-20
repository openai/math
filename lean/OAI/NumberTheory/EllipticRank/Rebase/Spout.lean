module
public import OAI.NumberTheory.EllipticRank.Rebase.Calibration
public import OAI.NumberTheory.EllipticRank.Rebase.Hem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem scope {s p x} (hs : z.Live s) (hp : z.Has p) (hx : b.paper.Wide x) :
    (b.paper.ey₂ s p x).Surjective ∧
      (b.paper.ey₂ s p x).ker.zone = z.red₂ p (b.paper.ev s x).ker.zone := by
  have w := b.wide hx
  have i := b.slim hx.width
  have k := b.af₂ i hp
  have a := b.ax i
  have f := b.sends_ey₂ hs hp hx.width
  have v := b.fy₂ hs hp
  refine ⟨f.surj k.frames v (b.syncU.ey₂_eq hs hp w),?_⟩
  have j : b.paper.Live s := hs
  rw [f.ker k.frames v (by rw [b.syncL.ey₂_eq hs hp w]; exact inf_le_right),
    (b.sends_ev hs hx.width).ker a.frames (b.fx (b.slim j.mu))
      (by rw [b.syncL.ev_eq hs w.width (by trop)]; exact inf_le_right)]
  refine (k.down_zone _).trans (Eq.symm ?_)
  refine (congrArg (z.red₂ p) (a.down_zone _)).trans ?_
  have h {U} (u : Sync z U) :
      z.red₂ p ((z.restrict U x).zone ⊓ (z.ev s x).ker.zone) =
        (z.bind₂ U p x).zone ⊓ (z.ey₂ s p x).ker.zone := by
    rw [← Sub.zone_inf,← Sub.zone_inf,(u.kernel_eye hs hp w).1,z.zone_onDouble]
  exact red_hem z.Q.toQBar hp a.lo k.lo rfl (h b.syncL) (h b.syncU)

instance spout : TrayPage b.paper where
  free_Y₂_mass hs hp := b.double_free hs hp
  ey₂_wide hs hp hx := b.scope hs hp hx
  roll_le_tray hs hp _ m := (b.wraps hs hp _ m).swells
  pour_surj hs hp _ m := (b.wraps hs hp _ m).onto
  pour_ker hs hp _ m := (b.wraps hs hp _ m).ker
  tray_unwind hs hp hq := b.loose hs hp hq
  tray_dim_mass hs hp hq hm := b.basin_dim hs hp hq hm
  pour_sub hs hp hq hm hn j := b.spills hs hp hq hm hn j
  ey₂_vy₂ hs hp j := ((b.sends_ey₂ hs hp j.right).comp (b.sends_vy₂ hp j)).eq
    ((b.sends_ver₂ hs hp j.ok).comp (b.sends_ey₂ hs hp j.left)) (z.ey₂_vy₂ hs hp (b.pass j))
  res₂_ey₂ hs ht hp hx := ((b.sends_res₂ hs hp ht).comp (b.sends_ey₂ hs hp hx)).eq
    (b.sends_ey₂ (hs.mono ht) hp hx) (z.res₂_ey₂ hs ht hp (b.width hx))
  pour_res hs ht hp hq hm := (b.port hs hp hq hm).mount (b.port (hs.mono ht) hp hq hm)
    (b.sends_res₂ hs hp ht) (b.sends_resY hs hp ht hm)
    (z.pour_res hs ht hp (b.seat hq) (b.valid hm))
  pour_ver hs hp hq hm hn a f := (b.port hs hp hq hm).mount (b.port hs hp hq hn)
    (b.sends_ver₂ hs hp a) (b.sends_fly hs hp hm hn f)
    (z.pour_ver hs hp (b.seat hq) (b.valid hm) (b.valid hn) a f)
  pour_ey hs hp hq hx := (b.slice (b.slim hx) hp).2.mount
    (b.port hs hp hq b.paper.valid_canon)
    ((b.sends_ver₂ hs hp (z.ok_powMat ..)).comp (b.sends_ey₂ hs hp hx))
    (b.sends_ey hs hp hx)
    (z.pour_ey hs hp (b.seat hq) (b.width hx))
  pour_more {s p q r m} hs hp hq hr hm h := by
    have a : z.OK (z.powMat z.q ((r:ℤˢ)-q)) := by
      rw [show (r:ℤˢ)-q = ((r-q:ℕˢ):ℤˢ) by revert h; standardize; omega]
      exact z.ok_powMat ..
    exact (b.port hs hp hq hm).mount (b.port hs hp hr hm)
      (b.sends_ver₂ hs hp a) (Sends.id (b.fy hs hp m).toPartial)
      (z.pour_more hs hp (b.seat hq) (b.seat hr) (b.valid hm) h)

end Span

end OAI.NumberTheory.RankCircuits.Square
