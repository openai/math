module
public import OAI.NumberTheory.EllipticRank.Rebase.Tide
public import OAI.NumberTheory.EllipticRank.Rebase.Duo
public import OAI.NumberTheory.EllipticRank.Rebase.Shadow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

section
open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Sends.neg (h : Sends r s f f') : Sends r s (-f) (-f') := by
  simpa using (Sends.zero h.source h.target).sub h

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s x y A} (hs : b.paper.Live s)
variable (hx : b.paper.Wide x) (hy : b.paper.Wide y)
variable (ha : b.paper.CheapB A)
include hs hx hy ha

theorem sends_row :
    Sends (couple (b.rx x) (b.rx y)) (b.rx s.mu) (z.row s x y A) (b.paper.row s x y A) :=
  ((b.sends_br hs ha).comp (b.sends_ev hs hx.width)).neg.copair (b.sends_ev hs hy.width)

theorem lay :
    b.paper.MM s x y A = ((couple (b.rx x) (b.rx y)).down (z.row s x y A).ker).zone := by
  have e := b.sends_row hs hx hy ha
  rw [← b.paper.row_ker,e.ker
    ((b.fx (b.slim hx.width)).prod (b.fx (b.slim hy.width))) (b.fx (b.slim hs.mu))
    ((le_trans inf_le_right (b.syncL.row hs (b.width hx.width) (b.wide hy) (b.cheapB ha)).ge))]

theorem lift_MM {p} (hp : z.Has p) (g : z.FliesB s p .canon .canon A) :
    z.red₂ p (b.paper.MM s x y A) =
      ((couple (b.rf₂ x p) (b.rf₂ y p)).down (z.row₂ s p x y A).ker).zone := by
  have i := b.slim hx.width
  have j := b.slim hy.width
  have c := (b.ax i).prod (b.ax j)
  have h := (b.af₂ i hp).prod (b.af₂ j hp)
  rw [b.lay hs hx hy ha,c.down_zone,h.down_zone]
  exact red_hem z.Q.toQBar hp c.lo h.lo (z.Q.red_prod ..)
    (b.syncL.row_sync hs hp (b.wide hx) (b.wide hy) (b.cheapB ha) g).1
    (b.syncU.row_sync hs hp (b.wide hx) (b.wide hy) (b.cheapB ha) g).1

theorem clear_shadow {p} (hp : z.Has p) (g : z.FliesB s p .canon .canon A)
    {f : b.paper.Y₂ s p ⟶ₕ b.paper.Y₂ s p}
    (h : Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p (z.atPrime p A)) f) :
    b.paper.shadow s p x y A ≤ f.graph := by
  rw [Plates.shadow, Hom.image_le, ← toll_ker]
  have t := (h.comp (b.sends_ey₂ hs hp hx.width)).neg.copair (b.sends_ey₂ hs hp hy.width)
  intro _ w m
  obtain ⟨a,d,i,rfl⟩ := mem_hull.mp m
  obtain ⟨v,k,r⟩ := mem_down.mp (((Sub.view_mem (h := i)).mpr ((b.lift_MM hs hx hy ha hp g).le d)
  ))
  have e := t.sends r
  change Match _ (z.row₂ s p x y A v) _ at e
  rw [Hom.mem_ker.mp k] at e
  exact Hom.mem_ker.mpr (h.target.eq e Match.zero)

end Span

end OAI.NumberTheory.RankCircuits.Square
