module
public import OAI.NumberTheory.EllipticRank.Rebase.Print
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughImage
public import OAI.NumberTheory.EllipticRank.Rebase.Ratio
public import OAI.NumberTheory.EllipticRank.Rebase.Couple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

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

variable [C.Rolls]

theorem Mounts.cost {S T : X.Sub} {p : S.obj ⟶ₕ Y} {q : T.obj ⟶ₕ Z} {g}
    (h : Mounts (Hom.id X) g p q)
    {B} (a : Wrap p B) (b : Wrap q B) :
    Z.dim - g.range.dim = T.dim - S.dim := by
  have i : S ≤ T := fun _ _ k => h.moves (Hom.mem_image.mpr ⟨_,k,by simp⟩)
  have range : g.range = q.image (T.inc.preimage S) := by
    ext z
    rw [Hom.mem_range,Hom.mem_image]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := a.onto y
      obtain ⟨t,e,k⟩ := h.lift x
      exact ⟨_, by simp [e], k⟩
    rintro ⟨t,s,rfl⟩
    obtain ⟨w,e,k⟩ := h.lift (S.inObj _ (Hom.mem_preimage.mp s))
    obtain rfl : w = t := T.inc_injective (by simp [e])
    exact ⟨_,k.symm⟩
  have ker : q.ker ≤ T.inc.preimage S := by
    rw [b.ker]
    intro _ x k
    exact Hom.mem_preimage.mpr (a.swells (T.inc.apply_mem_rollIm k))
  have d := q.dim_inf_ker_add_image (T.inc.preimage S)
  rw [inf_eq_right.mpr ker,← range,← T.inc_injective.dim_image (T.inc.preimage S),
    Hom.image_preimage,T.inc_range,inf_eq_right.mpr i] at d
  have e := q.dim_ker_add_range
  rw [b.onto.range,Sub.dim_top] at e
  change _ = T.dim at e
  linarith

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

instance flight : FlightPage b.paper :=
  ⟨z.flies_zero,z.flies_add,z.flies_neg,z.flies_mul,z.flies_res,z.flies_ok,
    z.flies_sep,z.flies_coherent,z.flies_twist,z.sub_shape,z.sub_sep,z.sub_ratio⟩

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem double_free :
    (b.paper.Y₂ s p).Free (show b.paper.G.R from (2 * z.B : z.G.R)) (b.amount * z.G.res s.mu) := by
  rw [amount,sub_mul]
  exact (b.fy₂ hs hp).free (z.free_Y₂_mass hs hp) (b.syncL.free_knot₂ hs hp) (b.syncU.free_knot₂ hs hp)

theorem wraps (q m) : Wrap (b.paper.pour s p q m) z.B :=
  (b.pour_port hs hp q m).wrap (b.fy₂ hs hp)
    (by
      rw [drip_allot b.syncL hs hp,drip_allot b.syncU hs hp]
      exact b.fy hs hp m)
    (z.wrap_pour hs hp (allot_seat ..) m)
    (z.free_Y₂_mass hs hp) (b.syncU.free_knot₂ hs hp)

theorem ledger (m) :
    b.paper.cost s p m =
      (b.paper.tray s p 0 m).dim -
        (show b.paper.G.R from ((3 * z.B / 2) * (b.amount * z.G.res s.mu) : z.G.R)) := by
  change b.flood _ _ _ = (b.basin _ _ _ _).dim - _
  have d : (b.hot₂ s p).dim = _ := (b.double_free hs hp).dim
  rw [flood,ite_eq_left (And.intro hs hp),d]
  ring

variable {q m n} (hq : b.paper.Seat q) (hm : b.paper.Valid m) (hn : b.paper.Valid n)
include hm

theorem short_free :
    (b.paper.Y s p m).Free z.B (b.amount * z.G.res s.mu) := by
  rw [amount,sub_mul]
  exact (b.fy hs hp m).free (z.free_Y_mass hs hp (b.valid hm))
    (b.syncL.free_knot hs hp m) (b.syncU.free_knot hs hp m)

include hn

theorem sends_change (j : z.Sub s p m n) :
    Sends (b.ry s p m) (b.ry s p n) (z.changeY s p m n) (b.paper.changeY s p m n) :=
  b.sends_fly hs hp hm hn j

include hq

theorem spills (j : z.Sub s p m n) :
    Mounts (Hom.id _) (b.paper.changeY s p m n)
      (b.paper.pour s p q m) (b.paper.pour s p q n) :=
  (b.port hs hp hq hm).mount (b.port hs hp hq hn)
    (Sends.id (b.fy₂ hs hp).toPartial) (b.sends_change hs hp hm hn j)
    (z.pour_sub hs hp (b.seat hq) (b.valid hm) (b.valid hn) j)

theorem fee (j : z.Sub s p m n) :
    (b.paper.Y s p n).dim - (b.paper.changeY s p m n).range.dim =
      (b.paper.tray s p q n).dim - (b.paper.tray s p q m).dim :=
  (b.spills hs hp hq hm hn j).cost (b.wraps hs hp ..) (b.wraps hs hp ..)

omit hq

theorem invoice (j : z.Sub s p m n) :
    (b.paper.Y s p n).dim - (b.paper.changeY s p m n).range.dim =
      b.paper.cost s p n - b.paper.cost s p m := by
  rw [b.fee hs hp b.paper.zero_seat hm hn j,b.ledger hs hp,b.ledger hs hp]
  ring

theorem change_range (j : z.Sub s p m n) :
    (b.paper.changeY s p m n).range = (b.ry s p n).down (z.changeY s p m n).range := by
  have h := b.sends_change hs hp hm hn j
  have r := b.fy hs hp m
  have v := b.fy hs hp n
  exact h.range_down r v <| Hom.saturation
    (z.free_Y_mass hs hp (b.valid hm)) (z.free_Y_mass hs hp (b.valid hn))
    (b.syncU.free_knot hs hp _) (b.syncU.free_knot hs hp _)
    (half_lt_self z.B_pos) (z.change_half hs hp (b.valid hm) (b.valid hn) j) (h.high r v)

include hq

theorem tray_diff :
    (b.paper.tray s p q n).dim - (b.paper.tray s p q m).dim =
      b.paper.cost s p n - b.paper.cost s p m := by
  have e {a d} (ha : b.paper.Valid a) (hd : b.paper.Valid d) (j : z.Sub s p a d) :
      (b.paper.tray s p q d).dim - (b.paper.tray s p q a).dim =
        b.paper.cost s p d - b.paper.cost s p a :=
    (b.fee hs hp hq ha hd j).symm.trans (b.invoice hs hp ha hd j)
  have hr := hm.twist (b.paper.mod_gapBill hs hp hm hn)
  linarith [e hr hn (z.sub_gapBill ..), e hr hm (z.sub_twist ..)]

end Span

end OAI.NumberTheory.RankCircuits.Square
