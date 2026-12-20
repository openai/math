module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.FrameRealize
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Vertical

/-!
# Word system, visibility and display read out from presentations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

def quat : Quat L.X L.σ where
  chart I _ _ _ := ⟨fun A => E.vertical (L.pick A) (L.tile I) (L.center I)⟩

def vis : C11.Vis L.X where
  mem A := E.Vis (L.pick A)

abbrev hm (x : QCol (I × L.σ)) : I → L.Mode := fun i => .H (separate x i)

abbrev vm (x : QCol (I × L.σ)) : I → L.Mode := fun i => .V (separate x i) 1

abbrev hor (A : (L.W I).Col) (x : QCol (I × L.σ)) :=
  L.realize.horizontal A (L.hm x)

def display : L.quat.Display where
  h A x := L.realize.horizontalLat A (L.hm x)

abbrev vd (A : (L.W I).Col) := (L.quat.chart I).D A

abbrev quadD (A : (L.W I).Col) (x : QCol (I × L.σ)) := (L.quat.probe x).D A

abbrev testD (A : (L.W I).Col) (Y : HMat (I × L.σ)) :=
  E.test (L.pick A) (L.tile I) (L.center I) Y

namespace Frame
variable {L} {A : (L.W I).Col} {p} (h : L.Frame p A) {u : E.D.G.Cut}
include h

theorem vis : L.vis.mem A u ↔ E.Vis p u :=
  let k := L.frame A
  k.live.vis_iff h.live (k.isom h)

theorem vertical : (L.vd A).Same (E.vertical p (L.tile I) (L.center I)) :=
  let k := L.frame A
  k.live.same_v h.live (k.isom h) _

theorem reg : (L.vd A).Reg u ↔ E.Regular p (L.tile I) u :=
  h.vertical.iff _

theorem hor (x) :
    L.hor A x = E.D.D (E.obj p (allH (pad (L.tile I) x)) (-(L.center I).quad x)) := by
  rw [Letter.hor, h.horizontal]
  unfold hm
  rw [shifts_H, configs_H, combine_separate]

theorem vhor (x) :
    L.realize.horizontal A (L.vm x) =
      E.D.D (E.obj p (allV (pad (L.tile I) x)) (-(L.center I).quad x)) := by
  rw [h.horizontal]
  unfold vm
  rw [shifts_V, configs_V, combine_separate]

theorem out :
    L.realize.Out A u ↔ (E.pack p 0 0).Wit u := by
  have t := h.pack (m := fun _ => .blank) (fun _ => trivial)
  rw [shifts_blank] at t
  exact t.wit_iff

end Frame

section
variable {A : (L.W I).Col} {u : E.D.G.Cut}

theorem le (hu : (L.vd A).Reg u) : u ≤ A.total.full := by
  rw [← (L.frame A).on.obj]
  exact ((L.frame A).reg.mp hu).1

theorem full (A : (L.W I).Col) : (L.vd A).Reg A.total.full := by
  rw [← (L.frame A).on.obj]
  exact (L.frame A).live.full

theorem reg (hu : (L.vd A).Reg u) (m) :
    (L.realize.horizontal A m).Reg u := by
  rw [(L.frame A).horizontal]
  exact (L.frame A).live.reg (L.at_configs m) hu _

theorem degree (hu : (L.vd A).Reg u) (m) :
    ((L.vd A).deg u).quad (L.coord m) = (L.realize.horizontal A m).deg u := by
  rw [(L.frame A).horizontal]
  exact (L.frame A).live.degree (L.at_configs m) (L.center I) hu

theorem coord_hm (x : QCol (I × L.σ)) : L.coord (L.hm x) = x := rfl

theorem deg (hu : (L.vd A).Reg u) (x) :
    (L.hor A x).deg u = ((L.vd A).deg u).quad x :=
  (L.degree hu (L.hm x)).symm

theorem deg' (hu : (L.vd A).Reg u) (x) :
    (L.quadD A x).deg u = (L.hor A x).deg u :=
  (L.deg hu x).symm

theorem dense (A : (L.W I).Col) :
    L.vis.lat A ⊆ closure {z | (L.display.cell A).d.Reg z} :=
  fun _ => (L.frame A).live.dense (L.frame A).on.obj

end

theorem agrees : L.realize.Agrees L.quat.words Quat.translate where
  reg _ m _ h := L.reg h m
  eq _ m _ h := L.degree h m
  wit A m _ hm h := ((L.frame A).pack hm).symm.wit
    ((L.frame A).live.wit (L.at_configs m) (L.isH_configs hm) h _)

theorem vis_valid : L.vis.Valid L.quat.words where
  reg h := Regular.vis h
  le {I} _ _ _ {A} _ h := by rw [← (L.frame A).on.obj]; exact h.1
  inf {I} _ _ _ {A} _ _ := (L.frame A).live.vis_inf
  sup {I} _ _ _ {A} _ _ := (L.frame A).live.vis_sup

variable (A : (L.W I).Col)

theorem quad_weak (x) : (L.quadD A x).Weak :=
  (L.frame A).live.weak_quad (L.center I) x

theorem test_weak {Y} (hY : 0 ≤ Y) : (L.testD A Y).Weak :=
  (L.frame A).live.weak_test (L.center I) hY

theorem ebase : (L.display.cell A).d.EBase := by
  have g : (L.vd A).Law := (L.frame A).live.vertical_law (L.center I)
  exact { sup := fun x y => g.sup x y
          inf := fun x y => g.inf x y
          bot := g.bot
          deg_bot := g.deg_bot
          supermod := fun x y => g.supermod x y
          top := L.full A }

theorem closed : (L.display.cell A).d.EClosed :=
  ((L.frame A).live.closed (L.center I)).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
