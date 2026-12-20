module

public import OAI.NumberTheory.BSD.C08.Replace.Model
public import OAI.NumberTheory.BSD.C08.Replace.RealizedRed
public import OAI.NumberTheory.BSD.C04.RF.Strong
public import OAI.NumberTheory.BSD.C04.RF.Transport
public import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.Cat.LinkPreCompat
import OAI.NumberTheory.BSD.C04.RF.UI
import OAI.NumberTheory.BSD.C03.Slope.Law

/-!
# Box links in comparison

`Scene`: setting for centered renewal.
`Compare`: outcome of approximate-RF limit on induced intervals,
with generic comparisons on box slots.

We show this determines an RLink. In particular the explicit bridges
on reductions verify compatibility with crossings.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

namespace C08.Replace
open AC

structure Scene (R : Rot V G) (R' : Rot V' G) (S : AC.Strong A A')
    (T : AC.Transport u (fun _ => A) A') where
  K : ReSetting R R' S T
  c : I → ℝ
  (C X X' : I → A.Bundle)
  P : ∀ i, (C i).Pose (X i)
  shadow : ∀ i, (C i).Pose (X' i)
  run : R.Run u c 0 P shadow
  J : A'.Bundle
  l : T.Link X' J
  neutral : J.Neutral
  rank : J.rank = 1

variable (z : Scene R R' S T)

@[implicit_reducible] def Scene.M : V.Map V' where
  F := z.J.tensRight.comp S.toMap
  place p := ((V'.place p).placeLink_tensRight _).comp (z.K.mapPlace p)

structure Compare (x : MObj R) where
  model (i : I) : Model x (z.c i) (z.P i)
  y : RDiag A' pr
  dl : T.DLink (fun i => (model i).obj) y
  full : y.Full V'
  rho : y.rho = x.x.rho
  slot (B : Box) (w : ℝ) : z.M.WeakLink (x.x.slot B w) (y.slot B w)
  juxt (B : Box) (w : ℝ) : x.Juxtaposed B .full w z.c (fun _ => .refl _) z.shadow
    (fun i => (model i).frame.slot B w) u
  real (B : Box) (w : ℝ) : z.K.Realized x B .full w z.c (fun _ => .refl _) z.shadow
    (fun i => (model i).frame.slot B w) z.l.fiber (dl.slot B w).fiber (slot B w).fiber.iso

namespace Scene

theorem props [A'.Ambient] : z.M.F.RFProps V V' 1 := by
  have h := (z.J.tensRight_rfProps V' z.neutral).comp
    (S.rfProps (fun p => (z.K.mapPlace p).bare))
  rw [z.rank, mul_one] at h
  exact h

private def left (x : MObj R) :
    T.DLink (fun i => x.x.rten (z.X' i)) (z.M.F.diag x.x) where
  app v := z.K.spectate (x.x.obj v) z.l
  arrow e := Transport.Link.spectate_rel _ _ _ _
    (z.K.rel_map (x.x.map e).fiber) ((z.M.F.droot x.x).arrow e)

end Scene

variable {z} {x : MObj R}

namespace Compare

variable (d : Compare z x)

theorem res {B D} (h : D ≤ B) (w : ℝ) :
    (d.slot B w).fiber.relHom (d.slot D w).fiber
      (x.x.res h w).fiber (d.y.res h w).fiber := by
  rw [AddFun.Link.relHom_iff]
  exact ((d.real B w).square (d.real D w) _ (fun i => x.x.res h _)
    (fun _ p => (x.pre.toRLaw.resHom h).natural_leap p ..)
    (fun i => (d.model i).frame.res h w) (d.dl.rel_res h w).fiber).symm

theorem srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (d.slot B a).fiber.relHom (d.slot B b).fiber
      (x.x.srad B p h).fiber (d.y.srad B p h).fiber := by
  rw [AddFun.Link.relHom_iff]
  exact ((d.real B a).square (d.real B b) _
    (fun i => x.x.srad B p (add_le_add_left h (z.c i)))
    (fun _ q => (x.pre.slot_law B).leap q p h _)
    (fun i => (d.model i).frame.srad B p h) (d.dl.rel_srad B p h).fiber).symm

omit [A.Tensor] in
private theorem neutral_bar {C X : A.Bundle} {P : C.Pose X} (hp : P.IsClear) :
    P.bar.Neutral := by
  have g (U : P.bar.Cut) : P.bar.deg U = C.deg (P.π.fiber.comap U) := by
    rw [P.π.deg_comap P.surjective, P.ker_π, hp.lo.2, zero_add]
  constructor
  · have e : P.bar.deg ⊤ = 0 := (g ⊤).trans (by simpa using hp.lo.1.1)
    simpa using e
  · intro U
    rw [g]
    simpa using hp.lo.1.2 _

section left

variable [A.Ambient] [SlotAPI]

private theorem left_desc (x : MObj R) {C X : A.Bundle} {P : C.Pose X} (hp : P.IsClear)
    (p : pr) {t B D} (h : CrossSpec p t B D) (w : ℝ) :
    (((Bundle.Pose.full (x.x.slot B w)).tens P).red (V.place p) t).Desc
      (((Bundle.Pose.full (x.x.slot D w)).tens P).red (V.place p) t)
      ((x.x.rten C).cross (V.place p) t B D w)
      ((x.x.rten X).cross (V.place p) t B D w) := by
  have c := x.pre.rten hp.lo.1
  have b := x.pre.rten (neutral_bar hp)
  have a := x.pre.rten hp.neutral
  exact .of_square ((x.x.rten P.bar).cross (V.place p) t B D w)
    (c.natural_cross b (x.x.id.rten P.π) (c.hasCross p h) (b.hasCross p h) w)
    (a.natural_cross b (x.x.id.rten P.ι) (a.hasCross p h) (b.hasCross p h) w)

end left

private theorem flight (z : Scene R R' S T) (x : MObj R) (B : Box) (w : ℝ) (i : I) :
    x.flight B .full w z.c (fun _ => .refl _) u i =
      ((x.x.rten (z.C i)).slotRad B).leap (V.escaping u i) w (z.c i) :=
  ((x.x.slotRad B).leap_rten (z.C i) ..).symm

variable [A.Ambient] [A'.Ambient] [T.IsLimit] [R.Rich] [InduceAPI] [SlotAPI] [SharpAPI]

theorem cross (p : pr) {t B D} (h : CrossSpec p t B D) (w : ℝ) :
    ((d.slot B w).red p t).relHom ((d.slot D w).red p t)
      (x.x.cross (V.place p) t B D w) (d.y.cross (V'.place p) t B D w) := by
  have pre := x.pre.map (z.M.F.droot x.x) z.props
  refine ((z.M.F.droot x.x).rel_cross (z.M.place p).bare pre (x.pre.hasCross p h) w).relink _ _ ?_
  symm
  have c E := (d.real E w).covers_red (d.juxt E w) p t
  have a i := (x.pre.rten (z.run.shadow.clear i).neutral).hasCross p h
  choose f b desc using fun i => (d.model i).cross p h
  let g i := (x.x.rten (z.C i)).cross (V.place p) t B D
  refine (c B).natural (c D) (fun i => g i w) (fun i => g i (w + z.c i))
    ((z.left x).rel_cross (z.K.place p).bare pre a w)
    (d.dl.rel_cross_of_isCross (z.K.place p).bare d.full.toPre b w)
    (fun i => left_desc x (z.run.shadow.clear i) p h w) (fun i => desc i w) (fun i => ?_)
  rw [flight, flight]
  exact BDiag.IsCross.leap ((d.model i).pre.hasCross p h) _ _ _

@[implicit_reducible] def link : z.M.RLink x.x d.y where
  slot := d.slot
  res := d.res
  srad := d.srad
  cross := d.cross

theorem arrow {x' : MObj R} (d' : Compare z x') (f : x.x ⟶ᴰ x'.x)
    (hf : x.masks.Respects x'.masks f) :
    ∃ g, d.link.Rel d'.link f g := by
  choose g desc using fun i => (d.model i).arrow (d'.model i) f hf
  refine ⟨d.dl.map d'.dl g, fun B w => (AddFun.Link.relHom_iff ..).mpr ?_⟩
  exact ((d.real B w).square (d'.real B w) _ (fun i => f.slot B (w + z.c i))
    (fun _ p => (f.slotRad B).natural_leap p ..)
    (fun i => desc i _) ((d.dl.rel_map d'.dl g) _).fiber).symm

end Compare
end C08.Replace
end OAI.NumberTheory.BSD
