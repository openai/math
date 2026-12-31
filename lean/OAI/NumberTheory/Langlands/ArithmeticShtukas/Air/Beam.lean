module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Shuttle
public import OAI.NumberTheory.Langlands.Wires.RunPort

/-!
# Broadcast the exact-width passive gear over the minus end
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Air.Beam
open Filter
open scoped Topology Ac
open LatticeModifications Lander Mirror
variable [Wires.ExtensionKit.{0,0}]

open Showroom Low
open scoped WindowOp

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (B : Cloud) [B.Central] (U : UFrame I)

abbrev receive (i : I) := B.op.tfCenterStrict (room B U i)

variable {B U} {R : Stage B.op} (s : Shuttle R U)
variable {d : ℝ} (hd : 0 < d)
variable {X Y : (loft B U).N}

abbrev antenna (R : Stage B.op) (hd : 0 < d) := gear R.door.recenter hd

abbrev Message (R : Stage B.op) (hd : 0 < d) (X : (loft B U).N) :=
  ∀ i : I, (antenna R hd).c.Cut (receive B U i X)

abbrev msg (x : Message R hd X) :=
  sendSub B U d X (fun i => R.door.cut hd (X := room B U i X) (x i))

lemma pair (x : Message R hd X) :
    s.ends.door.Pair hd (s.frame.stitch (X := X) x) (msg hd x) :=
  s.pair hd (fun i => (s.full hd (x i)).pair)

variable (R) in
lemma map (i : I) (f : Mor X Y) (x : Message R hd X) :
    (antenna R hd).c.map ((receive B U i).map f) (x i) =
      ((eval R.F d).map ((room B U i).map f)).push (x i) :=
  congrArg (fun g => Mor.push g (x i)) (R.edge_wire d ((room B U i).map f))



lemma cyl (i : I) (Y : (loft B U).N) (x : Message R hd X) :
    ((antenna R hd).c.port.pull (receive B U i)).cyl (X := X) Y (x i) =
      ((eval R.F d).map ((room B U i).mul X Y).hom).push
        ((port R.F hd).cyl (X := room B U i X) (room B U i Y) (x i)) :=
  congrArg (fun g => Mor.push g
    ((port R.F hd).cyl (X := room B U i X) (room B U i Y) (x i)))
    (R.edge_wire d ((room B U i).mul X Y).hom)

lemma stitch_map (f : Mor X Y) (x : Message R hd X) :
    s.frame.stitch (X := Y)
      (fun i => (antenna R hd).c.map ((receive B U i).map f) (x i)) =
    ((eval s.ends.F d).map f).push (s.frame.stitch (X := X) x) :=
  (congrArg (s.frame.stitch (X := Y))
    (funext fun i => map R hd i f x)).trans (s.frame.push f x)

lemma stitch_cyl (Y : (loft B U).N) (x : Message R hd X) :
    s.frame.stitch (X := X ⊗ₒ Y)
      (fun i => ((antenna R hd).c.port.pull (receive B U i)).cyl (X := X) Y (x i)) =
    (port s.ends.F hd).cyl (X := X) Y (s.frame.stitch (X := X) x) := by
  have h := s.frame.rectangle (X := X) (Y := Y) hd x ⊤
  rw [s.frame.top] at h
  exact (congrArg (s.frame.stitch (X := X ⊗ₒ Y))
    (funext fun i => cyl hd i Y x)).trans h


def beam (s : Shuttle R U) (hd : 0 < d) :
    Broadcast U (fun _ => antenna R hd) (receive B U)
      (((loft B U).R.port hd).pull (.id _)) where
  cls := msg hd
  top X :=
    ((pair s hd _).eq (s.ends.door.top hd X)).mpr (s.frame.top d X)
  sup x y :=
    ((pair s hd _).eq (s.ends.door.sup (pair s hd x) (pair s hd y))).mpr
      (s.frame.sup x y)
  rank {X} x := by
    have h := s.frame.length (X := X) x
    rw [← s.ends.door.size (pair s hd x)] at h
    exact h.div_const d
  map f x :=
    ((pair s hd _).eq (s.ends.door.push f (pair s hd x))).mpr (stitch_map s hd f x)
  cyl Y x := by
    rw [Porthole.pull_cyl, show ((TFun.id _).mul _ _).hom = aid _ from rfl,
      AF.map_aid, Mor.aid_push]
    exact ((pair s hd _).eq (s.ends.door.cyl Y (pair s hd x))).mpr (stitch_cyl s hd Y x)

lemma heard (p : Sb ((loft B U).W.eval d X))
    (free : (loft B U).R.SupportsSb ⊥ p) :
    ∃ q, p = (beam s hd).cls (X := X) q := by
  obtain ⟨u, hu⟩ := (s.ends.door.free_iff hd p).mp free
  obtain ⟨x, rfl⟩ := s.frame.onto u
  exact ⟨x, (hu.eq (pair s hd x)).mpr rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Air.Beam
