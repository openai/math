module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.CategoryTheory.Langlands.ArrowRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Crisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor.Push
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Float
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {I : Type} {c : Clock I}
open Arith
variable {C : Ac.{0}} [Tensor C] {R : I → Arith} {S : Arith}
variable {J : Ribbon C} {G : ∀ i, TFun C (R i).B} {p : Passage c.U R S}

open scoped _root_.Topology
open Filter
variable [Abel C] [Measured C] [TensorMeasured C] [QLinear C] {F : Frame c S.B}


structure Dust (J : Ribbon C) (G : ∀ i, TFun C (R i).B)
    (p : Passage c.U R S) (F : Frame c S.B) extends Float J G p F where
  ui (v : Jug (marks c (Snow.kit C))) :
    UI c.U (fun i ↦ G i (J.hold (v.val i) (v.energy i)))

namespace Dust

variable (d : Dust J G p F)

def leaf (v : Jug (marks c (Snow.kit C))) : S.B := p.lim (d.ui v)

def link (X : Arbor c (Snow.kit C)) : Cord J G p X.obj X.energy (mark F d.leaf X) :=
  Node.ind (motive := fun X ↦ Cord J G p X.obj X.energy (mark F d.leaf X))
    Cord.unit
    (fun a ↦ d.cord a)
    (fun v ↦ {
      stack := fun i ↦ J.hold (v.val i) (v.energy i)
      tie := fun _ ↦ .refl _ _ _
      model := fun i ↦ G i (J.hold (v.val i) (v.energy i))
      tether := fun _ ↦ .refl _ _
      bridge := p.bridge (d.ui v)
    })
    (fun _ _ a b ↦ a.pair b) X

def motor : Motor (Snow.kit C) F where
  vert := d.leaf
  send X Y := (d.link X).send (d.link Y)


theorem law : d.motor.Law where
  cong _ h := Cord.cong _ _ h
  id X := (d.link X).id
  add _ _ := Cord.add ..
  seq h _ := Cord.seq _ _ _ h.1 _ _
  tensor {X Y Z P} _ _ h _ := (d.link X).tensor (d.link Z) (d.link Y) (d.link P) h.1 _ _
  assoc X Y Z := (d.link X).assoc (d.link Y) (d.link Z)
  braid X Y := (d.link X).braid (d.link Y)
  lunit X := (d.link X).lunit
  runit X := (d.link X).runit
  fuse := d.fuse
  matrix := d.matrix

end Dust

structure Powder (J : Ribbon C) (G : ∀ i, TFun C (R i).B) : Prop where
  temp (x) : len C (J.obj x) = Real.exp (-x)
  rk (i) {X Y} (f : Mor X Y) :
    (len (R i).G).rk ((R i).genT.map ((G i).map f)) = (len C).rk f

private lemma limit {X Y} {A B : S.B} (a : Bridge p X A) (b : Bridge p Y B)
      (f : ∀ i, Mor (C := (R i).B) (X i) (Y i)) :
    Tendsto (fun i ↦ (len (R i).G).rk ((R i).genT.map (f i))) c.U.f
      (𝓝 ((len S.G).rk (S.genT.map (a.mor b f)))) :=
  (a.GenMor_mor b f).range.tendsto_rk

namespace Dust

open CategoryTheory.Langlands

private theorem bar {S : Arith} {A B X Y : S.B} (a : IsoA A X) (b : IsoA B Y)
    (f : Mor X Y) :
    (len S.G).rk (S.genT.map (a.hom ≫ₐ f ≫ₐ b.inv)) =
      (len S.G).rk (S.genT.map f) := by
  rw [AF.map_seq, AF.map_seq]
  exact ((len _).rk_epic_seq (S.genT.iso a).hom_epic _).trans
    ((len _).rk_seq_monic _ (S.genT.iso b).inv_monic)


omit [QLinear C] in
theorem cord_rk (h : Powder J G) {X Y x y} {A B : S.B}
    (a : Cord J G p X x A) (b : Cord J G p Y y B) (e : x = y) (f : Arr X Y) :
    Tendsto (fun i ↦ (len C).rk (f i) * Real.exp (-x i)) c.U.f
      (𝓝 ((len S.G).rk (S.genT.map (a.send b f)))) := by
  subst y
  unfold Cord.send
  apply Tendsto.congr _ (limit a.bridge b.bridge _)
  intro i
  rw [TFun.Tie.nor, bar, h.rk, Ribbon.Tie.nor,
    Length.rk_epic_seq _ (IsoA.hom_epic _), Length.rk_seq_monic _ _ (IsoA.inv_monic _),
    Ribbon.holdMap, rk_tensor_map, J.change_self, Length.rk_aid, h.temp]

variable (d : Dust J G p F)
abbrev engine := d.motor.push S.genT

theorem engine_law : d.engine.Law :=
  d.law.push S.genT

theorem crisp (h : Powder J G) : Snow.Crisp d.engine := by
  intro X Y e f
  rw [engine, Motor.push]
  change Tendsto _ _ (𝓝 ((len _).rk (TFun.Tie.nor _ _ _)))
  rw [TFun.Tie.nor, Length.rk_epic_seq _ (IsoA.hom_epic _), Length.rk_seq_monic _ _ (IsoA.inv_monic _)]
  exact cord_rk h (d.link X) (d.link Y) e f

end Dust
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

