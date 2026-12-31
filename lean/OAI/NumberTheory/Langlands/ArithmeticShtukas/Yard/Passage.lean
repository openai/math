module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
public import OAI.NumberTheory.Langlands.ThroughBlend
public import OAI.NumberTheory.Langlands.Cloud.Emb.Clear.CenterEmb
public import OAI.NumberTheory.Langlands.Cabin

/-!
# Recore passage between years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

abbrev CabinSheet (c : Cabin) (A : Cloud) :=
  Surface (c.V.Spool (fun _ => A)).op (c.V.store (fun _ => A.S))

abbrev reread {c c' : Cabin} (r : c'.Reindex c) (A : Cloud) :=
  (r.mixF (fun _ => A) (fun _ => A) (fun _ => .id _)).op

structure Passage where
  A : Cloud
  c : Cabin
  c' : Cabin
  r : c'.Reindex c
  src : CabinSheet c A
  dst : CabinSheet c' A
  [central : src.cloud.Central]
  [central' : dst.cloud.Central]
  passage : src.cloud.EmbOver dst.cloud (reread r A)
  clear : passage.emb.Clear
  dye : Dye src.cloud
  dye' : Dye dst.cloud
  ok {w X Y} (f : src.cloud.W.Mat X Y) :
    dye.ok w f → dye'.ok w (passage.emb.mat f)
  pays {w X Y} (f : src.cloud.W.Mat X Y) :
    dye.pays w f → dye'.pays w (passage.emb.mat f)

attribute [instance] Passage.central Passage.central'

namespace Passage

variable (q : Passage)

abbrev d := q.src.cloud
abbrev D := q.d.armor
abbrev N := q.D.B.N
abbrev N₀ := q.d.N
abbrev through := q.D.B.F
abbrev inD := q.d.armorInner.incl


abbrev d' := q.dst.cloud
abbrev D' := q.d'.armor
abbrev N' := q.D'.B.N
abbrev N₀' := q.d'.N
abbrev through' := q.D'.B.F
abbrev inD' := q.d'.armorInner.incl

abbrev emb := q.passage.emb
@[instance_reducible] def F : TFun q.N q.N' := q.clear.centerTF
abbrev img (X : q.N) : q.N' := q.F X

lemma F_mul (X Y) : (q.F.mul X Y).hom = aid _ :=
  q.inD'.map_aid _

lemma F_unit : q.F.unit.hom = aid _ := q.inD'.map_aid _

lemma F_inner {X Y : q.N₀} (f : Mor X Y) :
    q.F.map (q.inD.map f) = q.inD'.map (q.emb.F.map f) := q.clear.wire_centerTF f

variable {X Y Z : q.N}

lemma F_tensor {Z W : q.N} (f : Mor X Y) (g : Mor Z W) :
    q.F.map (f ⊗ₐ g) = q.F.map f ⊗ₐ q.F.map g := by
  have h := q.F.mul_nat f g
  erw [F_mul, F_mul, Mor.seq_aid, Mor.aid_seq] at h
  exact h.symm

lemma F_wr (f : Mor X Y) (Z) :
    q.F.map (f ▷ₐ Z) = q.F.map f ▷ₐ q.img Z := by
  erw [F_tensor, AF.map_aid]

lemma F_wl (Z) (f : Mor X Y) :
    q.F.map (Z ◁ₐ f) = q.img Z ◁ₐ q.F.map f := by
  erw [F_tensor, AF.map_aid]

lemma F_assoc (X Y Z : q.N) :
    q.F.map (tAssoc X Y Z).hom = (tAssoc (q.img X) (q.img Y) (q.img Z)).hom :=
  q.F_inner (tAssoc (show q.N₀ from X) (show q.N₀ from Y) (show q.N₀ from Z)).hom

lemma F_braid (X Y : q.N) :
    q.F.map (tBraid X Y).hom = (tBraid (q.img X) (q.img Y)).hom :=
  q.F_inner (tBraid (show q.N₀ from X) (show q.N₀ from Y)).hom

lemma F_lunit (X : q.N) :
    q.F.map (tLUnit X).hom = (tLUnit (q.img X)).hom :=
  q.F_inner (tLUnit (show q.N₀ from X)).hom

lemma F_runit (X : q.N) :
    q.F.map (tRUnit X).hom = (tRUnit (q.img X)).hom :=
  q.F_inner (tRUnit (show q.N₀ from X)).hom

lemma F_assoc_inv (X Y Z : q.N) :
    q.F.map (tAssoc X Y Z).inv = (tAssoc (q.img X) (q.img Y) (q.img Z)).inv :=
  q.F_inner (tAssoc (show q.N₀ from X) (show q.N₀ from Y) (show q.N₀ from Z)).inv

lemma F_braid_inv (X Y : q.N) :
    q.F.map (tBraid X Y).inv = (tBraid (q.img X) (q.img Y)).inv :=
  q.F_inner (tBraid (show q.N₀ from X) (show q.N₀ from Y)).inv

lemma F_lunit_inv (X : q.N) :
    q.F.map (tLUnit X).inv = (tLUnit (q.img X)).inv :=
  q.F_inner (tLUnit (show q.N₀ from X)).inv

lemma F_runit_inv (X : q.N) :
    q.F.map (tRUnit X).inv = (tRUnit (q.img X)).inv :=
  q.F_inner (tRUnit (show q.N₀ from X)).inv


end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
