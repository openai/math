module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Across
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.BridgeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Widen.Widen

/-!
# Cell bridges at two adjacent tiers

Inside B, add a spare Y via A and joint block D. The two bridges
identify external computations as single cells:
* `latch` : unit Y ⊗ cell A ≅ cell B
* `zipper` : lamp(cell Y) ⊗ cell A ≅ flood(cell D)

Here lamp and flood both repeat (by `m`); lamp is within Y, flood
goes D → B (advances the tier).
-/
@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Log _root_.CategoryTheory CategoryTheory

variable {α I : Type} {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

namespace Net

def basement : Walls α Empty :=
  fun _ => ⟨⟨Empty.elim,fun i => i.elim⟩,∅, Empty.elim⟩

lemma base (B : Walls α I) : Fork basement B B := by
  intro i
  exact ⟨Set.empty_subset _,Set.Subset.rfl,Set.disjoint_empty _ |>.symm⟩

variable {B : Walls α I} {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m)

/-- Repeat in-block. -/
abbrev lamp : N.Gallery R B ⥤ N.Gallery R B :=
  spread (base B) hm

abbrev Mural.lamp {s : Audience N} {x : N.Gallery R B} (p : Mural s x) :
    Mural s ((lamp hm).obj x) :=
  p.spread (base B) hm


variable {Y : Walls α Unit} {A : Walls α I} {D : Walls α (Plus I)}

def Splice.outer [Fintype I] [LinearOrder I] {v : N.Fabric Unit} {w : N.Fabric I}
    (d : Foyer Y A D)
    (hv : Ready C Y v) (hw : Ready C A w)
    (ho : Ready C D (v.outer w)) :
    Splice d hv hw ho :=
  (Splice.exists_outer d hv hw ho).some

end Net
open Net

namespace Cabin
variable {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
variable (c : Cabin M B Y A D)

include c

lemma out : Fork Y A B :=
  fun i => ⟨(c.foyer.spare i).subset.trans (c.sub i), (c.shrink i).subset, c.foyer.disjoint i⟩

lemma retreat : Retreat A B := c.shrink

lemma upstairs : Fork basement D B :=
  fun i => ⟨Set.empty_subset _, c.sub i, (Set.disjoint_empty _).symm⟩

variable {s : Audience N}
variable {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m)

abbrev tensor := Net.tensor (N:=N) (R:=R) c.out
abbrev flood := Net.spread (N:=N) (R:=R) c.upstairs hm

abbrev floodMural {x : N.Gallery R D} (p : Mural s x) := p.spread c.upstairs hm

abbrev next {K} {T : Walls α K} (t : Tier N Φ T B) :=
  t.more c.upstairs hm

variable [Fintype I] [LinearOrder I] {w : N.Fabric I} (hw : Ready C A w)


include hw in
omit [Fintype I] [LinearOrder I] in
lemma readyB : Ready C B w := ⟨⟨hw.tuned.ok.replace_block c.allowsB⟩⟩

def widen : Widen c.retreat hw (c.readyB hw) Set.Subset.rfl :=
  (Widen.exists_self c.retreat hw _).some

variable {y y' : N.Weft I} {qs qs' : N.Ps I}

def latch (y : N.Weft I) (g : N.Secure qs) :
    c.tensor.obj (unit N R Y) (w.cell R A y qs) ≅ w.cell R B y qs :=
  (lunit c.out).app _ ≪≫ (c.widen hw).iso y g

lemma latch_across (g : N.Secure qs) (g' : N.Secure qs')
    (a : Ride R A y qs y' qs') (b : Ride R B y qs y' qs') :
    Across (c.latch hw y g) (c.latch hw y' g') (c.tensor.map (𝟙 _) (w.ride a)) (w.ride b) :=
  (Across.nat (lunit c.out) (w.ride a)).trans ⟨(c.widen hw).square g g' a b⟩

lemma latch_bright (g : N.Secure qs)
    {q : Reading s w.keys qs} (hq : (hw.mural q y).Full) :
    (Mural.unit.times c.out (hw.mural q y)).Bright ((c.readyB hw).mural q y)
      (c.latch hw y g) :=
  (Mural.lunit c.out hq).trans ((c.widen hw).bright y g q)


variable {hw} {v : N.Fabric Unit} {o : N.Fabric (Plus I)}
    {hv : Ready C Y v} {ho : Ready C D o}

abbrev assoc := Net.assoc (N:=N) (R:=R) (base Y) c.foyer.fork c.out c.upstairs

variable (k : Splice c.foyer hv hw ho)
variable {x x' : N.Weft Unit} {z z' : N.Weft (Plus I)}
    {ps ps' : N.Ps Unit} {rs rs' : N.Ps (Plus I)}

def zipper (f : Fuse x ps y qs z rs) :
    c.tensor.obj ((lamp hm).obj (v.cell R Y x ps)) (w.cell R A y qs) ≅
    (c.flood hm).obj (o.cell R D z rs) :=
  c.assoc.app (flock N R basement hm) _ _ ≪≫ (c.flood hm).mapIso (k.iso f)

lemma zipper_across
    (f : Fuse x ps y qs z rs) (f' : Fuse x' ps' y' qs' z' rs')
    (l : Ride R Y x ps x' ps') (r : Ride R A y qs y' qs') (j : Ride R D z rs z' rs') :
    Across (c.zipper hm k f) (c.zipper hm k f')
      (c.tensor.map ((lamp hm).map (v.ride l)) (w.ride r)) ((c.flood hm).map (o.ride j)) :=
  Across.trans ⟨(c.assoc.naturality (𝟙 (flock N R basement hm)) (v.ride l) (w.ride r)).symm⟩
    (Across.map (c.flood hm) ⟨k.square f f' l r j⟩)


lemma zipper_bright
    (f : Fuse x ps y qs z rs)
    {p : Reading s v.keys ps} {q : Reading s w.keys qs} {r : Reading s o.keys rs}
    (hp : (hv.mural p x).Full) (hq : (hw.mural q y).Full) (g : Together p q r) :
    (((hv.mural p x).lamp hm).times c.out (hw.mural q y)).Bright
      (c.floodMural hm (ho.mural r z)) (c.zipper hm k f) :=
  (Mural.assoc (base Y) c.foyer.fork c.out c.upstairs
    (Mural.flock_full hm) hp hq).trans
    ((Mural.flock hm).bright_refl.times c.upstairs (k.bright f g))

end Cabin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
