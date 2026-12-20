module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Horn

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Igneous.Radio

abbrev Source := Feedstock

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

@[internal] def relaySource (p : HPerm (Source E)) : HPerm (Ear E) :=
  XTR.relay (XTR.AEP.hact (Source E) (Blob E) aepBatch p)

def Horn.act (h : Horn E V) (p : HPerm (Source E)) : V.Aut :=
  h.action (relaySource p)

abbrev Gridlines (E : EC.Env) := IPred (Source E ×ᵢ Source E)

@[internal] def kernelOf {P B : Obj.{0}} (X : P ⟶ᵢ B) : IPred (P ×ᵢ P) :=
  ★(fun r => X r.1 = X r.2)

/-- Ray points (positive, and an inverse to the positive for
a *complementary* reading, in valid `Golden` cases) at gain √W, with templates for
issuing short rays in either polarity as a single chip table. -/
structure Gourd (E : EC.Env) (V : A.Obj) where
  front : Gridlines E → V.Pt
  rear : Gridlines E → V.Pt
  red : Gridlines E ⟶ᵢ SongChip E
  blue : Gridlines E ⟶ᵢ SongChip E
  legal_front : Legal front
  legal_rear : Legal rear

attribute [legal] Gourd.legal_front Gourd.legal_rear

namespace Gourd
variable (g : Gourd E V) {B : Obj.{0}}

def pos (X : Source E ⟶ᵢ B) := g.front (kernelOf X)
def neg (X : Source E ⟶ᵢ B) := g.rear (kernelOf X)
@[internal] def emit (X : Source E ⟶ᵢ B) := g.red (kernelOf X)
@[internal] def absorb (X : Source E ⟶ᵢ B) := g.blue (kernelOf X)

@[legal] theorem legal_pos : Legal (fun (B : Obj.{0}) (X : Source E ⟶ᵢ B) => g.pos X) := by
  unfold pos; legal

@[legal] theorem legal_neg : Legal (fun (B : Obj.{0}) (X : Source E ⟶ᵢ B) => g.neg X) := by
  unfold neg; legal

end Gourd

abbrev Vec (I : Obj.{0}) := I ⟶ᵢ ℝˢ

open Classical in
@[internal] def bulb {I : Obj.{0}} (s : IPred I) : Vec I :=
  ★(fun i => if s i then 1 else 0)

@[internal] def minus {I : Obj.{0}} (a : Vec I) : Vec I := ★(-a)

@[internal] def InBox {I : Obj.{0}} (a : Vec I) : Prop :=
  ∀ i, |a i| ≤ U

/-- Signed thermal section over mutually independent readings.
For indicator faces, dependency geometry is included. -/
structure Wick {I B C : Obj.{0}}
    (g : Gourd E V) [HFinite I] (X : Source E ⟶ᵢ I ⟶ᵢ B) (Y : Source E ⟶ᵢ C) where
  run : Vec I → V.Pt
  legal_run : Legal run
  small : (hcard I : ℝˢ) ≤ Q 1160000
  i : Broad I
  key : Broad B
  x : WideArrow X
  y : WideArrow Y
  ind : hIndep X Y
  pair {a b : Vec I} (ha : InBox a) (hb : InBox b) :
    (run a).pair (run b) = topS.res (W * hsum fun i => a i * b i * hH (coord X i))
  tail {a b : Vec I} (ha : InBox a) (hb : InBox b) (z) :
    (run a).tail (run b) z = Normal.rtail ((run a).d (run b)) z
  bulb (s : IPred I) : run (bulb s) = g.pos (face X s)
  ortho (s : IPred I) {D : Obj.{0}} {Z : Source E ⟶ᵢ D}
    (h : hFactors Z Y) (z : WideArrow Z) :
    0 ≤ (run (minus (Ramp.bulb s))).pair (g.pos Z)

attribute [legal] Wick.legal_run

/-- Geometry and realization conditions on a Gourd at a given Horn.
See in particular: redemption as a chip when entropy is small (pos)
or residual entropy is small (neg); recoding; the wick existence guarantee
for mutually independent axes and another independent reading. -/
structure Golden (h : Horn E V) (g : Gourd E V) : Prop where
  flash {B : Obj.{0}} {X : Source E ⟶ᵢ B} (x : WideArrow X) (s : hH X ≤ Q 971) :
    h.chip (g.emit X) = g.pos X
  smoke {B : Obj.{0}} {X : Source E ⟶ᵢ B} (x : WideArrow X) (s : info (Source E) - hH X ≤ Q 971) :
    h.chip (g.absorb X) = g.neg X
  blank :
    g.emit (nilRead (Source E)) = opack (fun _ => Ramp.blank E)
  transport {B : Obj.{0}} {X : Source E ⟶ᵢ B} (p : HPerm (Source E))
    (x : WideArrow X) (b : Broad p) :
    h.act p (g.pos (opack fun i => X (p i))) = g.pos X ∧
    h.act p (g.neg (opack fun i => X (p i))) = g.neg X
  nested {B C : Obj.{0}} {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (f : hFactors X Y) (x : WideArrow X) (y : WideArrow Y) :
    (g.pos X).pair (g.pos Y) = topS.res (W * hH X) ∧
    (g.pos X).pair (g.neg Y) = 0
  indep {B C : Obj.{0}} {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (f : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    (g.pos X).pair (g.pos Y) = 0

  opposite {B C : Obj.{0}} {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (f : hIndep X Y) (s : Function.Injective (joint X Y)) (x : WideArrow X) (y : WideArrow Y) :
    g.pos X + g.neg Y = 0
  wick {I B C : Obj.{0}} [HFinite I] (small : (hcard I : ℝˢ) ≤ Q 1160000) (i : Broad I)
    {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C}
    (f : hIndep X Y) (m : hMutual X) (x : WideArrow X) (y : WideArrow Y) (key : Broad B) :
    Nonempty (Wick g X Y)

/-- Middle layer works with such geometry plus evaluation/optimization machinery. -/
structure Quarry (E : EC.Env) (V : A.Obj) extends Horn E V, Gourd E V where
  gold : Golden toHorn toGourd
