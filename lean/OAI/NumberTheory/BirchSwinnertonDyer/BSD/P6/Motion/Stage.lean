module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Region.Vacuum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PBase.DCut

/-!
# Cuts in placement regions

Abbreviations for applying the prefix-cut and motion APIs together,
used for routing; normalization of formulas with vacuum extension.

* `s.stage` PBase for each Region. Cut:
  `s.whole` exact Arch, `s.plain` hard Arch, `s.soft` PM.
  Also `Vacuum.*D`.
* `s.read` on forward arrows (`Dcut`).
* `s.up` depth shift, `s.π X`, `s.ι X`.
* `Adds.unitWhole`, `unitPlain`, `unitSoft` on the respective cuts.
  Right unitor (`leftSoft` for left). As `Relabel`s.
* `R.Safe` jet test on cuts; `R.extend` to extend actions by vacuum.

We fix syntactic presentations to manage definitional equalities
(several require default transparency; e.g. static of plain vs soft).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Log

namespace Region

variable (s : Region W)

abbrev stage := s.base Place.cost

abbrev whole (X : PCat s.stage) : s.arch.exact.Cat :=
  (s.stage.toD.obj X).cut s.stage.depth

abbrev plain (X : PCat s.stage) : s.arch.Cat :=
  s.hard.obj (s.whole X)

abbrev soft (X : PCat s.stage) : (s.pm false).Cat :=
  s.stage.Dcut.obj (.of X)

variable {X Y Z : PCat s.stage}

def read {f : X ⟶ Y} (hf : Forward f) : s.soft X ⟶ s.soft Y :=
  s.stage.Dcut.map ⟨f, hf⟩

lemma read_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Forward f) (hg : Forward g) :
    s.read (hf.comp hg) = s.read hf ≫ s.read hg :=
  s.stage.Dcut.map_comp
    (⟨f,hf⟩ : FCat.of X ⟶ .of Y)
    (⟨g,hg⟩ : FCat.of Y ⟶ .of Z)

lemma read_congr {f g : X ⟶ Y} (hf : Forward f) (hg : Forward g) (e : f = g) :
    s.read hf = s.read hg := by cases e; rfl

abbrev up : (s.pm false).Cat ⥤ (s.pm false).Cat :=
  s.stage.adj.functor

def π (X : PCat s.stage) : s.up.obj (s.soft X) ⟶ s.soft X :=
  s.stage.adjπ.app (.of X)

def ι (X : PCat s.stage) : s.soft X ⟶ s.up.obj (s.soft X) :=
  s.stage.Pos.π (s.stage.toD.obj X) s.stage.depth s.stage.nextDepth

@[reassoc] lemma π_natural {f : X ⟶ Y} (hf : Forward f) :
    s.up.map (s.read hf) ≫ s.π Y = s.π X ≫ s.read hf :=
  s.stage.adjπ.naturality (⟨f,hf⟩ : FCat.of X ⟶ .of Y)

@[reassoc] lemma ι_π (X : PCat s.stage) :
    s.ι X ≫ s.π X = 𝟙 _ :=
  s.stage.Pos.π_split _ (show s.stage.depth ≤ s.stage.nextDepth from fun _ => Nat.le_succ _)

variable {s} {t z : Region W}

/-- Tensor at positive precision. -/
abbrev Joint.k (h : s.Joint t z) := h.kPM false

namespace Vacuum

variable (V : s.Vacuum Place.cost)

abbrev atD : s.Vacuum walkParam :=
  V.pull Prod.fst s.stage.canD.param

abbrev wholeD : s.arch.exact.Cat := V.atD.obj

abbrev plainD : s.arch.Cat := s.hard.obj V.wholeD

abbrev softD : (s.pm false).Cat := V.atD.soft s.stage.Pos

end Vacuum
namespace Adds

variable {V : t.Vacuum Place.cost} {p : Place → End W} (h : s.Adds V z p)

omit [CostLinear ℝ C] in
lemma atD (h : s.Adds V z p) : s.Adds V.atD z (fun i => p i.1) :=
  h.pull _ _

@[instance_reducible]
def unitWhole (X : PCat s.stage) :
    Proj.Relabel (h.joint.kExact.obj (s.whole X) V.wholeD)
      (z.whole (h.extend.obj X)) :=
  h.atD.unit _ s.stage.depth

@[instance_reducible]
def unitPlain (X : PCat s.stage) :
    Proj.Relabel (h.joint.kArch.obj (s.plain X) V.plainD)
      (z.plain (h.extend.obj X)) :=
  (h.unitWhole X).pull z.arch.fromExact

@[instance_reducible]
def unitSoft (X : PCat s.stage) :
    Proj.Relabel (h.joint.k.obj (s.soft X) V.softD)
      (z.soft (h.extend.obj X)) :=
  h.atD.unitPM s.stage.Pos t.stage.Pos z.stage.Pos h.joint.k _ s.stage.depth

@[instance_reducible]
def leftSoft (X : PCat s.stage) :
    Proj.Relabel (h.joint.swap.k.obj V.softD (s.soft X))
      (z.soft (h.extend.obj X)) :=
  (h.joint.swap.k.braid h.joint.k ..).trans (h.unitSoft X)

@[reassoc] lemma unitPlain_hard (X : PCat s.stage) :
    z.hard.map (h.unitWhole X).hom = (h.unitPlain X).hom :=
  (h.unitWhole X).pull_hom _

@[reassoc] lemma unitPlain_static (X : PCat s.stage) :
    (z.static false).map (h.unitPlain X).hom =
      (PMBase.staticKron h.joint.k h.joint.kArch _ _).hom ≫ (h.unitSoft X).hom := by
  rewrite (transparency := .default) [Proj.Relabel.hom_comp, PMBase.staticRelabel_hom]
  rfl

@[reassoc] lemma unit_read {f : X ⟶ Y} (hf : Forward f) :
    h.joint.k.map (s.read hf) (𝟙 _) ≫ (h.unitSoft Y).hom =
      (h.unitSoft X).hom ≫ z.read (hf.map h.extend) :=
  h.atD.unitPM_natural s.stage.Pos t.stage.Pos z.stage.Pos h.joint.k
    (s.stage.Pos_stable (hf.map _)).ok
    (z.stage.Pos_stable ((hf.map _).map _)).ok s.stage.depth s.stage.depth

@[reassoc] lemma left_read {f : X ⟶ Y} (hf : Forward f) :
    h.joint.swap.k.map (𝟙 _) (s.read hf) ≫ (h.leftSoft Y).hom =
      (h.leftSoft X).hom ≫ z.read (hf.map h.extend) := by
  rw [leftSoft, leftSoft, ← Proj.Relabel.hom_comp, ← Proj.Relabel.hom_comp,
      Kronecker.braid_natural_assoc, h.unit_read, Category.assoc]

@[reassoc] lemma static_read {f : X ⟶ Y} (hf : Forward f) :
    PMBase.staticMap h.joint.k h.joint.kArch (s.read hf) (𝟙 V.softD) ≫
        (z.static false).map (h.unitPlain Y).hom =
      (z.static false).map (h.unitPlain X).hom ≫ z.read (hf.map h.extend) :=
  h.atD.static_natural s.stage.Pos t.stage.Pos z.stage.Pos h.joint.k h.joint.kArch
    (s.stage.Pos_stable (hf.map _)).ok
    (z.stage.Pos_stable ((hf.map _).map _)).ok s.stage.depth s.stage.depth

end Adds

namespace Joint

variable (h : s.Joint t z)
variable {A : (s.pm false).Cat} {B : (t.pm false).Cat} {V : z.Vacuum Place.cost}

/-- Shift a coevaluation arrow. -/
def upCo (f : V.softD ⟶ h.k.obj A B) :
    V.softD ⟶ h.k.obj (s.up.obj A) (t.up.obj B) :=
  z.up.map f

/-- Shift an evaluation arrow. -/
def upEv (f : h.k.obj A B ⟶ V.softD) :
    h.k.obj (s.up.obj A) (t.up.obj B) ⟶ V.softD :=
  z.up.map f

/-- Static interchange for cuts. -/
@[instance_reducible]
def staticSoft (X : PCat s.stage) (Y : PCat t.stage) :
    Proj.Relabel ((z.static false).obj (h.kArch.obj (s.plain X) (t.plain Y)))
      (h.k.obj (s.soft X) (t.soft Y)) :=
  PMBase.staticKron h.k h.kArch _ _

end Joint
end Region

namespace Ray

variable (R : Ray W) (s : Region W) {t z : Region W}

/-- Action on a cut. -/
abbrev On (X : PCat s.stage) := R.Act s (s.plain X)

abbrev Wire {s : Region W} (V : s.Vacuum Place.cost) := R.Act s V.plainD

/-- Jet test on soft cut endpoints. -/
abbrev Safe {X Y : PCat s.stage} (a : R.On s X) (b : R.On s Y) (f : s.soft X ⟶ s.soft Y) : Prop :=
  R.Test s false a b f

variable {s}

section
variable {R} {X Y Z : PCat s.stage} {a : R.On s X} {b : R.On s Y} {c : R.On s Z}
lemma Safe.then {f g} (hf : R.Safe s a b f) (hg : R.Safe s b c g) :
    R.Safe s a c (f ≫ g) :=
  hf.comp hg
end

/-- The wire is in the carrier corner. -/
abbrev Inside {V : s.Vacuum Place.cost} (v : R.Wire V) : Prop :=
  (R.plain s).Square v (R.unit s) V.plainD.inclusion V.plainD.inclusion

section
variable (h : s.Joint t z)
  {X : PCat s.stage} {Y : PCat t.stage} {V : z.Vacuum Place.cost}

abbrev Co (a : R.On s X) (b : R.On t Y) (v : R.Wire V)
    (f : V.softD ⟶ h.k.obj (s.soft X) (t.soft Y)) : Prop :=
  R.Test z false v ((R.tensor h).edge a b) (f ≫ (h.staticSoft X Y).iso.inv)

abbrev Ev (a : R.On s X) (b : R.On t Y) (v : R.Wire V)
    (f : h.k.obj (s.soft X) (t.soft Y) ⟶ V.softD) : Prop :=
  R.Test z false ((R.tensor h).edge a b) v ((h.staticSoft X Y).hom ≫ f)

end

lemma Test.change {R : Ray W} {bi : Bool} {X Y X' Y' : s.arch.Cat}
    {a : R.Act s X} {b : R.Act s Y} {a' : R.Act s X'} {b' : R.Act s Y'}
    {f} (hf : R.Test s bi a b f)
    {i : X ⟶ X'} {j : Y ⟶ Y'} {g}
    [IsIso i]
    (ha : (R.plain s).Square a a' i i) (hb : (R.plain s).Square b b' j j)
    (e : f ≫ (s.static bi).map j = (s.static bi).map i ≫ g) :
    R.Test s bi a' b' g := by
  apply ((R.embed s bi).square ha).cancel_left.mp
  rw [← e]
  exact hf.comp ((R.embed s bi).square hb)

variable {V : t.Vacuum Place.cost} {p : Place → End W} (h : s.Adds V z p)
variable {X Y : PCat s.stage}

/-- Extend an action by a vacuum spectator, using the right unitor. -/
def extend (a : R.On s X) (v : R.Wire V) : R.On z (h.extend.obj X) :=
  (R.plain z).relabel (h.unitPlain X).iso (h.unitPlain X).iso
    ((R.tensor h.joint).edge a v)

lemma square_extend (a : R.On s X) (v : R.Wire V) :
    (R.plain z).Square ((R.tensor h.joint).edge a v) (R.extend h a v)
      (h.unitPlain X).hom (h.unitPlain X).hom :=
  (R.plain z).square_relabel (h.unitPlain X).iso (h.unitPlain X).iso _

lemma safe_extend {a : R.On s X} {b : R.On s Y}
    {f : X ⟶ Y} {hf : Forward f}
    (hs : R.Safe s a b (s.read hf)) (v : R.Wire V) :
    R.Safe z (R.extend h a v) (R.extend h b v) (z.read (hf.map h.extend)) :=
  (Test.tensor h.joint hs (show R.Test t false v v (𝟙 _) from Bimod.Square.id _ _)).change
    (R.square_extend ..) (R.square_extend ..) (h.static_read hf)

end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
