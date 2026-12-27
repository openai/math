module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Fairway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BettiConnection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GaugeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.OriginAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# The template on an arithmetic ribbon

Take all objects at logarithmic cutoff zero. Turns of center can
be analyzed through this template.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {C : Context}

section
variable {P : Probe} [P.Saturated] {W : Lat P}

@[reducible] def Badge.ofBand {A B : Ocean W} (m : A.band arch ⟶ B.band arch)
    (fit : m.Fits 1)
    (h : Wide.Band.MapTame W.tameA (fun _ : Unit => 0) (fun _ => m)) :
    Badge A B :=
  let k : IsRMap W.tameA .L (m.laurent (A.coords.band arch) (B.coords.band arch)).mat :=
    ⟨_, h.sector_bound
      (A.tame_coords.band (.const ..)) (B.tame_coords.band (.const ..))
      fit.sector_one⟩
  ⟨m,fit,k.toHom,rfl⟩

end

structure Braid (C : Context) where
  X : Ribbon
  valid : X.Valid C

namespace Braid
variable (x : Braid C)

lemma ctrl : Ribbon.Ctrl C (0 : Unit → ℝ) (fun _ => x.X) := .const _ x.valid

lemma fixed_tame : Wide.Frame.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => x.X.frame C) :=
  x.ctrl.frame_tame

/-- Ocean at a single cutoff. -/
@[reducible] def pool : Ocean C.R.W :=
  ⟨x.X.wide C, x.X.frame C, x.fixed_tame⟩

@[reducible] def prim (Y : Primary) : Braid C :=
  ⟨x.X.prim Y 0, x.valid.tag _⟩

@[reducible] def betti (A : Coeff) : Braid C :=
  ⟨x.X.betti A, x.valid.tag _⟩

@[reducible] def bare : Braid C :=
  ⟨x.X.tag 1, x.valid.tag _⟩

@[reducible] def copy (d : Port) (A : Coeff) :
    Copybook d A.ι (x.betti A).pool x.bare.pool where
  col := Ribbon.bettiCol C x.X A
  row := Ribbon.bettiRow C x.X A
  cf := Ribbon.bettiCol_fits x.valid A
  rf := Ribbon.bettiRow_fits x.valid A
  cs i := .of_one (x.ctrl.bettiCol_tame A i) (Ribbon.bettiCol_fits x.valid A i)
  rs i := .of_one (x.ctrl.bettiRow_tame A i) (Ribbon.bettiRow_fits x.valid A i)
  total := Ribbon.sum_bettiRow_col x.valid A
  orth i j := by
    have e := Ribbon.bettiCol_row x.valid A i j
    split
    · next h => rw [ite_eq_left h] at e; exact e
    · next h => rw [ite_eq_right h] at e; exact e

@[reducible] def cards (A : Coeff) (d : Port) : Cards d A.ι (x.betti A).pool x.bare.pool :=
  (x.copy d A).cards

variable (d : Port) (Y : Primary)

@[reducible] def curve :
    Badge (x.prim Y).pool (x.betti Y.obj).pool :=
  .ofBand _ (Ribbon.bettiOut_fits x.valid Y 0)
    (x.ctrl.bettiOut_tame Y (.const ..))

@[reducible] def badge (i : Y.obj.ι) : Badge (x.prim Y).pool x.bare.pool :=
  (x.curve Y).comp (((x.copy d Y.obj).rs i).badge ((x.copy d Y.obj).rf i))

lemma badge_band (i) :
    (x.badge d Y i).band = Ribbon.betaRow C x.X Y 0 i := rfl

@[reassoc] lemma factoring (i) :
    (x.badge d Y i).wet =
    (x.curve Y).wet ≫ ((x.cards Y.obj d).row i).spot (apex d) :=
  (x.curve Y).wet_comp _

end Braid

abbrev Firm (d : I → Port) (x : I → Braid C) :=
  Ribbon.Ctrl C (reach d) (fun i => (x i).X)

namespace Firm
variable {d : I → Port} {x : I → Braid C} (h : Firm d x)
include h

lemma prim (Y : Primary) : Firm d (fun i => (x i).prim Y) :=
  Ribbon.Ctrl.prim h Y (.const ..)

lemma betti (A : Coeff) : Firm d (fun i => (x i).betti A) :=
  Ribbon.Ctrl.betti h A

lemma bare : Firm d (fun i => (x i).bare) :=
  Ribbon.Ctrl.tag h (.const ..)


lemma clear : Clear d (fun i => (x i).pool) :=
  ⟨.refl _, h.frame_tame,h.ceil,h.floor⟩

lemma col (Y : Coeff) (j : Y.ι) :
    Throb 0 0 (fun i => ((x i).cards Y (d i)).col j) :=
  .strict h.bare.clear (h.betti _).clear
    (fun i => ((x i).copy (d i) Y).cs j)
    (h.bettiCol_tame Y j)
    (fun i => ((x i).copy (d i) Y).cf j)

lemma row (Y : Coeff) (j : Y.ι) :
    Throb 0 0 (fun i => ((x i).cards Y (d i)).row j) :=
  .strict (h.betti _).clear h.bare.clear
    (fun i => ((x i).copy (d i) Y).rs j)
    (h.bettiRow_tame Y j)
    (fun i => ((x i).copy (d i) Y).rf j)

end Firm

namespace Braid
variable (x y : Braid C)

@[reducible] def wire : x.pool.wide ⟶ y.pool.wide := Ribbon.res C x.X y.X

@[reducible] def strand (v : Place ℚ) : x.pool.band v ⟶ y.pool.band v :=
  (x.wire y).localMap v

variable (A : Coeff)

@[reducible] def leap (i j : A.ι) : x.bare.pool.wide ⟶ y.bare.pool.wide :=
  Ribbon.bettiConnection C x.X y.X A i j

@[reducible] def thread (d : Port) (i j : A.ι) :
    x.bare.pool.band (huge d) ⟶ y.bare.pool.band (huge d) :=
  (x.leap y A i j).localMap (huge d)

variable {x y A}

abbrev linked (x y : Braid C) := Ribbon.Link C x.X y.X

lemma leap_colored [DecidableEq A.ι]
    (h : (x.betti A).linked (y.betti A))
    (k : x.bare.linked y.bare)
    (e : x.X.star.root = y.X.star.root)
    (i j) :
    x.leap y A i j =
      if i = j then x.bare.wire y.bare else 0 := by
  unfold leap Ribbon.bettiConnection
  rw [← Category.assoc, Ribbon.bettiCol_res h k e,Category.assoc,
    Ribbon.bettiCol_row y.valid]
  split
  · exact Category.comp_id _
  · exact Limits.comp_zero

end Braid

/-!
## Supported markers

Even at low degree (where no coherent sections are used), all the
section objects are supported. Cohomological scope unchanged; this
tightening on otherwise unused data eases lifting whole wide systems.

Support here lives on the *global* axes. Betti band badges are supported.
Betti copy markers on ports too, via smooth-model support.
-/

open Invariant

private lemma over_default (X : TCell) (s) :
    (X.raw C s).over (C.inBlock s) := by
  rw [X.raw_eq]
  exact (TCell.Origin.projective X C s).property.over

open Ribbon in
private lemma over_all {r : Ribbon} (h : r.Valid C) (a) :
    ((r.wide C).E a).over (C.inBlock (r.axes C)) := by
  by_cases ha : (r.wide C).High a
  · exact h.over_E ha
  rw [wide_E, wire_def, Dress.raw]
  have v := h.wire
  rw [wire_def] at v
  rw [v.basis_E]
  change (Choice.sectionGauge r C a).raw.over _
  rw [Choice.section_low _ _ ha]
  exact over_default _ _

namespace Braid
variable (x : Braid C) (d : Port)

lemma axes : C.inBlock (x.X.axes C) ≤ block C :=
  C.inBlock_mono x.valid.subset

lemma over_E (a) : (x.pool.wide.E a).over (block C) :=
  fun _ _ => x.axes (over_all x.valid a _ _)

lemma over_frame : x.pool.frame.Over (block C) :=
  x.valid.frame_over.mono x.axes

lemma over_badge (Y i) : (x.badge d Y i).band.Over (block C) :=
  (Ribbon.betaRow_over x.valid Y 0 i).mono x.axes

@[reducible] def port := x.pool.Y (places d) 0 (apex d).property

lemma sel_port : selvage C (x.port d) := selvage_Y C _ x.over_frame _ _ _

end Braid

lemma Sweet.pm {x y : Braid C} {d} {f : x.pool.wide ⟶ y.pool.wide}
    (h : Sweet d f) (hf : f.Over (block C)) (fit : f.Fits 1) :
    PMInk C (x.port d) (y.port d) h.linker.port := by
  have k : hem C (h.sail.actY (places d) 0 0 (apex d).property) := by
    intro i j
    rw [sail, Atlantic.ofSmooth_actY]
    exact hem_of_tame C ((model_tame C _ x.over_frame _ _ _).actY
      (model_tame C _ y.over_frame _ _ _) hf.tame (.one _ _) (fun _ => fit)) i j
  exact PMInk.staticMap (Ink.litMap k)

namespace Braid
variable (x : Braid C) (d : Port) (A : Coeff)

lemma pm_col (i) :
    PMInk C (x.bare.port d) ((x.betti A).port d) ((x.cards A d).col i).port :=
  ((x.copy d A).cs i).pm ((Ribbon.bettiCol_over x.valid A i).mono x.axes) ((x.copy d A).cf i)

lemma pm_row (i) :
    PMInk C ((x.betti A).port d) (x.bare.port d) ((x.cards A d).row i).port :=
  ((x.copy d A).rs i).pm ((Ribbon.bettiRow_over x.valid A i).mono x.axes) ((x.copy d A).rf i)

end Braid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
