module

public import OAI.NumberTheory.Langlands.UFrame.BrewDiag

/-!
# Stage of diagonal comparison

API definitions for Paper 5, vertical diagonal system.

`Stage σ S`: one fixed diagonal coefficient system. `K` horizontal wires,
`σ : SpoolData K` mass data, `S : Store` slot store. Some angle repetition,
spool wires, cloud.

`Stage.Repeat` is a cloud embedding for the step expanding angle entries into
a *new* copy of the angle. Mostly tautological; less so for arrows themselves
since we restrict which through matrices are allowed.

`Stage.Floor H` is horizontal matrices: realization of arbitrary sequences
from a fixed rank heart through all windows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter

/-! Cloud embedding over specified wires. -/

namespace Cloud

variable (A B : Cloud)

/-- An embedding over specified wires. -/
def Over (F : TFun A.N B.N) := {e : A.Emb B // e.F = F}

namespace Over
variable {A B}
variable {F : TFun A.N B.N}

def ofEmb (e : A.Emb B) : A.Over B e.F := ⟨e, rfl⟩

@[elab_as_elim]
def cases {motive : {F : TFun A.N B.N} → A.Over B F → Sort*} (e : A.Over B F)
    (h : ∀ e : A.Emb B, motive (ofEmb e)) : motive e := by
  rcases e with ⟨e,rfl⟩
  exact h e

def mat (e : A.Over B F) {X Y : A.N} : A.W.Mat X Y → B.W.Mat (F X) (F Y) :=
  cases e fun e => e.mat

@[instance_reducible]
def emb (e : A.Over B F) : A.Emb B where
  F := F
  mat := e.mat
  mat_wire f := cases e fun e => e.mat_wire f
  mat_seq f g := cases e fun e => e.mat_seq f g
  mat_add f g := cases e fun e => e.mat_add f g
  wr_square f Z := cases e fun e => e.wr_square f Z
  mat_rk f d := cases e fun e => e.mat_rk f d

theorem emb_ofEmb (e : A.Emb B) : (ofEmb e).emb = e := rfl

end Over
end Cloud

namespace ArithmeticShtukas.Diagonal

variable {K : Ac.{0}} [Tensor K] (σ : SpoolData K) (S : Store.{0})

/-- Vertical-diagonal coefficient setup. -/
structure Stage where
  I : Type
  U : UFrame I
  [ci : U.CI]
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [depths : Depths C]
  wires : Wires (U.spool fun _ => σ) C
  [rich : wires.Rich]
  run : wires.Running (U.store fun _ => S)
  handles : run.HasHandles
  weight (X) : wires.rank X = (U.spoolMass fun _ => σ).mass X

namespace Stage

open CategoryTheory.Langlands

variable {σ S} (s : Stage σ S)

-- `abel`, `measured`, `depths`, `rich` instances through Cloud only.
attribute [instance] ci

/-- The diagonal cloud of a stage. -/
@[instance_reducible]
def D : Cloud where
  N := s.U.spool fun _ => σ
  C := s.C
  abel := s.abel
  measured := s.measured
  depths := s.depths
  W := s.wires
  rich := s.rich
  S := s.U.store fun _ => S
  R := s.run
  handles := s.handles

/-- Projection at one angle. Strict tensor and bip. -/
@[instance_reducible]
def atAngle (i : s.I) : TFun s.D.N K := s.U.spoolEval (fun _ => σ) i

theorem tendsto_mass (X : s.D.N) :
    Tendsto (fun i => σ.mass (s.atAngle i X)) s.U.f (𝓝 (s.D.W.rank X)) := by
  let := s.abel
  let := s.measured
  let := s.depths
  change Tendsto _ _ (𝓝 (s.wires.rank X))
  rw [s.weight]
  exact s.U.tendsto_spoolMass _ X

theorem ext_wire {X Y : s.D.N} {f g : Mor X Y}
    (h : ∀ i, (s.atAngle i).map f = (s.atAngle i).map g) : f = g :=
  s.U.spool_ext _ h

/-- Constant global wires. Strict tensor and bip. -/
@[instance_reducible]
def root : TFun K s.D.N where
  obj X := ⟨Ac.piObj fun _ => X, σ.mass X, .of_forall fun _ => le_rfl⟩
  map f := s.U.spoolMor _ _ _ fun _ => f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

@[simp] theorem atAngle_root (i : s.I) (X : K) : s.atAngle i (s.root X) = X := rfl
@[simp] theorem atAngle_root_map (i : s.I) {X Y : K} (f : Mor X Y) :
    (s.atAngle i).map (s.root.map f) = f := rfl

@[simp] theorem rank_root (X : K) : s.D.W.rank (s.root X) = σ.mass X :=
  tendsto_nhds_unique (s.tendsto_mass (s.root X)) tendsto_const_nhds

section

/-- Expansion of wires. -/
@[instance_reducible]
def spread : TFun s.D.N (s.U.Spool fun _ => s.D) where
  obj X := s.U.feed (fun _ => s.D) (fun i => s.root (s.atAngle i X)) (by
    obtain ⟨c,hc⟩ := X.2
    exact ⟨c,hc.mono fun _ h => (s.rank_root _).trans_le h⟩)
  map f := s.U.feedMor _ _ _ fun i => s.root.map ((s.atAngle i).map f)
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

@[simp] theorem pass_spread (X : s.D.N) (i : s.I) :
    s.U.pass _ i (s.spread X) = s.root (s.atAngle i X) := rfl

@[simp] theorem pass_spread_map {X Y : s.D.N} (f : Mor X Y) (i : s.I) :
    (s.U.pass _ i).map (s.spread.map f) = s.root.map ((s.atAngle i).map f) := rfl

variable [Serre.Available.{0}] [Brew]

/-- Repeat angle entries. -/
structure Repeat where
  over : s.D.Over (s.U.brew fun _ => s.D) s.spread
  move (m : s.I → S.Move) : over.emb.Move (s.U.cls m)
    (s.U.cls fun i => s.U.cls fun _ => m i)

@[instance_reducible]
def Repeat.ex {s : Stage σ S} (r : s.Repeat) : s.D.Emb (s.U.brew fun _ => s.D) := r.over.emb

end

section
/-! Horizontal matrices. -/

variable {C : Ac.{0}} (H : AF K C)

abbrev Row (X Y : s.D.N) : Type :=
  ∀ i, Mor (H (s.atAngle i X)) (H (s.atAngle i Y))

/-- Read matrices through. -/
structure Floor where
  hmat (X Y : s.D.N) : s.Row H X Y → s.D.W.Mat X Y

namespace Floor

variable {s H} (b : s.Floor H)

/-- Fixed horizontal matrix. -/
def fixed {X Y : K} (f : Mor (H X) (H Y)) :
    s.D.W.Mat (s.root X) (s.root Y) :=
  b.hmat _ _ fun _ => f

variable [Abel C] [Measured C] {A : Active H} (h : Stored S A)

/-- Compatibility across reading rows. -/
structure Laws : Prop where
  wire {X Y : s.D.N} (f : Mor X Y) :
    b.hmat X Y (fun i => H.map ((s.atAngle i).map f)) = s.D.W.wire.map f
  seq (X Y Z : s.D.N) (f : s.Row H X Y) (g : s.Row H Y Z) :
    b.hmat X Z (fun i => f i ≫ₐ g i) = b.hmat X Y f ≫ₐ b.hmat Y Z g
  add (X Y : s.D.N) (f g : s.Row H X Y) :
    b.hmat X Y (fun i => f i + g i) = b.hmat X Y f + b.hmat X Y g
  whisker (X Y : s.D.N) (f : s.Row H X Y) (Z : s.D.N) :
    b.hmat (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => A.wr (f i) (s.atAngle i Z)) =
      s.D.R.active.wr (b.hmat X Y f) Z
  rk (X Y : s.D.N) (f : s.Row H X Y) (d : ℝ) :
    Tendsto (fun i => max d 0 * (len C).rk (f i)) s.U.f (𝓝 (s.D.W.crk d (b.hmat X Y f)))
  move (X Y : s.D.N) (f : s.Row H X Y) (m : s.I → S.Move) :
    b.hmat X Y (fun i => h.move (m i) (f i)) =
      s.D.R.stored.move (s.U.cls m) (b.hmat X Y f)

end Floor

variable [Serre.Available.{0}] [Brew]

/-- Horizontal sequences repeat literally. -/
def Repeat.Respects {s : Stage σ S} (r : s.Repeat) {H : AF K C} (b : s.Floor H) : Prop :=
  ∀ (X Y : s.D.N) (f : s.Row H X Y),
    r.ex.mat (b.hmat X Y f) =
      s.U.bmat (fun _ => s.D) (s.spread X) (s.spread Y) fun i => b.fixed (f i)

end
end Stage
end ArithmeticShtukas.Diagonal
end OAI.NumberTheory.Langlands
