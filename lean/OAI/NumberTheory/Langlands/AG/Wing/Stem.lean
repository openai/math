module

public import OAI.NumberTheory.Langlands.AG.Wing.Coords
public import OAI.NumberTheory.Langlands.AG.Rose
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span

/-!
# Stems and ratio spaces

Packages cutter lists in a way suitable particularly for making a slight
perturbation of the cutters on extending a geometry over a trait.
Notation matches the eventual special fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}

/-- A list of cutters. -/
structure Stem (X : Space k) (ι : Type) where
  x : ι → (unit X).Sec

namespace Stem
open QIdeal

variable (p : Stem X ι)

def pull (f : Y ⟶ X) : Stem Y ι := ⟨fun i => (p.x i).pull f⟩

/-! ## Center -/

def ideal : QIdeal X := span p.x

/-- Common zero locus. -/
abbrev C := p.ideal.zeros.space

abbrev c : p.C ⟶ X := p.ideal.zeros.ι

lemma mem_C {A} (y : X A) :
    p.ideal.zeros.mem y ↔ ∀ i, (p.x i).eval y = 0 := by
  rw [mem_zeros, ideal, val_span, eq_bot_iff, Ideal.span_le, Set.range_subset_iff]
  exact Iff.rfl

@[simp] lemma x_c (i : ι) : (p.x i).pull p.c = 0 := Sec.ext fun _ y => (p.mem_C _).mp y.2 i

def liftC (f : Y ⟶ X) (h : ∀ i, (p.x i).pull f = 0) : Y ⟶ p.C :=
  p.ideal.zeros.lift f fun y => (p.mem_C _).mpr fun i =>
    congrArg (fun s => s.eval y) (h i)

@[reassoc (attr := simp)]
lemma liftC_c (f : Y ⟶ X) (h) : p.liftC f h ≫ p.c = f := rfl

/-! ## Ratio space -/

/-- Potential strict wing. -/
abbrev S := Rose (freeLift p.x)

abbrev ιS : p.S ⟶ ProjSpace X ι := Rose.ι _

/-- Projection from the strict wing. -/
def s : p.S ⟶ X := Rose.π _

@[reassoc (attr := simp)]
lemma ιS_π : p.ιS ≫ ProjSpace.π X ι = p.s := rfl

def v : Coords p.S ι := (Coords.univ X ι).pull p.ιS

def stamp : Stamp p.S := Rose.stamp _

lemma ideal_stamp : p.stamp.ideal = p.ideal.pull p.s := Rose.ideal_stamp _

/-- Canonical exceptional divisor section as a map. -/
def e : p.v.L.sheaf ⟶ unit p.S := p.stamp.e

lemma fac (i : ι) : Sec.map p.e (p.v.v i) = (p.x i).pull p.s := by
  let r := Rose.route (freeLift p.x)
  change Sec.map r.s.e (Sec.map r.q (freeGen p.S i)) = _
  erw [← Sec.map_comp, r.fac]
  exact congrArg (Sec.pull p.s) (freeLift_gen p.x i)

lemma fac_pull (f : Y ⟶ p.S) (i : ι) :
    Sec.map ((QC.pull f).map p.e) ((p.v.pull f).v i) =
      (p.x i).pull (f ≫ p.s) :=
  congrArg (Sec.pull f) (p.fac i)

lemma extS {f g : Y ⟶ p.S} (h : f ≫ p.s = g ≫ p.s)
    (hv : (p.v.pull f).Same (p.v.pull g)) : f = g :=
  (cancel_mono p.ιS).mp (Coords.ext h hv)

section
variable (f : Y ⟶ X) (a : Coords Y ι) (d : a.L.sheaf ⟶ unit Y)
variable (h : ∀ i, Sec.map d (a.v i) = (p.x i).pull f)

/-- Lift a list of ratios fitting the cutters. -/
def liftS (h : ∀ i, Sec.map d (a.v i) = (p.x i).pull f) : Y ⟶ p.S :=
  Rose.lift (f := f) {
    s := ⟨a.L, d⟩
    q := freeLift a.v
    surj := (surjective_freeLift _).mpr a.span
    fac := (freeLift_comp a.v d).trans <|
      (congrArg freeLift (funext h)).trans (pull_freeLift f p.x).symm }

lemma liftS_ιS : p.liftS f a d h ≫ p.ιS = a.map f := rfl

@[reassoc (attr := simp)] lemma liftS_s : p.liftS f a d h ≫ p.s = f := rfl

lemma liftS_v : (p.v.pull (p.liftS f a d h)).Same a := a.univ_map f

end

end Stem
end OAI.NumberTheory.Langlands.AG.Wing
