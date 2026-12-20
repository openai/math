module
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C09.Chart.Column

/-!
# Frames

Four presentations of an object (the middle cohomology), each a range
or subquotient presentation. Cross comparisons are part of the data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Obj

variable {C : Stage}

/-- Pull columns along a partial function, using zero for missing entries. -/
def hit (W : C.Obj) {ι κ : Type} [Finite ι] [Finite κ] (f : κ → Option ι) :
    C.copies ι W ⟶ₒ C.copies κ W :=
  Hom.pi (fun j => (f j).elim 0 (eval _))

lemma eval_hit (W : C.Obj) {ι κ : Type} [Finite ι] [Finite κ] (f : κ → Option ι) (j : κ) :
    (eval _ j).comp (hit W f) = (f j).elim 0 (eval _) :=
  Hom.ext fun _ => rfl

lemma hit_apply (W : C.Obj) {ι κ : Type} [Finite ι] [Finite κ] (f : κ → Option ι)
    (x) (j) : hit W f x j = (f j).elim 0 x := by
  change (Option.elim (f j) 0 (eval _)) x = _
  cases f j <;> rfl


/-- The common incidence data for each presentation, fixed over all stages
and the matching system. The first Bool selects positive (`true`) vs negative;
the second selects the slope sign. -/
structure Wiring where
  I (pos pm : Bool) : Type
  [finite (pos pm) : Finite (I pos pm)]
  cell (p m : Bool) : I false m → Option (I true p)

attribute [instance] Wiring.finite

def Wiring.wire (b : Wiring) (W : C.Obj) (p m : Bool) :
    C.copies (b.I true p) W ⟶ₒ C.copies (b.I false m) W :=
  hit W (b.cell p m)

lemma Wiring.wire_apply (b : Wiring) (W : C.Obj) (p m : Bool) (x j) :
    b.wire W p m x j = (b.cell p m j).elim 0 x :=
  hit_apply W _ x j


variable {W : C.Obj}

/-- The frames present `Y` using auxiliary windows paired with columns.
A positive frame is a span from a window to columns and to `Y`;
a negative frame has the arrows reversed. -/
structure Frames (b : Wiring) (R : (Palette.sheets W).Domain) (Y : C.Obj) where
  P (p : Bool) : C.Obj
  Pw (p) : R.Win (P p)
  incl (p) : P p ⟶ₒ C.copies (b.I true p) W
  onto (p) : P p ⟶ₒ Y
  K (m : Bool) : C.Obj
  Kw (m) : R.Win (K m)
  proj (m) : C.copies (b.I false m) W ⟶ₒ K m
  into (m) : Y ⟶ₒ K m
  square (p m x) : proj m (b.wire W p m (incl p x)) = into m (onto p x)

namespace Frames

variable {b : Wiring} {R : (Palette.sheets W).Domain} {Y : C.Obj}
variable (f : Frames b R Y)

/-- The marked cut, which we will require to match grading. -/
def mark : (pos pm : Bool) → (C.copies (b.I pos pm) W).Cut
  | true, p => (f.incl p).range
  | false, m => (f.proj m).ker

lemma mark_pos (p) : f.mark true p = (f.incl p).range := rfl
lemma mark_neg (m) : f.mark false m = (f.proj m).ker := rfl


open Palette.Window

/-- Frame validity at a scalar test, using the window chart. -/
structure Valid [C.Full] (y : R.Win Y) (D : Chart R.palette) : Prop where
  incl (p) : D.SatMono (f.Pw p).expr (full R (Sheet.copies W (b.I true p))).expr (f.incl p)
  onto (p) : D.StrictEpi (f.Pw p).expr y.expr (f.onto p)
  proj (m) : D.StrictEpi (full R (Sheet.copies W (b.I false m))).expr (f.Kw m).expr (f.proj m)
  into (m) : D.SatMono y.expr (f.Kw m).expr (f.into m)

end Frames

end OAI.NumberTheory.BSD.C11.G
