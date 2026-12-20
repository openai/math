module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.RawUnits

/-!
# Unit cochain readout
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

abbrev U (X : Scheme.{0}) := ((units X).single 0).Rsections

variable {X Y : Scheme.{0}}

abbrev uPull (f : X ⟶ Y) : U Y ⟶ₖ U X := ((unitsMap f).single 0).rg


def read1 (X : Scheme.{0}) : (U X).E 1 ≃+ (units X).D1 :=
  (((units X).asSingle 0).col _ 1 (i := 1) rfl).trans
    (AddEquiv.ofBijective _ (units X).read1_bijective)

lemma read1_pull (f : X ⟶ Y) (x) :
    read1 X ((uPull f).f 1 x) = (unitsMap f).d1 (read1 Y x) := by
  change (units X).read1 (((units X).asSingle 0).col _ 1 _
    ((((unitsMap f).single 0).onCochains _).f _ x)) = _
  rw [AbSh.asSingle_col_arrow]
  exact AbSh.Arrow.read1_cell _ _

def trace1 (x : (U X).E 1) : X.TL :=
  (d1 X (read1 X x)).toMul

lemma trace1_bijective : Bijective (trace1 (X := X)) :=
  Additive.toMul.bijective.comp ((d1 X).bijective.comp (read1 X).bijective)

def read2 (X : Scheme.{0}) : (U X).E 2 ≃+ (units X).D2 :=
  (((units X).asSingle 0).col _ 2 (i := 2) rfl).trans
    (AddEquiv.ofBijective _ (units X).read2_bijective)

lemma read2_pull (f : X ⟶ Y) (x) :
    read2 X ((uPull f).f 2 x) = (unitsMap f).d2 (read2 Y x) := by
  change (units X).read2 (((units X).asSingle 0).col _ 2 _
    ((((unitsMap f).single 0).onCochains _).f _ x)) = _
  rw [AbSh.asSingle_col_arrow]
  exact AbSh.Arrow.read2_cell _ _

def trace2 (x : (U X).E 2) : X.R2ˣ :=
  (d2 X (read2 X x)).toMul

lemma trace2_bijective : Bijective (trace2 (X := X)) :=
  Additive.toMul.bijective.comp ((d2 X).bijective.comp (read2 X).bijective)

@[simp] lemma trace1_zero : trace1 (0 : (U X).E 1) = 1 := by
  rw [trace1,map_zero,map_zero]
  rfl

@[simp] lemma trace1_add (x y : (U X).E 1) :
    trace1 (x + y) = trace1 x * trace1 y := by
  rw [trace1,map_add,map_add]
  rfl

@[simp] lemma trace1_neg (x : (U X).E 1) : trace1 (-x) = (trace1 x)⁻¹ := by
  rw [trace1,map_neg,map_neg]
  rfl

@[simp] lemma trace1_nsmul (n : ℕ) (x : (U X).E 1) :
    trace1 (n • x) = trace1 x ^ n := by
  rw [trace1,map_nsmul,map_nsmul]
  rfl

lemma trace1_pull (f : X ⟶ Y) (x) :
    trace1 ((uPull f).f 1 x) = f.tlMap (trace1 x) := by
  rw [trace1,read1_pull,d1_pull]
  rfl

@[simp] lemma trace2_zero : trace2 (0 : (U X).E 2) = 1 := by
  rw [trace2,map_zero,map_zero]
  rfl

@[simp] lemma trace2_add (x y : (U X).E 2) :
    trace2 (x + y) = trace2 x * trace2 y := by
  rw [trace2,map_add,map_add]
  rfl

@[simp] lemma trace2_neg (x : (U X).E 2) : trace2 (-x) = (trace2 x)⁻¹ := by
  rw [trace2,map_neg,map_neg]
  rfl

@[simp] lemma trace2_nsmul (n : ℕ) (x : (U X).E 2) :
    trace2 (n • x) = trace2 x ^ n := by
  rw [trace2,map_nsmul,map_nsmul]
  rfl

lemma trace2_pull (f : X ⟶ Y) (x) :
    trace2 ((uPull f).f 2 x) = Units.map f.r2.toMonoidHom (trace2 x) := by
  rw [trace2,read2_pull,d2_pull]
  rfl

lemma read2_d (x : (U X).E 1) :
    read2 X ((U X).d (i:=1) (j:=2) rfl x) = (units X).δ1 (read1 X x) := by
  change (units X).read2 (((units X).asSingle 0).col _ (1+1) (i := 2) rfl
    (((((units X).single 0)).cochains _).d (i:=1) _ x)) = _
  rw [CxSh.AsSingle.col_d _ 1 (by decide), AbSh.read2_δ]
  rfl

abbrev d12 (C : Cx) : C.E 1 →+ C.E 2 := C.d (i := 1) (j := 2) (by decide)

lemma curb_trace (x : (U X).E 1) : X.curb (trace1 x) = trace2 (-d12 _ x) := by
  rw [trace1, δ1, trace2, map_neg (read2 X), d12, read2_d]

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
