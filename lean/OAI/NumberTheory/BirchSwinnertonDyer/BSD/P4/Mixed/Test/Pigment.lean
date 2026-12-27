module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MixedWheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Painting slot operators

In an eye, a locally constant matrix on the archimedean sectors
acts on the observed slots. Though labeled integrally here, the
operator depends only on the labels modulo `p^n`.

First we fix a little biproduct notation for rectangular
amplifications of arbitrary raw objects.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
open scoped _root_.Matrix
namespace BSD.P4.Mixed.Test
open P2 P3 Log Seed Columns
variable {R : Realization} [R.World] (u : Test R)
    {m n k : BSD.Shape}

section

omit [R.World]

abbrev canvas (m) (X) := u.eye.obj (Amp.arr m X)

abbrev tip (m : BSD.Shape) (X) := Amp.tip u.eye m X
abbrev pin (m : BSD.Shape) (X) := Amp.pin u.eye m X

variable {X Y Z : Raw R.A}

def cell (f : u.canvas m X ⟶ u.canvas n Y) (i : n) (j : m) :=
  u.pin m X j ≫ f ≫ u.tip n Y i

lemma cell_ext {f g : u.canvas m X ⟶ u.canvas n Y}
    (h : ∀ i j, u.cell f i j = u.cell g i j) : f = g := by
  refine Amp.pin_ext u.eye fun j => Amp.tip_ext u.eye fun i => ?_
  simpa only [cell,assoc] using h i j


lemma cell_comp (f : u.canvas m X ⟶ u.canvas k Y) (g : u.canvas k Y ⟶ u.canvas n Z)
    (i : n) (j : m) :
    u.cell (f ≫ g) i j = ∑ b : k, u.cell f b j ≫ u.cell g i b := by
  unfold cell
  rw [assoc, Amp.via u.eye f]
  simp only [comp_sum,assoc]

lemma cell_copy_left (s : X ⟶ Y) (g : u.canvas m Y ⟶ u.canvas n Z)
    (i : n) (j : m) :
    u.cell (u.eye.map (Amp.addCopy m s) ≫ g) i j = u.eye.map s ≫ u.cell g i j := by
  rw [cell, assoc,Amp.pin_addCopy_assoc,cell]

lemma cell_copy_right (g : u.canvas m X ⟶ u.canvas n Y) (s : Y ⟶ Z)
    (i : n) (j : m) :
    u.cell (g ≫ u.eye.map (Amp.addCopy n s)) i j = u.cell g i j ≫ u.eye.map s := by
  rw [cell, assoc,Amp.addCopy_tip,cell,assoc,assoc]

def block (F : n → m → (u.eye.obj X ⟶ u.eye.obj Y)) :
    u.canvas m X ⟶ u.canvas n Y :=
  Amp.row u.eye m fun j => Amp.col u.eye n fun i => F i j

lemma cell_block (F : n → m → (u.eye.obj X ⟶ u.eye.obj Y)) (i j) :
    u.cell (u.block F) i j = F i j := by
  rw [cell,block,Amp.pin_row_assoc,Amp.col_tip]


lemma cell_join (f : u.canvas m X ⟶ u.canvas n Y) :
    (∑ i, ∑ j, (u.tip m X j ≫ u.cell f i j ≫ u.pin n Y i)) = f := by
  conv_rhs => rw [← id_comp f, ← comp_id (_ ≫ f), ← Amp.total u.eye m X, ← Amp.total u.eye n Y]
  simp only [comp_sum, sum_comp,cell,assoc]

variable (f g : u.canvas m X ⟶ u.canvas n Y) (i : n) (j : m)

lemma cell_add : u.cell (f+g) i j = u.cell f i j + u.cell g i j := by
  rw [cell,add_comp,comp_add]; rfl

lemma cell_neg : u.cell (-f) i j = -u.cell f i j := by
  rw [cell,neg_comp,comp_neg]; rfl

lemma cell_sub : u.cell (f-g) i j = u.cell f i j - u.cell g i j := by
  rw [sub_eq_add_neg,sub_eq_add_neg,cell_add,cell_neg]

/-- Raw matrix of operators. -/
def swatch {A : Type*} [Ring A] {X Y : Raw A} (m n : BSD.Shape) (F : n → m → (X ⟶ Y)) : Amp.arr m X ⟶ Amp.arr n Y :=
  Raw.sumDesc fun j => Raw.sumLift fun i => F i j

lemma cell_swatch (F : n → m → (X ⟶ Y)) :
    u.cell (u.eye.map (swatch m n F)) i j = u.eye.map (F i j) := by
  rw [cell,pin,tip,Amp.pin,Amp.tip,← Functor.map_comp,← Functor.map_comp,
    swatch,Raw.sumIncl_desc_assoc,Raw.lift_sumProj]


abbrev period : ℕ := u.p.val ^ u.n

lemma period_kills {W} (h : u.eye.obj X ⟶ W) :
    u.period • h = 0 := by
  have a : u.period • 𝟙 (u.eye.obj X) = 0 :=
    CoeffMod.map_char (R.eval.flip.obj X) _
  rw [← id_comp h,← nsmul_comp,a,zero_comp]

end


/-! Labels and their residue -/

abbrev Pigment := Local arch ℤ

def hue (x : PlaceOver arch) : Pigment →+* ZMod u.period :=
  (Int.castRingHom _).comp (LocallyConstant.evalRingHom x)

omit [R.World] in
lemma fades {a : Pigment} (h : ∀ x, u.hue x a = 0) :
    ∃ b : Pigment, u.period • b = a := by
  refine ⟨LocallyConstant.map (· / (u.period : ℤ)) a,?_⟩
  ext x
  change u.period • (a x / (u.period : ℤ)) = a x
  rw [nsmul_eq_mul,mul_comm]
  exact Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (h x))

abbrev wash (x : PlaceOver arch) (M : Matrix n m Pigment) := M.map (u.hue x)


section
omit [R.World]
variable (x : PlaceOver arch)
lemma wash_add (M N : Matrix n m Pigment) :
    u.wash x (M + N) = u.wash x M + u.wash x N := by ext; simp [wash]

lemma wash_mul (M : Matrix n k Pigment) (N : Matrix k m Pigment) :
    u.wash x (M*N) = u.wash x M * u.wash x N := Matrix.map_mul

lemma wash_castInt (M : Matrix n m ℤ) :
    u.wash x (M.castInt _) = M.castInt _ := by ext; simp [wash]

lemma wash_one : u.wash x (1 : Matrix n n Pigment) = 1 := by
  simpa only [Matrix.castInt_one] using u.wash_castInt x (1 : Matrix n n ℤ)
end


/-! Dye operations in a slot -/

abbrev band := archBand u.r.s u.r.t
abbrev thread := R.sWire (realAxis u.r.x)
abbrev single := u.eye.obj (u.r.slot R)

abbrev eyeRaw := RawOver.forget (R.palette {realAxis u.r.x}) ⋙ u.eye

def dye : Pigment →+ (u.single ⟶ u.single) where
  toFun a := u.eyeRaw.map (Columns.emit (R.binary_sWire (realAxis u.r.x)) u.band a)
  map_add' _ _ := by rw [map_add, Functor.map_add]
  map_zero' := by rw [map_zero, Functor.map_zero]

lemma dye_eq (a) :
    u.dye a = u.eyeRaw.map (Columns.emit (R.binary_sWire (realAxis u.r.x)) u.band a) := rfl


lemma dye_congr {a b} (h : ∀ x, u.hue x a = u.hue x b) :
    u.dye a = u.dye b := by
  obtain ⟨c,hc⟩ := u.fades (a := a-b) (fun x => by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero,← map_sub,← hc,map_nsmul]
  exact u.period_kills _

lemma dye_one : u.dye 1 = 𝟙 _ := by
  erw [dye_eq, emit_one, u.eyeRaw.map_id]
  rfl

lemma dye_mul (a b) : u.dye (a*b) = u.dye b ≫ u.dye a :=
  (congrArg u.eyeRaw.map (emit_emit (R.binary_sWire _) u.band b a).symm).trans
    (u.eyeRaw.map_comp ..)

lemma dye_intCast (a : ℤ) : u.dye a = a • 𝟙 _ := by
  rw [← dye_one,← map_zsmul,zsmul_eq_mul,mul_one]


def paint (M : Matrix n m Pigment) : u.reel m ⟶ u.reel n :=
  u.block (fun i j => u.dye (M i j))

lemma cell_paint (M : Matrix n m Pigment) (i j) :
    u.cell (u.paint M) i j = u.dye (M i j) :=
  u.cell_block ..


lemma paint_congr {M N : Matrix n m Pigment}
    (h : ∀ x, u.wash x M = u.wash x N) : u.paint M = u.paint N := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,cell_paint]
  exact u.dye_congr fun x => Matrix.ext_iff.mpr (h x) i j

lemma paint_add (M N : Matrix n m Pigment) :
    u.paint (M+N) = u.paint M + u.paint N := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,cell_add,cell_paint,cell_paint,Matrix.add_apply,map_add]

lemma paint_mul (M : Matrix n k Pigment) (N : Matrix k m Pigment) :
    u.paint (M*N) = u.paint N ≫ u.paint M := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,cell_comp,Matrix.mul_apply,map_sum]
  simp only [dye_mul,cell_paint]

lemma paint_one : u.paint (1 : Matrix n n Pigment) = 𝟙 _ := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,Matrix.one_apply,cell,id_comp,Amp.pin_tip]
  split <;> simp [dye_one]

lemma paint_castInt (M : Matrix n m ℤ) :
    u.paint (M.castInt _) = u.mat M := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,Matrix.castInt_apply,dye_intCast]
  change _ = u.cell (u.eye.map (swatch m n (fun i j => M i j • 𝟙 _))) i j
  rw [cell_swatch,Functor.map_zsmul,u.eye.map_id]



/-! Sector action. It is convenient to lift as a sum over all tints. -/

def sig (C : Coeff) : Matrix C.ι C.ι Pigment :=
  let r := u.raster C
  Matrix.of fun i j => ∑ k, r.ink true k i j • flag (r.cell k)

omit [R.World] in
lemma sig_val (C : Coeff) (x) (i j) :
    u.sig C i j x = (u.raster C).ink true ((u.raster C).tint x) i j := by
  let r := u.raster C
  change LocallyConstant.evalRingHom x (∑ k, r.ink true k i j • flag (r.cell k)) = _
  rw [map_sum]
  simp_rw [map_zsmul]
  rw [Finset.sum_eq_single (r.tint x)]
  · have e : LocallyConstant.evalRingHom x (flag (r.cell (r.tint x))) = 1 :=
      flag_in (show x ∈ r.cell (r.tint x) from rfl)
    rw [e,zsmul_eq_mul,mul_one,Int.cast_id]
  · intro k _ h
    have e : LocallyConstant.evalRingHom x (flag (r.cell k)) = 0 :=
      flag_out (show x ∉ r.cell k from Ne.symm h)
    rw [e,smul_zero]
  · simp

omit [R.World] in
lemma wash_sig (C : Coeff) (x) :
    u.wash x (u.sig C) = Proxy.residue C u.p u.n x := by
  ext i j
  change ((u.sig C i j x : ℤ) : ZMod u.period) = _
  rw [sig_val]
  exact Matrix.ext_iff.mpr ((u.raster C).ink_cast true ((u.raster C).tint x)) i j


lemma sig_emit (C : Coeff) (i j) :
    emit (R.binary_sWire (realAxis u.r.x)) u.band (u.sig C i j) =
      (u.raster C).adj u.thread u.band true i j := by
  simp only [sig, Matrix.of_apply,map_sum,map_zsmul,emit_flag]
  rfl

lemma paint_sig (C : Coeff) : u.paint (u.sig C) = u.gauge C := by
  refine u.cell_ext fun i j => ?_
  rw [cell_paint,dye_eq,sig_emit]
  exact (Amp.entry_build u.eye
    (fun i j => ((u.raster C).adj u.thread u.band true i j).raw) i j).symm


/-! Reading on cells -/

abbrev canvasW (m) := u.canvas m (u.r.wire R)
abbrev singleW := u.eye.obj (u.r.wire R)

abbrev brush : u.singleW ⟶ u.single := u.eye.map (u.r.read R)

lemma cell_read (g : u.reel m ⟶ u.reel n) (i j) :
    u.cell (u.read m ≫ g) i j = u.brush ≫ u.cell g i j :=
  u.cell_copy_left ..

lemma cell_scan (C : Coeff) (i j) :
    u.cell (u.scan C) i j = u.brush ≫ u.dye (u.sig C i j) := by
  rw [scan,cell_read,← paint_sig,cell_paint]

abbrev canvasMat (M : Matrix n m ℤ) : u.canvasW m ⟶ u.canvasW n :=
  u.eye.map (Raw.copiesInt _ M)

@[reassoc] lemma canvas_nat (M : Matrix n m ℤ) :
    u.read m ≫ u.mat M = u.canvasMat M ≫ u.read n := by
  rw [read,read,mat,canvasMat,← Functor.map_comp,← Functor.map_comp]
  exact congrArg u.eye.map (Raw.map_copiesInt _ _)

end BSD.P4.Mixed.Test

end

/-!
# The off-diagonal

When a sequence has Gaussian-trivial cokernel C, a lattice
splitting s determines a splitting over each arch band that
accords with s in the gauged coordinates of the readings. It is
obtained by applying the sector action to s, i.e. adding the
off-diagonal Galois column to s. Using the effective reading
bounds, it sends the plate of C into the plate of B.
-/

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
open scoped _root_.Matrix
namespace BSD.P4.Mixed.Test
open P2 P3 Log Seed Columns
variable {R : Realization} [R.World] (u : Test R)
    {m n k : BSD.Shape}

section
omit [R.World]

abbrev tone (C : Coeff) (x) := Proxy.residue C u.p u.n x

variable {B C : Coeff}

lemma tone_line (h : C.KTrivial) (x) :
    u.tone C x = 1 := by
  unfold tone Proxy.residue
  rw [h _ _ (ArchSector.toPlace.symm x).prop]
  exact Matrix.map_one _ (map_zero _) (map_one _)


lemma tone_nat (j : B ⟶ C) (x) :
    j.matrix.castInt _ * u.tone B x =
      u.tone C x * j.matrix.castInt _ := by
  let f : ℤ_[u.p] →+* ZMod u.period := PadicInt.toZModPow u.n
  have e : j.matrix.castInt _ = (j.matrix.castInt _).map f := by ext; simp
  unfold tone Proxy.residue
  erw [e, ← Matrix.map_mul, ← Matrix.map_mul, j.isEquivariant u.p]

end


lemma scan_line {C : Coeff} (h : C.KTrivial) :
    u.scan C = u.read C.ι := by
  have e : u.paint (u.sig C) = u.paint 1 :=
    u.paint_congr (fun x => by rw [u.wash_sig,u.wash_one]; exact u.tone_line h x)
  rw [scan,← paint_sig,e,paint_one,comp_id]


section
variable {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
    (s : Matrix.Splitting i.matrix j.matrix) (h : C.KTrivial)

abbrev tau : Matrix A.ι C.ι Pigment :=
  s.r.castInt _ * u.sig B * s.s.castInt _

omit [R.World] in
lemma wash_tau (x) : u.wash x (u.tau s) = Proxy.offDiag s u.p u.n x := by
  rw [tau,wash_mul,wash_mul,wash_sig,wash_castInt,wash_castInt]


abbrev twist : Matrix B.ι C.ι Pigment :=
  s.s.castInt _ + i.matrix.castInt _ * u.tau s

include h

omit [R.World] in
lemma twist_square (x) :
    u.wash x (u.twist s) = u.tone B x * s.s.castInt _ := by
  rw [twist,wash_add,wash_mul,wash_castInt,wash_castInt,wash_tau]
  unfold Proxy.offDiag
  rw [← tone]
  let M := u.tone B x * s.s.castInt (ZMod u.period)
  have d : j.matrix.castInt (ZMod u.period) * M = 1 := by
    unfold M
    rw [← Matrix.mul_assoc,u.tone_nat,u.tone_line h,Matrix.one_mul,← Matrix.castInt_mul,
      s.ps, Matrix.castInt_one]
  rw [add_comm,Matrix.mul_assoc]
  conv_lhs => rhs; rw [← Matrix.mul_one (s.s.castInt (ZMod u.period)), ← d]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc (s.s.castInt (ZMod u.period)),← Matrix.add_mul,
    ← Matrix.castInt_mul,← Matrix.castInt_mul,← Matrix.castInt_add,s.id,
    Matrix.castInt_one,Matrix.one_mul]


lemma twist_scan :
    u.scan C ≫ u.paint (u.twist s) =
      u.canvasMat s.s ≫ u.scan B := by
  have e : u.paint (u.twist s) = u.mat s.s ≫ u.gauge B := by
    rw [← paint_castInt,← paint_sig,← paint_mul]
    exact u.paint_congr (fun x => by
      rw [wash_mul,wash_sig,wash_castInt]
      exact u.twist_square s h x)
  rw [scan_line u h,e,canvas_nat_assoc]

end

/-- Sensor target for off-diagonal correction. -/
abbrev crossP {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
    (s : Matrix.Splitting i.matrix j.matrix) :=
  u.paint (u.tau s)

variable (X Y Z : Primary) {i : X.obj ⟶ Y.obj} {j : Y.obj ⟶ Z.obj}
    (s : Matrix.Splitting i.matrix j.matrix) (h : Z.obj.KTrivial)

include h

lemma line_plus : u.V (.plus Z) = u.J Z.obj :=
  u.full Z h.drWeights

lemma crossP_maps :
    (u.V (.plus Z)).push (u.mat s.s + u.crossP s ≫ u.mat i.matrix) ≤
      u.V (.plus Y) := by
  have e : u.paint (u.twist s) = u.mat s.s + u.crossP s ≫ u.mat i.matrix := by
    rw [twist,paint_add,paint_mul,paint_castInt,paint_castInt]
  rw [← e,u.line_plus _ h,J,← Subobject.image_comp,u.twist_scan s h]
  exact (imageSubobject_comp_le ..).trans (u.effective Y)

end BSD.P4.Mixed.Test

end
end OAI.NumberTheory.BirchSwinnertonDyer
