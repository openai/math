module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogSymBounds
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogTensor
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogDual

/-!
# Tensor and dual costs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open OAI.NumberTheory.Transcendence Matrix Coefficients

variable {r : ThermalInput} {s t : GrowthTerm}

namespace WithinBound

open LogLattice

variable {A ι m n : Type} [CommRing A] [HeightBound A] [Finite ι]
  [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma glDual {x : GL m A} (hx : WithinBound r x s) :
    WithinBound r (Groups.glDual x) s :=
  ⟨fun i j => hx.unitInv.val.entry j i, fun i j => hx.val.entry j i⟩

variable [BoundedArithmetic A]

omit [DecidableEq m] [DecidableEq n] in
lemma negTranspose {x : Matrix m n A} (hx : WithinBound r x s) :
    WithinBound r (-xᵀ) ((negCheap (X := A)).bill.chain s) :=
  mat fun i j => (hx.entry j i).neg

lemma glTens {x : GL m A} {y : GL n A} (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (Groups.glTens (x,y)) ((BoundedArithmetic.mul (X := A)).bill.chain (s.join t)) :=
  ⟨fun i j => (hx.val.entry i.1 j.1).mul (hy.val.entry _ _),
    fun i j => (hx.unitInv.val.entry i.1 j.1).mul (hy.unitInv.val.entry _ _)⟩

lemma tsumM {x : Matrix m m A} {y : Matrix n n A} (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (LogLattice.tsumM x y) ((BoundedArithmetic.add (X := A)).bill.chain
      ((s.join (.fixed (0:A))).join (t.join (.fixed (0:A))))) :=
  mat fun i j => (WithinBound.ite _ (hx.entry i.1 j.1) fixed).add (WithinBound.ite _ (hy.entry _ _) fixed)

lemma logDualBound :
    BoundExists fun q => ∀ {r} {m : Type} [DecidableEq m] [Fintype m] {K : SplitBundle A ι m},
      WithinBound r K s → WithinBound r K.dual q := by
  start_ticket
  intro r m _ _ K h
  exact rack (.pi fun i => (h.rackδ.ap i).neg) h.rackS.glDual h.rackT.glDual
    (.pi fun a => (h.rackNum.ap a).negTranspose) h.rackQ.glDual

lemma logDual {K : SplitBundle A ι m} (h : WithinBound r K s) :
    WithinBound r K.dual (logDualBound (A := A) (ι := ι) (s := s)).bill :=
  logDualBound.pay h

lemma logTensorBound :
    BoundExists fun q => ∀ {r} {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {K : SplitBundle A ι m} {L : SplitBundle A ι n},
      WithinBound r K s → WithinBound r L t → WithinBound r (K.tensor L) q := by
  start_ticket
  intro r m n _ _ _ _ K L h k
  exact rack (.pi fun i => (h.rackδ.ap i.1).add (k.rackδ.ap i.2)) (h.rackS.glTens k.rackS)
    (h.rackT.glTens k.rackT) (.pi fun a => (h.rackNum.ap a).tsumM (k.rackNum.ap a))
    (h.rackQ.glTens k.rackQ)

lemma logTensor {K : SplitBundle A ι m} {L : SplitBundle A ι n} (h : WithinBound r K s) (k : WithinBound r L t) :
    WithinBound r (K.tensor L) (logTensorBound (A := A) (ι := ι) (s := s) (t := t)).bill :=
  logTensorBound.pay h k

end WithinBound

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds
