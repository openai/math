module
public import OAI.NumberTheory.BirchSwinnertonDyer.FrameExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-!
# Integral frame transitions

Maps expressed in two pole frames.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

namespace Disk

variable (B : MIso ι ι (Mer p)) (C : MIso κ κ (Mer p)) (D : MIso ν ν (Mer p))
  (f : Matrix κ ι ℤ_[p]) (F : Matrix κ ι (AInf p))

/-- Matrix in frame coordinates. -/
def lens : Matrix κ ι (AInf p) :=
  (C.inv * f.map (algebraMap ℤ_[p] (Mer p)) * B.val).descend (Mer.of p)

/-- Test that F is f in frame coordinates. -/
def Focus : Prop :=
  F.map (Mer.of p) = C.inv * f.map (algebraMap ℤ_[p] (Mer p)) * B.val

namespace Focus

lemma one : Focus B B 1 1 := by
  rw [Focus, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, B.inv_val]

lemma zero : Focus B C 0 0 := by
  rw [Focus, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.mul_zero, Matrix.zero_mul]

variable {B C D f F}

lemma map (h : Focus B C f F) :
    F.map (Mer.of p) = C.inv * f.map (algebraMap ℤ_[p] (Mer p)) * B.val := h

lemma square (h : Focus B C f F) :
    C.val * F.map (Mer.of p) = f.map (algebraMap ℤ_[p] (Mer p)) * B.val := by
  rw [h.map, Matrix.mul_assoc C.inv, C.val_inv_mul]

lemma add {g : Matrix κ ι ℤ_[p]} {G} (h : Focus B C f F) (k : Focus B C g G) :
    Focus B C (f + g) (F + G) := by
  rw [Focus, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    h.map, k.map, Matrix.mul_add, Matrix.add_mul]

lemma mul {g : Matrix ν κ ℤ_[p]} {G} (k : Focus C D g G) (h : Focus B C f F) :
    Focus B D (g * f) (G * F) := by
  rw [Focus, Matrix.map_mul, Matrix.map_mul, k.map, Matrix.mul_assoc, h.square]
  simp only [Matrix.mul_assoc]

lemma eq {g : Matrix κ ι ℤ_[p]} {G} (h : Focus B C f F) (k : Focus B C g G)
    (e : f = g) : F = G :=
  Matrix.map_injective (Mer.of_injective p) (by dsimp only; rw [h.map, k.map, e])

/-- Conjugating a split sequence. -/
def splitting {g : Matrix ν κ ℤ_[p]} {G} {R} {S}
    (hi : Focus B C f F) (hp : Focus C D g G)
    (e : Matrix.Splitting f g) (hr : Focus C B e.r R) (hs : Focus D C e.s S) :
    Matrix.Splitting F G where
  r := R
  s := S
  zero := (hp.mul hi).eq (.zero _ _) e.zero
  ri := (hr.mul hi).eq (.one _) e.ri
  ps := (hp.mul hs).eq (.one _) e.ps
  id := ((hi.mul hr).add (hs.mul hp)).eq (.one _) e.id

end Focus
end Disk

namespace MatRep

variable (X : LocalRep p ι) (Y : LocalRep p κ)

/-- Insertion of the étale lattice in the chosen pole frame (effective weights). -/
def shoot (j : ℤ) : Matrix ι ι (AInf p) :=
  lens 1 (X.frame j) 1

/-- Increase of cutoff (effective weights). -/
def tau (i j : ℤ) : Matrix ι ι (AInf p) :=
  lens (X.frame i) (X.frame j) 1

/-- Coefficient matrix in pole frames. -/
def refract (j : ℤ) (f : Matrix κ ι ℤ_[p]) : Matrix κ ι (AInf p) :=
  lens (X.frame j) (Y.frame j) f

variable {X Y} {i j k w : ℤ} {f : Matrix κ ι ℤ_[p]}
variable {B : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}

lemma IsEquivariant.focus_lens (h : X.IsEquivariant Y f)
    (b : X.IsFrame j B) (c : Y.IsFrame j C) :
    Focus B C f (lens B C f) :=
  (h.descends b c).map_descend

lemma IsEquivariant.focus_refract (h : X.IsEquivariant Y f)
    (x : X.IsDR) (y : Y.IsDR) (j : ℤ) :
    Focus (X.frame j) (Y.frame j) f (X.refract Y j f) :=
  h.focus_lens (x.isFrame j) (y.isFrame j)

namespace DRWeights

variable (h : X.DRWeights 0 w)
include h

lemma focus_shoot (j : ℤ) :
    Focus 1 (X.frame j) 1 (X.shoot j) := by
  unfold Focus shoot lens
  apply Matrix.Descends.map_descend
  rw [MIso.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_one]
  exact (h.isDR.isFrame j).inv_descends h

lemma focus_tau (hij : i ≤ j) :
    Focus (X.frame i) (X.frame j) 1 (X.tau i j) := by
  unfold Focus tau lens
  apply Matrix.Descends.map_descend
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact (h.isDR.isFrame i).inc (h.isDR.isFrame j) hij h

lemma map_shoot (j : ℤ) :
    (X.shoot j).map (Mer.of p) = (X.frame j).inv := by
  rw [(h.focus_shoot j).map, Matrix.map_one _ (map_zero _) (map_one _)]
  simp [MIso.val_one]

lemma map_tau (hij : i ≤ j) :
    (X.tau i j).map (Mer.of p) = (X.frame j).inv * (X.frame i).val := by
  rw [(h.focus_tau hij).map, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

lemma tau_trans (hij : i ≤ j) (hjk : j ≤ k) :
    X.tau j k * X.tau i j = X.tau i k :=
  ((h.focus_tau hjk).mul (h.focus_tau hij)).eq (h.focus_tau (hij.trans hjk)) (by simp)

lemma tau_self (j : ℤ) : X.tau j j = 1 :=
  (h.focus_tau le_rfl).eq (.one _) rfl

lemma tau_shoot (hij : i ≤ j) : X.tau i j * X.shoot i = X.shoot j :=
  ((h.focus_tau hij).mul (h.focus_shoot i)).eq (h.focus_shoot j) (by simp)

end DRWeights

lemma IsEquivariant.tau_refract {w' : ℤ} (h : X.IsEquivariant Y f)
    (x : X.DRWeights 0 w) (y : Y.DRWeights 0 w') (hij : i ≤ j) :
    Y.tau i j * X.refract Y i f = X.refract Y j f * X.tau i j :=
  ((y.focus_tau hij).mul (h.focus_refract x.isDR y.isDR i)).eq
    ((h.focus_refract x.isDR y.isDR j).mul (x.focus_tau hij)) (by simp)

lemma focus_etale (f : Matrix κ ι ℤ_[p]) :
    Focus 1 1 f (f.map (algebraMap ℤ_[p] (AInf p))) := by
  rw [Focus, MIso.val_one, MIso.inv_one, Matrix.mul_one, Matrix.one_mul]
  rfl

lemma shoot_focus {w' : ℤ} {F}
    (x : X.DRWeights 0 w) (y : Y.DRWeights 0 w')
    (h : Focus (X.frame i) (Y.frame j) f F) :
    F * X.shoot i = Y.shoot j * f.map (algebraMap ℤ_[p] (AInf p)) :=
  (h.mul (x.focus_shoot i)).eq ((y.focus_shoot j).mul (focus_etale f)) (by simp)

section Backwards

variable (X)

/-- Reverse transition with the leg fee. -/
def tauBack (a : ℕ) (i j : ℤ) : Matrix ι ι (AInf p) :=
  (Mer.of p (AInf.xiProd p i j ^ a) •
    ((X.frame i).inv * (X.frame j).val)).descend (Mer.of p)

namespace DRWeights

variable {X} {a : ℕ} (h : X.DRWeights 0 a)
include h

lemma map_tauBack (hij : i ≤ j) :
    (X.tauBack a i j).map (Mer.of p) =
      Mer.of p (AInf.xiProd p i j ^ a) • ((X.frame i).inv * (X.frame j).val) := by
  unfold tauBack
  apply Matrix.Descends.map_descend
  simpa using (h.isDR.isFrame i).dec (w := a) (h.isDR.isFrame j) hij h

lemma tauBack_mul_tau (hij : i ≤ j) :
    X.tauBack a i j * X.tau i j = AInf.xiProd p i j ^ a • 1 := by
  apply Matrix.map_injective (Mer.of_injective p)
  dsimp only
  rw [Matrix.map_mul, h.map_tauBack hij, h.map_tau hij, Matrix.smul_mul, Matrix.mul_assoc,
    MIso.val_inv_mul, MIso.inv_val,
    Matrix.map_smulₛₗ _ (Mer.of p) _ (fun _ => map_mul _ _ _),
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma tau_mul_tauBack (hij : i ≤ j) :
    X.tau i j * X.tauBack a i j = AInf.xiProd p i j ^ a • 1 := by
  apply Matrix.map_injective (Mer.of_injective p)
  dsimp only
  rw [Matrix.map_mul, h.map_tauBack hij, h.map_tau hij, Matrix.mul_smul, Matrix.mul_assoc,
    MIso.val_inv_mul, MIso.inv_val,
    Matrix.map_smulₛₗ _ (Mer.of p) _ (fun _ => map_mul _ _ _),
    Matrix.map_one _ (map_zero _) (map_one _)]

end DRWeights
end Backwards
end MatRep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
