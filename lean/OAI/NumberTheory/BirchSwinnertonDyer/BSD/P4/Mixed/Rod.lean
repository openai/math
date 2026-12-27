module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Unary sequences, suite and lifting requests

Sequences are on common-cutoff words, with integral maps equivariant
over ℚ. 'Serial' for sequences of letters means all of one sign.
Sums of letters of one sign can themselves be taken as letters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed
open P2 Log
open scoped _root_.Matrix

structure Rod (a b c : UW) where
  i : a.coeff ⟶ b.coeff
  p : b.coeff ⟶ c.coeff
  split : Nonempty (Matrix.Splitting i.matrix p.matrix)

abbrev Stem (A B C : Letter) := Rod (twig A) (twig B) (twig C)

variable {a b c : UW}

namespace Rod

variable (s : Rod a b c)

lemma zero : s.i ≫ s.p = 0 :=
  Coeff.hom_ext s.split.some.zero

def times (d : UW) : Rod (a*d) (b*d) (c*d) where
  i := s.i.tensor (𝟙 d.coeff)
  p := s.p.tensor (𝟙 d.coeff)
  split := s.split.map fun e => e.kroneckerOne d.ι

def dualMap (f : a.coeff ⟶ b.coeff) : b.dual.coeff ⟶ a.dual.coeff :=
  ⟨f.matrixᵀ, fun p g => by
    simp only [WW.coeff_act_dual, Matrix.castInt_transpose,
      ← Matrix.transpose_mul, f.act]⟩

def dual : Rod c.dual b.dual a.dual :=
  ⟨dualMap s.p,dualMap s.i,s.split.map fun e => e.transpose⟩

/-- Clean sufficient weight condition for automatic exactness at tests. -/
def Good (_ : Rod a b c) : Prop :=
  ∃ lo hi, b.coeff.DRWeights lo hi ∧
    (c.coeff.DRWeights lo lo ∨ a.coeff.DRWeights hi hi)

lemma Good.dual {s : Rod a b c} (h : s.Good) : s.dual.Good := by
  obtain ⟨l,u,b,t⟩ := h
  rw [Good, WW.coeff_dual, WW.coeff_dual, WW.coeff_dual]
  exact ⟨_, _, b.dual, t.symm.imp (·.dual) (·.dual)⟩

abbrev back {A B C : Letter} (s : Stem A B C) : Stem C.dual B.dual A.dual := s.dual

def Serial {A B C : Letter} (_ : Stem A B C) : Prop :=
  A.neg = B.neg ∧ B.neg = C.neg

variable {A B C : Primary} {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}

/-- Designated sequence. -/
def design (A B C : Primary) {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    (d : Coeff.Designated i p) :
    Stem (.plus A) (.plus B) (.plus C) :=
  ⟨i,p,d.split⟩

lemma good_design (d : Coeff.Designated i p) : (design A B C d).Good := by
  rcases d.cases with h|⟨h,_,g,_⟩
  · exact ⟨_,_,B.height_spec,.inl h⟩
  · exact ⟨_,_,(show B.Low from g).drWeights,.inr h⟩

end Rod

namespace Test

variable {R : Realization} [R.World] (u : Test R)

def In (a : UW) {X} (x : X ⟶ u.reel a.ι) : Prop :=
  imageSubobject x ≤ u.V a

/-- Exact on V: naturality and lattice splitting are automatic, so only
the kernel and image conditions require checking. -/
structure Fits (s : Rod a b c) : Prop where
  kernel : u.V b ⊓ kernelSubobject (u.mat s.p.matrix) ≤ (u.V a).push (u.mat s.i.matrix)
  surj : (u.V b).push (u.mat s.p.matrix) = u.V c

/-- Split on V. -/
def Opens (s : Rod a b c) (h : u.reel c.ι ⟶ u.reel b.ι) : Prop :=
  ∀ {X} (x : X ⟶ u.reel c.ι), u.In c x →
    u.In b (x ≫ h) ∧ (x ≫ h) ≫ u.mat s.p.matrix = x

end Test

namespace Rod

variable (s : Rod a b c) (R : Realization) [R.World]

def Suite : Request := fun _ r =>
  ∃ (x : Tape R r a) (y : Tape R r b) (z : Tape R r c),
    x.Plays y s.i.matrix ∧ y.Plays z s.p.matrix

def Fit : Request :=
  fun _ r => ∀ i p n, (r.test R i p n).Fits s

def Lift : Request := fun _ r =>
  ∃ h : r.path R c.ι b.ι, r.Tidy h ∧
    ∀ i p n, (r.test R i p n).Opens s ((R.eye p n).map (h i))

end BSD.P4.Mixed.Rod

end OAI.NumberTheory.BirchSwinnertonDyer
