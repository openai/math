module

public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Reach
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Motif of the diagonal cloud

Stand-alone structure: a signature for generating through matrices
on given wires, and shape and action of these matrices. A 'voice' plays
it within a cloud.

Starting with any sufficiently rich voice, we can canonically build a
cloud on the spooled wires with through matrices fractions of spooled words,
embedding into any other (spooled) voice. This gives the central vertical
diagonal actor and allows infinite expansion of each of its words as
well as comparisons to FFV.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac

variable {K : Ac.{0}} [Tensor K] (σ : SpoolData K) (S : Store.{0})

/-- Signature; no laws required. -/
structure Motif (_σ : SpoolData K) (S : Store.{0}) where
  Word : K → K → Type
  cost {X Y} : Word X Y → ℝ → ℝ
  map {X Y : K} : Mor X Y → Word X Y
  seq {X Y Z} : Word X Y → Word Y Z → Word X Z
  add {X Y} : Word X Y → Word X Y → Word X Y
  wr {X Y} : Word X Y → (Z : K) → Word (X ⊗ₒ Z) (Y ⊗ₒ Z)
  move {X Y} : S.Move → Word X Y → Word X Y

variable {σ S}

namespace Motif

variable (M : Motif σ S)

instance (X Y : K) : Nonempty (M.Word X Y) := ⟨M.map 0⟩

/-- A realization in a cloud. Equivariance treated separately. -/
structure Voice (B : Cloud) (F : TFun K B.N) where
  play {X Y : K} : M.Word X Y → B.W.Mat (F X) (F Y)
  mass (X) : B.W.rank (F X) = σ.mass X
  cost {X Y} (f : M.Word X Y) (d : ℝ) : B.W.crk d (play f) = M.cost f d
  map {X Y} (f : Mor X Y) : play (M.map f) = B.W.wire.map (F.map f)
  seq {X Y Z} (f : M.Word X Y) (g : M.Word Y Z) :
    play (M.seq f g) = play f ≫ₐ play g
  add {X Y} (f g : M.Word X Y) : play (M.add f g) = play f + play g
  wr {X Y} (f : M.Word X Y) (Z : K) :
    play (M.wr f Z) =
      B.W.wire.map (F.mul X Z).inv ≫ₐ
        B.R.active.wr (play f) (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom

namespace Voice
variable {M} {B : Cloud} {F : TFun K B.N} (v : M.Voice B F)
variable {X Y : K}

def Move (m : S.Move) (n : B.S.Move) : Prop :=
  ∀ ⦃X Y⦄ (f : M.Word X Y), v.play (M.move m f) = B.R.stored.move n (v.play f)

def Plays (f : B.W.Mat (F X) (F Y)) : Prop := ∃ w, v.play w = f

/-- Available cuts, for testing richness. -/
def Image {d : ℝ} (p : Sb (B.W.eval d (F X))) : Prop :=
  ∃ (Z : K) (f : M.Word Z X), (B.W.coeff (v.play f) d).range = p

structure Strong : Prop where
  split {X Y : K} (f : M.Word X Y) :
    ∃ (Z : K) (b : M.Word X Z) (e : M.Word Z X), σ.mass Z ≤ σ.mass Y ∧
      v.play e ≫ₐ v.play b = aid _ ∧ v.play b ≫ₐ v.play e ≫ₐ v.play f = v.play f
  period {X Y : K} (f : M.Word X Y) (d : ℝ) (hd : 0 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : M.Word Y Y), ∃ q,
      B.W.Delay (v.play p) d ∧ σ.mass Y - ε ≤ B.W.crk (d+1) (v.play p) ∧
      B.W.Delay q d ∧ v.play f ≫ₐ v.play p = q ≫ₐ v.play f
  sub (X Y : K) (d : ℕ → ℝ) (s : ∀ i, Sb (B.W.eval (d i) (F X)))
      (n : ℕ) (h : ∀ i, v.Image (s i)) :
    ∃ f : M.Word X Y, ∀ i < n, ∀ t,
      (len B.C).profile ((B.W.coeff (v.play f) (d i)).push (s i)).obj t =
        min ((len B.C).profile (s i).obj t) (B.W.rank (F Y))
  quot (X Y : K) (d : ℕ → ℝ) (s : ∀ i, Sb (B.W.eval (d i) (F Y)))
      (n : ℕ) (h : ∀ i, v.Image (s i)) :
    ∃ f : M.Word X Y, ∀ i < n, ∀ t,
      (len B.C).profile (B.W.coeff (v.play f) (d i) ≫ₐ (s i).proj).range.obj t =
        min ((len B.C).profile (s i).quot t) (B.W.rank (F X))

end Voice
end Motif
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
