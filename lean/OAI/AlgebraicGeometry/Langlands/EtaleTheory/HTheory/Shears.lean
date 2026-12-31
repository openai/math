module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shared
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws
public import OAI.NumberTheory.Langlands.AG.QC.BShort

/-!
# Flag geometry and Chern splitting inputs
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

open QIdeal QC

variable {K R : Type} [Field K] [Field R]

/-- Short exact (bundles). -/
def Triplet {X : Space ℤ} (U V W : QC X) : Prop :=
  ∃ (i : U ⟶ V) (p : V ⟶ W), BShort i p

lemma Triplet.pull {X Y : Space ℤ} {U V W : QC X} (h : Triplet U V W) (f : Y ⟶ X) :
    Triplet ((QC.pull f).obj U) ((QC.pull f).obj V) ((QC.pull f).obj W) :=
  let ⟨_,_,t⟩ := h
  ⟨_,_,t.pull f⟩

/-- Geometry of short exact sequences. -/
class Shears (K : Type) [Field K] : Prop where
  empty {X : Over (spec K)} {V : QC X.left} (v : V.HasRank 0) :
    IsEmpty (PB X V).left.Pt
  iso {X : Over (spec K)} {U V W : QC X.left}
    (h : Triplet U V W) (u : U.HasRank 0) :
    Nonempty (V ≅ W)
  rotate {X : Over (spec K)} (s : SP X) {U V W L A : QC X.left}
    (h : Triplet U V W) (g : Triplet L U A)
    {m n} (a : A.HasRank m) (w : W.HasRank n) :
    ∃ B : QC X.left, Triplet L V B ∧ Triplet A B W ∧ B.HasRank (m+n)

  extract {X : Over (spec K)} {V : QC X.left}
    {m} (v : V.HasRank (m+1)) :
    ∃ D : QC X.left, D.HasRank (m+1) ∧
      ∃ (L : Line (PB X D).left) (W : QC (PB X D).left),
        Triplet L.sheaf ((QC.pull (pbMap X D).left).obj V) W ∧ W.HasRank m
  restrict {X : Over (spec K)} {L : Line X.left} {V W : QC X.left}
    (h : Triplet L.sheaf V W) :
    ∃ (j : PB X W ⟶ PB X V) (s : Stamp (PB X V).left),
      j ≫ pbMap X V = pbMap X W ∧
      Pic.pull j.left (ProjB.O1 V).cls = (ProjB.O1 W).cls ∧
      s.L.cls = Pic.pull (pbMap X V).left L.cls - (show Pic (PB X V).left from (ProjB.O1 V).cls) ∧
      s.ideal.Defines j.left

/-- Splitting law at sub-lines. -/
def Splits (T : HTheory K R) : Prop :=
  ∀ {X : Over (spec K)}, SP X →
    ∀ {L : Line X.left} {V W : QC X.left}, Triplet L.sheaf V W →
      ∀ {m}, V.HasRank (m+1) → W.HasRank m →
        ∀ d, T.ch X V (m+1) d =
          (d.factorial : R)⁻¹ • (T.H X).pow (T.c X L.cls) d + T.ch X W m d

/-- Additivity in all bundle short exact sequences. -/
def AddsCh (T : HTheory K R) : Prop :=
  ∀ {X : Over (spec K)}, SP X →
    ∀ {U V W : QC X.left}, Triplet U V W →
      ∀ {m n}, U.HasRank m → V.HasRank (m+n) → W.HasRank n →
        ∀ d, T.ch X V (m+n) d = T.ch X U m d + T.ch X W n d

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
