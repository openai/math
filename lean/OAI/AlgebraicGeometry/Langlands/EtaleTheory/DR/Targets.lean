module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Encore
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Inputs for D API

* Zariski cohomology basics (also `Entree`): disjoint.
* Projective spaces are qc separated.
* First Chern class, with killing and projective-space cohomology.
* Geometric resolution of a diagonal with bandwise Mayer–Vietoris.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space HTheory

def Parts : Prop :=
  ∀ {K : Type} [Field K] {ι : Type} [Finite ι] {X : Over (spec K)} {Y : ι → Over (spec K)}
    {f : ∀ i, Y i ⟶ X} (_ : Pieces f) (I : Band) (n : ℕ),
    Function.Bijective (fun x : H I X n => fun i => pull I (f i) n x)

def ProjQC : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ), QcSepScheme (proj K d).left

def First.Support {K : Type} [Field K] (F : First K) : Prop :=
  ∀ ⦃B E : Over (spec K)⦄ (_ : SP B) (_ : SP E) (s : QIdeal.Stamp B.left) (j : E ⟶ B),
    Dense s.ideal.good → s.ideal.Defines j.left → (theory F.chern).Kills j s

def HasFirst : Prop :=
  ∀ (K : Type) [Field K], ∃ F : First K, F.Proj ∧ F.Support

/-- Conditional short exactness on each Hodge tail. -/
def Transfer {K : Type} [Field K] {X Y B E : Over (spec K)}
    (i : X ⟶ Y) (π : B ⟶ Y) (j : E ⟶ B) (p : E ⟶ X) : Prop :=
  ∀ a : ℕ, (∀ n, Function.Surjective (pull (tail a) j n)) →
    ∀ (n : ℕ) (b : H (tail a) B n) (x : H (tail a) X n),
      pull _ j n b = pull _ p n x →
        ∃! y, pull _ π n y = b ∧ pull _ i n y = x

def Resolves : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} {X Y : Over (spec K)}
    {i : X ⟶ Y} {I},
    SP X → SP Y → IsCenter d Y I → I.Defines i.left →
      ∃ ρ : Resolution d i, ρ.I = I ∧ Universal ρ ∧ Transfer i ρ.π ρ.j ρ.p

lemma qc {K : Type} [Field K] {X : Over (spec K)} (h : SP X) :
    QcSepScheme X.left :=
  .of_base h.proper.finiteType.locallyFiniteType.representable
    h.proper.finiteType.quasiCompact h.proper.separated

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
