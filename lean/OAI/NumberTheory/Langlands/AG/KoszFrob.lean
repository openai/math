module

public import OAI.NumberTheory.Langlands.AG.FrobG
public import OAI.NumberTheory.Langlands.AG.KoszE

/-! # Frobenius on line classes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  (p : ℕ) [Fact p.Prime] [ZeroCast k p]
  (L : ELine G) (s : EStamp G)

def EStamp.frobStamp : EStamp G where
  L := s.L.frobPull p
  e := (EQC.frobPull p G).map s.e

set_option backward.isDefEq.respectTransparency.types false in
lemma EStamp.supp_frobStamp : (s.frobStamp p).supp = s.supp := by
  ext y
  cases y
  rename_i A x q
  have h : primeMap (relFrobAlg p A) q = q := by
    ext a
    exact q.isPrime.pow_mem_iff_mem p (Fact.out (p:=p.Prime)).pos
  calc
    _ ↔ point (X.map (relFrobAlg p A) x) q ∈ s.supp := by
      simp only [supp,Set.mem_compl_iff,QIdeal.mem_good]
      rfl
    _ ↔ _ := by rw [point_map, h]

namespace WK

private def overLine (σ : k →+* k) : ELine (G.scalarChange σ) :=
  ⟨(EQC.scalarChange σ).obj L.sheaf,fun _ x => L.isLine x⟩

private def overStamp (σ : k →+* k) : EStamp (G.scalarChange σ) :=
  ⟨overLine s.L σ,(EQC.scalarChange σ).map s.e⟩

lemma frobG_LE :
    frobG p (LE L) = LE (L.frobPull p) := by
  rw [LE,LE,frobG_of]
  apply equal_of_eq
  exact WPerf.pull_line (G.relFrob p) (overLine L _)


lemma frobG_koszE {t} (h : s.supp ⊆ t) :
    frobG p (koszE s h) =
      koszE (s.frobStamp p) ((s.supp_frobStamp p).symm ▸ h) := by
  rw [koszE,koszE,frobG_of]
  apply equal_of_eq
  exact WPerf.pull_koszE (G.relFrob p) (overStamp s _)

lemma frobG_enlarge {t u} (h : t ⊆ u) (x : WK t G.steps) :
    frobG p (enlarge h x) = enlarge h (frobG p x) := by
  induction x using WK.inductionOn <;> simp [*]

end WK
end OAI.NumberTheory.Langlands.AG
