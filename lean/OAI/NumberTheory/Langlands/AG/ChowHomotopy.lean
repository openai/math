module

public import OAI.NumberTheory.Langlands.AG.TestBasis
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Bases of tests in Chow theory
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k]

instance [ChowBM k] [BMLaws (Space k)] [CycleAPI k] : GradeLaw (Space k) where
  split X _ := CycleAPI.split X

section Model
variable [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X Y : Space k} {f : X ⟶ Y}

lemma PerfectEquiv.homotopy_rep (hf : PerfectEquiv p f) (hr : BRep f) :
    (ChowModelAPI.perfect_equiv hf hr).op.Homotopy 0 := by
  obtain ⟨_,a,b,s⟩ := obtain_pb f f
  obtain ⟨d,e₁,e₂⟩ := s.exists_lift (𝟙 X) (𝟙 X) rfl
  have hd : PerfectEquiv p d :=
    PerfectEquiv.of_comp_right (by rw [e₂]; exact .of_isIso _ _) (hf.base s)
  exact BEquiv.homotopy_of_diagonal _ s
    (ChowModelAPI.perfect_equiv hd ((hr.base s).of_section e₂)) e₁ e₂

lemma PerfectEquiv.homotopy [Zariski X] [Zariski Y] (hf : PerfectEquiv p f) :
    hf.bequiv.op.Homotopy 0 :=
  hf.homotopy_rep hf.bequiv.proper.rep

lemma BHomotopy.of_perfectSquare {X' Y' : Space k} {f' : X' ⟶ Y'}
    {u : X' ⟶ X} {v : Y' ⟶ Y}
    (hf : BHomotopy f) (hu : PerfectEquiv p u) (hv : PerfectEquiv p v)
    (ru : BRep u) (rv : BRep v)
    (e : u ≫ f = f' ≫ v) : BHomotopy f' := by
  obtain ⟨Z,a,b,s⟩ := obtain_pb f v
  obtain ⟨w,ea,eb⟩ := s.exists_lift u f' e
  have hw : PerfectEquiv p w :=
    PerfectEquiv.of_comp_right (by rw [ea]; exact hu) (hv.base s.flip)
  have rw' : BRep w := (rv.base s.flip).of_comp (ea.symm ▸ ru)
  exact eb ▸ (hw.homotopy_rep rw').bhomotopy.comp (hf.base s)

variable (k p)

/-- Perfections of quasi-projectives form a test basis. -/
lemma perfection_basis :
    TestBasis (fun X => ∃ (Y : Space k) (_ : QP Y), X = Y.perfection p) := by
  intro X _
  obtain ⟨Y,_,m,hm⟩ := good_model p X
  exact ⟨_,m,⟨Y,inferInstance,rfl⟩,(hm.homotopy_rep (.of_good _)).bhomotopy⟩

end Model

variable (k) [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Affine bundle homotopy API. Vector bundles, Jouanolou trick
and detection on perfected affine tests. -/
class AffineHomotopyAPI : Prop where
  total_homotopy {X : Space k} {E : QC X} {r : ℕ} (he : E.HasRank r) :
    (flatOp E.totalProj).Homotopy (-r)
  homotopy_totalMap {X : Space k} {E F : QC X} {m n : ℕ}
      (he : E.HasRank m) (hf : F.HasRank n) (q : E ⟶ F)
      (hq : ∀ ⦃R⦄ (x : X R), Function.Surjective (q.app x)) :
    (flatOp (QC.totalMap q)).Homotopy (-((m-n : ℕ) : ℤ))
  affine_cover (X : Space k) [QP X] :
    ∃ (Y : Space k) (f : Y ⟶ X) (d : ℕ), QP Y ∧ IsAffine Y ∧
      BSmooth f d ∧ (flatOp f).Homotopy (-d)
  affine_perfection_basis (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] :
    TestBasis (fun X => ∃ (Y : Space k) (_ : QP Y), IsAffine Y ∧ X = Y.perfection p)

export AffineHomotopyAPI (total_homotopy homotopy_totalMap affine_perfection_basis)

end OAI.NumberTheory.Langlands.AG
