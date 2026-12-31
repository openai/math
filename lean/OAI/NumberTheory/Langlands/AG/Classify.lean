module

public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.BivTuple

/-! # Classifying bundles on a test via smooth spaces -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space QC

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma spec_basis [AffineHomotopyAPI k] (X : Space k) [Good X] :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (f : Spec A ⟶ X), BHomotopy f := by
  obtain ⟨_,f,⟨Y,_,hy,rfl⟩,hf⟩ := affine_perfection_basis p X
  obtain ⟨A,⟨e⟩⟩ := hy.perfection p
  exact ⟨A, (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p),
    _, (BHomotopy.iso e.hom).comp hf⟩

variable [GrassChowAPI k] [FlatAPI k]


variable {n : ℕ} {A : CommAlgCat.{0} k} {ι : Type} [Finite ι]

lemma classify_single (M : QC (Spec A)) (h : M.HasRank n) :
    ∃ (X : Space k) (N : QC X) (α : Op X.toPt) (d : ℤ) (f : Spec A ⟶ X),
      α.Strong d ∧ N.HasRank n ∧ Nonempty ((pull f).obj N ≅ M) := by
  obtain ⟨r,q,hq⟩ := finite_free_quotient h.isBundle.isFinite
  let F := free (pt k) (Fin r)
  exact ⟨Grass F n, _, _, _, Grass.lift (toPt _) F h q hq,
    (grass_smooth (free_hasRank ..) n).strong, Grass.hasRank_Q ..,
    ⟨Grass.liftIso ..⟩⟩


lemma classify_tuple (M : ι → QC (Spec A)) (h : ∀ i, (M i).HasRank n) :
    ∃ (X : Space k) (N : ι → QC X) (α : Op X.toPt) (d : ℤ) (f : Spec A ⟶ X),
      α.Strong d ∧ (∀ i, (N i).HasRank n) ∧ ∀ i, Nonempty ((pull f).obj (N i) ≅ M i) := by
  choose X N α d f ha hn e using fun i => classify_single _ (h i)
  let := Fintype.ofFinite ι
  exact ⟨pi X,fun i => (pull (pi.π X i)).obj (N i),_,_,pi.lift f, .tuple ha,
    fun i => (hn i).pull _, e⟩


/-- After homotopy, any finite tuple of bundles on a test is classified
on an affine space object (perfect affine, not necessarily an affine
vector space) carrying a strong orientation over the point. -/
lemma classify_test [AffineHomotopyAPI k] [Good (pt k)]
    {Y : Space k} [Good Y] (M : ι → QC Y) (h : ∀ i, (M i).HasRank n) :
    ∃ (A B : CommAlgCat.{0} k) (_ : PerfectRing A p) (_ : PerfectRing B p)
      (f : Spec A ⟶ Y) (u : Spec A ⟶ Spec B)
      (N : ι → QC (Spec B)) (α : Op (toPt (Spec B))) (d : ℤ),
      BHomotopy f ∧ α.Strong d ∧ (∀ i, (N i).HasRank n) ∧
        ∀ i, Nonempty ((pull u).obj (N i) ≅ (pull f).obj (M i)) := by
  obtain ⟨A,_,f,hf⟩ := spec_basis p Y
  obtain ⟨X,N,α,d,g,ha,hn,e⟩ := classify_tuple _ (fun i => (h i).pull f)
  have := ha.rep.source
  obtain ⟨B,_,u,β,d',hb⟩ := spec_basis p X
  obtain ⟨W,v,a,s⟩ := obtain_pb u g
  have h' := (hb.base s).bhomotopy.comp hf
  have := h'.rep.source
  obtain ⟨C,_,c,hc⟩ := spec_basis p W
  refine ⟨C,B,‹_›,‹_›,c ≫ a ≫ f,c ≫ v,_,_,_,hc.comp h',
    ha.thenAs hb.toStrong rfl,fun i => (hn i).pull u,?_⟩

  intro i
  obtain ⟨ei⟩ := e i
  change Nonempty ((pull (c ≫ v ≫ u)).obj (N i) ≅ _)
  rw [s.w]
  exact ⟨(pull (c ≫ a)).mapIso ei⟩

end OAI.NumberTheory.Langlands.AG
