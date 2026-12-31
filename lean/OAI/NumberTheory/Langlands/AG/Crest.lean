module

import OAI.NumberTheory.Langlands.AG.QC.QCLocus

import OAI.NumberTheory.Langlands.AG.Projective

public import OAI.NumberTheory.Langlands.AG.Pennon.API
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.Op.ProjLaw.ProjEquiv
import OAI.NumberTheory.Langlands.AG.StrongIso
import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.AG.Ample

/-!
# Strong projective law for perfect sublines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable [ChowBM k] [Biv (Space k)] [Orientation k]

def Crest (f : Y ⟶ X) (ξ : AG.A Y) (m : ℕ) : Prop :=
  PQPProper f ∧ ∃ o : Op f, o.Strong (-(m : ℤ)) ∧ o.ProjLaw ξ (m+1)

omit [Orientation k] in
lemma Crest.base [ChartedAPI k] {Z W : Space k} {f : Y ⟶ X} {ξ : AG.A Y} {m : ℕ}
    (h : Crest f ξ m) {u : W ⟶ Y} {g : W ⟶ Z} {i : Z ⟶ X} (s : IsPullback u g f i) :
    Crest g (AG.A.pull u ξ) m :=
  let ⟨p,_,t,q⟩ := h
  ⟨p.base s,_,t.base s,q.base s⟩

namespace Pennon
variable [ChernAPI k] [FlatAPI k] [ProjChowAPI k] [Grass.API] [AmpleAPI]

private lemma pennant (b : Bund X) {m : ℕ} (r : b.obj.HasRank (m+1)) :
    ProjMap (π b.obj) ∧ ∃ o : Op (π b.obj), o.Strong (-(m : ℤ)) ∧
      o.ProjLaw (c1 (flag b.obj).dual) (m+1) := by
  have d : (QC.dual b).HasRank (m+1) := r.dual
  refine ⟨?_,(flatOp _).thenAs (BEquiv.iso _).op (toProj_π b),?_,?_⟩
  · exact (Grass.projMap d.isBundle.isFinite 1).base
      (show IsPullback (toProj b) _ _ (𝟙 _) from .of_horiz_isIso ⟨rfl⟩)
  · rw [← add_zero (-_)]
    apply Op.Strong.thenAs _ (BEquiv.strong_iso _)
    apply BSmooth.strong
    simpa using grass_smooth d 1
  · let L : QC.Line (ProjB (QC.dual b)) := ⟨_,Grass.hasRank_Q ..⟩
    rw [← c1_iso (L := L.pull (toProj b)) (toProjIso b),c1_pull]
    exact (projLaw d).comp_equiv (BEquiv.iso _) _

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [ChartedAPI k] [ChowModelAPI k] [Zariski X] [PerfectLocal p X]

lemma crest {M : QC X} {m : ℕ} (r : M.HasRank (m+1)) :
    Crest (perfection.proj p _ ≫ π M) (AG.A.pull (perfection.proj p _) (c1 (flag M).dual)) m := by
  obtain ⟨h,o,s,t⟩ := pennant ⟨_,r.isBundle⟩ r
  have : IsPerfect p X := PerfectLocal.isPerfect p
  have := Pennon.zariski r.isBundle
  have e := ChowModelAPI.proj_equiv p (Pennon M)
  have st := s.thenAs ((PerfectEquiv.proj p _).homotopy_rep e.proper.rep).toStrong rfl
  rw [add_zero] at st
  exact ⟨(h.pqpProper p).comp (.of_isIso (perfection.proj p _)),_,st,t.comp_equiv e rfl⟩

end OAI.NumberTheory.Langlands.AG.Pennon
