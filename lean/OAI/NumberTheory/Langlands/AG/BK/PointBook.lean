module

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.BK.Functor
public import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.QCProd
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-! # BK at the rational point -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.BK
open Space

variable {k : Type} [Field k] {n : ℕ}

private lemma free_pt {E : QC (pt k)} (h : E.HasRank n) :
    Nonempty (E ≅ QC.free _ (Fin n)) := by
  let x : pt k (baseAlg k) := ()
  obtain ⟨e⟩ := ZLocal.localRing (h.local_free x)

  exact ⟨(QC.pull (ptIso k).hom).mapIso e⟩

/-- All bundles of the stated rank on the point have the same integer class. -/
lemma cl_pt (E : Bund (pt k)) (h : E.obj.HasRank n) :
    cl E = n • cl (Bund.unit (pt k)) := by
  induction n generalizing E with
  | zero =>
    rw [zero_smul]
    exact zero (fun _ x => (h x).subsingleton)
  | succ n ih =>
    let F : Bund (pt k) := ⟨_,(QC.free_fin_hasRank (pt k) n).isBundle⟩
    let L := Bund.unit (pt k)
    have f : F.obj.HasRank n := QC.free_fin_hasRank ..
    have u : L.obj.HasRank 1 := QC.unit_isLine _
    have r : (F.obj.prod L.obj).HasRank (n+1) := fun _ x => (f x).prod (u x)
    let P : Bund _ := ⟨_,r.isBundle⟩
    have e : cl E = cl P :=
      iso ((free_pt h).some ≪≫ (free_pt r).some.symm)
    rw [e,succ_nsmul, ← ih F f]
    apply seq (f:=QC.inl ..) (g:=QC.snd ..)
    intro A x
    refine ⟨fun _ _ e => congrArg Prod.fst e, fun y => ?_, fun y => ⟨(0,y),rfl⟩⟩
    constructor
    · exact fun h => ⟨y.1, Prod.ext rfl h.symm⟩
    · rintro ⟨_,rfl⟩; rfl

lemma pull_cl_pt (E : Bund (pt k)) (h : E.obj.HasRank n) {X : Space k} :
    pull (toPt X) (cl E) = n • cl (Bund.unit X) := by
  rw [cl_pt E h,map_nsmul,pull_cl]
  rfl

end OAI.NumberTheory.Langlands.AG.BK
