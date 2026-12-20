module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Reindexing penalties
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

variable {L M ι κ : Type*}

namespace Pens
variable (p : Pens ι L)

lemma map_reindex (f : L → M) (g : κ → ι) :
    (p.reindex g).map f = (p.map f).reindex g := rfl

lemma scale_reindex (c : ℝ) (g : κ → ι) :
    (p.reindex g).scale c = (p.scale c).reindex g := rfl

end Pens

namespace Deg

variable [Fintype ι] [Fintype κ] (D : Deg L ℝ) (p : Pens ι L) [ValLat L]

@[simp] lemma penalize_reindex_equiv (e : κ ≃ ι) :
    D.penalize (p.reindex e) = D.penalize p := by
  simp [penalize]

@[simp] lemma pObj_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.pObj (p.reindex e) t = D.pObj p t := by
  ext
  simp [pObj]

@[simp] lemma POpt_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.POpt (p.reindex e) t = D.POpt p t := by
  ext
  simp [POpt]

variable [Nonempty L]

@[simp] lemma PHi_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.PHi (p.reindex e) t = D.PHi p t := by
  simp [PHi]

@[simp] lemma PLo_reindex_equiv (e : κ ≃ ι) (t : ℝ) :
    D.PLo (p.reindex e) t = D.PLo p t := by
  simp [PLo]

end Deg
end OAI.NumberTheory.BSD.RADCOM
