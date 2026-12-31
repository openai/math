module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Subspace
import OAI.NumberTheory.Langlands.RawPP.Height.HeightZeros

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-- Joint constant space: predicates of zero height simultaneously. -/
def const (S : Space) (H : Set S.Gauge) : S.Subspace where
  mem p := ∀ h ∈ H, h p = 0
  bot := by simp
  top := by simp
  sup hp hq h hh := by exact h.zeros.sup (hp h hh) (hq h hh)
  inf hp hq h hh := by exact h.zeros.inf (hp h hh) (hq h hh)
  map f _ hp h hh := by exact h.zeros.map f (hp h hh)
  pre f _ hp h hh := by exact h.zeros.pre f (hp h hh)
  closed a := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro h
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have : 0 < h p := pos_iff_ne_zero.mpr hp
    exact Filter.mem_of_superset (h.lsc a p 0 this) (fun _ h => ne_of_gt h)
  smul g a p hp h hh := by simpa using hp h hh

theorem const_mem (S : Space) (H : Set S.Gauge) {a} (p : S.pred a) :
    (S.const H).mem p ↔ ∀ h ∈ H, h p = 0 := .rfl

theorem const_zero {S : Space} {H : Set S.Gauge} {h} (hh : h ∈ H) {a}
    (p : (S.const H).space.pred a) : h ((S.const H).emb p) = 0 :=
  (S.const H).emb_mem p h hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
