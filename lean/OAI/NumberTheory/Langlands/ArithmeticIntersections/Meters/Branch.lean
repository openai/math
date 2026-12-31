module

public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Induced embeddings on sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

def branchEmb (T : PlaceTower) {p F n} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p) :
    F →+* Cp p :=
  ((algebraMap (QpBar p) (Cp p)).comp (T.emb p n v).toRingHom).comp (GField.incl h)

lemma path_branchEmb (T : PlaceTower) {p F n} (h : F ≤ T.K n) (q : T.Path p) (x : F) :
    algebraMap (QpBar p) (Cp p) (q.emb (F.emb x)) = branchEmb T h (q.place n) x := by
  rw [← GField.emb_incl h x, q.emb_emb]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
