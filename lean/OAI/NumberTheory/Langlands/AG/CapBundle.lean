module

public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.WPerfBundle
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul

/-!
# Cap action formulas
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open WK

variable (k : Type) [Field k]

class CapBundleAPI : Prop where
  cap_bundle {X : Space k} [FTSep X] (E : Bund X)
    {s : Set X.Pt} {M : QC X} (hm : M.CohOn s) :
    cap Set.inter_subset_right (bundle E) (G.cl s M) = G.cl s (M.tensor E.obj)
  cap_kosz {X : Space k} [FTSep X] (L : QC.Line X) (a : L.sheaf.Sec)
    {s t u : Set X.Pt} (ha : a.zeroSet ⊆ s) (h : s ∩ t ⊆ u)
    {M N : QC X} (hm : M.CohOn t)
    {b : M.tensor L.sheaf ⟶ N} (he : SEPair (a.right M) b) :
    N.CohOn u ∧ cap h (kosz L a ha) (G.cl t M) = G.cl u N
  cap_kosz_unit {X : Space k} [FTSep X] (L : QC.Line X) (a : L.sheaf.Sec)
    {s : Set X.Pt} (ha : a.zeroSet ⊆ s)
    {N : QC X} {b : L.sheaf ⟶ N} (he : SEPair a.hom b) :
    N.CohOn s ∧ gclass (kosz L a ha) = G.cl s N

/-- Koszul tensor and transport laws. -/
class KoszAPI : Prop where
  bundle_tensor {X : Space k} (E F : Bund X) :
    bundle (E.tensor F) = WK.mul Set.inter_subset_left (bundle E) (bundle F)
  kosz_iso {X : Space k} (L M : QC.Line X) (a : L.sheaf.Sec) (b : M.sheaf.Sec)
    (e : L.sheaf ≅ M.sheaf) (h : a.map e.hom = b)
    {s : Set X.Pt} (ha : a.zeroSet ⊆ s) (hb : b.zeroSet ⊆ s) :
    kosz L a ha = kosz M b hb
  kosz_tensor {X : Space k} (L M : QC.Line X) (a : L.sheaf.Sec) (b : M.sheaf.Sec)
    {s : Set X.Pt} (ha : a.zeroSet ⊆ s) (hb : b.zeroSet ⊆ s)
    (h : (a.tensor b).zeroSet ⊆ s) :
    kosz (L.mul M) (a.tensor b) h = kosz L a ha +
      WK.mul Set.inter_subset_right (bundle L.bund) (kosz M b hb)

end OAI.NumberTheory.Langlands.AG
