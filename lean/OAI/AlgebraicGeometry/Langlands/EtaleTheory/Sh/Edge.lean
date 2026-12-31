module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit

/-! # Edge isomorphisms at split points -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory Function Site

variable {S : Site} {X Y : Spc}

lemma split_edge_at (A : Sh S X) (f : X ⟶ Y) (q : S.Pt Y) (h : q.Split) (i) :
    Bijective (fun x => (A.edge f i x).val q) :=
  ((A.preImage f i).split_η q h).comp (A.toPre_bijective f i)

lemma split_edge (A : Sh S X) (f : X ⟶ Y) (q : S.Pt Y) (h : q.Split) (i) :
    Bijective (A.edge f i) :=
  (((A.image f i).split_eval q h).of_comp_iff' _).mp (A.split_edge_at f q h i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
