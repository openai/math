module

public import OAI.NumberTheory.Langlands.AG.QC.PullComm
public import OAI.NumberTheory.Langlands.AG.QC.PushMate

/-!
# Base-change map, defined by adjunction
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {P X T Y : Space k}
  {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
  (sq : CommSq a b f g) [HasPush b] [HasPush f]

/-- Base-change map in a commutative square. -/
def pullPushMap (M : QC X) :
    (pull g).obj ((push f).obj M) ⟶ (push b).obj ((pull a).obj M) :=
  pushHomEquiv b _ _ ((pullComm sq _).inv ≫ (pull a).map (pushCounit f M))

@[reassoc] lemma pullPushMap_counit (M : QC X) :
    (pull b).map (pullPushMap sq M) ≫ pushCounit b ((pull a).obj M) =
      (pullComm sq _).inv ≫ (pull a).map (pushCounit f M) :=
  pushHomEquiv_counit _

@[reassoc] lemma pullPushMap_naturality {M N : QC X} (u : M ⟶ N) :
    (pull g).map ((push f).map u) ≫ pullPushMap sq N =
      pullPushMap sq M ≫ (push b).map ((pull a).map u) := by
  apply push_ext
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    pullPushMap_counit, pushCounit_naturality, pullPushMap_counit_assoc,
    pullComm_inv_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
    pushCounit_naturality]

/-- Natural base-change map. -/
def pullPushNat : push f ⋙ pull g ⟶ pull a ⋙ push b where
  app := pullPushMap sq
  naturality _ _ := pullPushMap_naturality sq

lemma pullPushNat_app (M : QC X) : (pullPushNat sq).app M = pullPushMap sq M := rfl

lemma pushSecEquiv_pullPushMap (M : QC X) (s : ((push f).obj M).Sec) :
    pushSecEquiv b ((pull a).obj M) ((s.pull g).map (pullPushMap sq M)) =
      (pushSecEquiv f M s).pull a := by
  rw [pushSecEquiv_apply, Sec.pull_map, ← Sec.map_comp, pullPushMap_counit,
    Sec.map_comp, Sec.map_pullComm_inv, pushSecEquiv_apply, Sec.pull_map]

end QC
end OAI.NumberTheory.Langlands.AG
