module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.AtlasMore
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Primary-world local rules in a fleet
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open _root_.CategoryTheory CategoryTheory

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}

theorem tests_map_push {X Y : CountCat σ} (f : X ⟶ Y) [Mono f] :
    (tests A X).Maps (tests A Y) (A.gen.push f) where
  costLe h := ⟨h.1,(A.ht_push_le f _).trans h.2⟩
  span h v hv D hD := by
    rw [A.red_push_mono v hD,A.red_push_mono v hD,A.red_push_mono v hD]
    exact (Subobject.push_mono _ (h v hv D hD)).trans_eq (Subobject.push_sup ..)
  le h v hv D hD hle := by
    rw [A.red_push_mono v hD,A.red_push_mono v hD]
    exact Subobject.push_mono _ (h v hv D hD hle)

theorem Fleet.local (S : Fleet A t) (c) (hc : cap F c = 1) :
    S.world.Local t.r c where
  costLe_fmap _ x := ⟨le_rfl,(A.ht_fmap x).trans_le zero_le⟩
  costLe_inf hx hy := ⟨add_nonneg hx.1 hy.1,
    (le_self_add.trans (A.ht_submod ..)).trans
      ((add_le_add hx.2 hy.2).trans_eq (ENNReal.ofReal_add hx.1 hy.1).symm)⟩
  le_of_le h v _ _ hD _ := A.red_mono v hD h
  period hu := S.period c hc hu.le
  push f _ := tests_map_push f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
