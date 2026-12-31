module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Renew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Cook
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Cooked.RecipeGood
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.Unit
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Brunch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-! Era payout, assuming supplier of wet flights. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply Emission Tide UV
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Theme I} {x : Years K T} {m : T.Records} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {F : Face} {σ : Tide.Bay F} {d : Deck U} {vol : Qty → ℝ}
variable {r : Radian x} {n : ℕ} {φ : Flight (x.machine m) n}

private theorem paid {r : Radian x} (h : r.Cooked U m σ vol) :
    UAsync (m.station U F) (r.recipe U m) σ.Wide := by
  intro w _ _ _ _ _ _ _ _ _ high _ _ path z
  rcases Revenue.unit_cases z with rfl | rfl
  · rw [show (⊥ : Set Unit) = ∅ from rfl, Radian.recipe_empty, Radian.recipe_empty,
      Mor.push_top]
    exact IsoA.hom_epic _ |>.range
  · rw [Radian.recipe_univ, Radian.recipe_univ]
    refine path.push _ ?_
    rintro a b sa sb i ⟨g,eq,_⟩
    rw [← eq]
    exact (h.flavor high).iso sa sb g (by rw [eq]; exact IsoA.hom_isIso _)

structure Hydrated (r : Radian x) (U : UFrame I) (m : T.Records) (F : Face) : Prop where
  checks : (r.t.office F r.a m).Checks (r.t.decree U F r.a m)
  rain : Abundance U (dry (m.station U F) (x.viewer m)) (fun y _ _ φ => Alight r U F y φ)

theorem poseSale [Bonanza] [OpenWater] [HarborCore]
    (a : Primed U p s F m) (b : σ.Sound) (ok : r.OK U m p σ (F.light s))
    (supplier : ∀ {d}, r.t.Funds U F r.a m p s d → Hydrated r U m F) :
    ReadyPose r U m σ := by
  obtain ⟨_,age⟩ := a.age
  have g := XP.Torches.funds_narrow r.t age ok.lit ok.joins
  obtain ⟨checks,rain⟩ := supplier g
  obtain ⟨vol,c,_⟩ := a.calories
  have salad := era_salad a c
  have cooks := ok.cook a b c salad
  have good := cooks.good c
  have fresh : Tide.Live (m.station U F) (r.recipe U m) σ.Wide :=
    ⟨_,good,fun _ => continuousOn_const⟩
  have wet : Soaked r U m F vol := ⟨checks,salad,c,rain⟩
  have bids := wet.bids g (fun _ => ok.live b) good (age.scenery.final age.decks)
  have keeps := (Bonanza.single a b fresh).lasts
    (Tide.Switch.mono (paid cooks) (fun _ => id) (fun _ => trivial) (fun _ _ => id)) bids
  exact ⟨⟨_,cooks⟩,good,fresh,keeps,paid cooks⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
