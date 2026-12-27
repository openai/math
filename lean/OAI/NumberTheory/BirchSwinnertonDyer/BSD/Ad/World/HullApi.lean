module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Many
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Bridge

/-! Reading hull operations. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open Dance Sky

variable {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

theorem perm_mem_readHull (e : X ≃ Y) {x : S.Sky X} (hx : x ∈ S.readHull X) :
    e ◂ₛ x ∈ S.readHull Y := by
  refine (preserves_perm e).mapsTo_hull (isometry_perm e) ?_ hx
  rintro _ ⟨A,f,rfl⟩
  exact ⟨_, _, S.read_pre f e.symm zero_le_one⟩

theorem perm_mem_readHull_iff (e : X ≃ Y) (x : S.Sky X) :
    e ◂ₛ x ∈ S.readHull Y ↔ x ∈ S.readHull X :=
  ⟨fun h => by simpa using perm_mem_readHull e.symm h, perm_mem_readHull e⟩

theorem ten_mem_readHull {x : S.Sky X} {y : S.Sky Y}
    (hx : x ∈ S.readHull X) (hy : y ∈ S.readHull Y) :
    x ⊗ₛ y ∈ S.readHull (X × Y) := by
  refine preserves_ten.mapsTo_hull isTensor ?_ hx hy
  rintro _ ⟨A,f,rfl⟩ _ ⟨B,g,rfl⟩
  exact ⟨_, _, S.read_prod f g zero_le_one⟩

theorem beacon_zero_mem_readHull : S.beacon X 0 ∈ S.readHull X := by
  rw [← S.read_const () zero_le_one]
  exact S.read_mem_hull _

theorem beacon_one_mem_readHull : S.beacon X 1 ∈ S.readHull X := by
  rw [← S.read_id zero_le_one]
  exact S.read_mem_hull _

theorem multi_mem_readHull {I : Type} [f : Finite I] {X : I → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {x : ∀ i, S.Sky (X i)} (hx : ∀ i, x i ∈ S.readHull (X i)) :
    multi x ∈ S.readHull (∀ i, X i) := by
  induction I, f using finite_split with
  | empty =>
    rw [Subsingleton.elim (multi x) (S.beacon _ 0)]
    exact beacon_zero_mem_readHull
  | single =>
    rw [← perm_mem_readHull_iff (Equiv.piUnique X), multi_unique]
    exact hx _
  | split I J K e hj hk =>
    rw [← perm_mem_readHull_iff (piSplit X e), multi_split]
    exact ten_mem_readHull (hj (fun _ => hx _)) (hk (fun _ => hx _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
