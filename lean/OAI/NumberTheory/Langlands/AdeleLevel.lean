module

public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Open stages of the restricted product and S-units

We allow arbitrary `s : Set (Place K)`. Infinite places in `s` have no effect
on `level` (the restricted subring there is the full field).
-/

@[expose] public section

noncomputable section

open Filter Set Topology NumberField

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Idele

/-- open stage of restricted product. -/
def level (s : Set (Place K)) : Subgroup (Idele K) where
  carrier := {x | ∀ v ∉ s, x v ∈ v.ringUnits}
  one_mem' _ _ := one_mem _
  mul_mem' h k v hv := mul_mem (h v hv) (k v hv)
  inv_mem' h v hv := inv_mem (h v hv)

variable {s : Set (Place K)}

theorem mem_level {x : Idele K} : x ∈ level s ↔ ∀ v ∉ s, x v ∈ v.ringUnits :=
  Iff.rfl

theorem level_mono : Monotone (level (K := K)) :=
  fun _ _ h _ hx v hv => hx v (mt (@h v) hv)

theorem isOpen_level (s : Set (Place K)) : IsOpen (level s : Set (Idele K)) :=
  (RestrictedProduct.isOpen_forall_imp_mem Place.isOpen_ringUnits).preimage (equiv K).continuous

theorem isClosed_level (s : Set (Place K)) : IsClosed (level s : Set (Idele K)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_level _)

theorem single_mem_level {v : Place K} (x : v.Compˣ) :
    single v x ∈ level s ↔ (v ∉ s → x ∈ v.ringUnits) := by
  constructor
  · intro h hv
    simpa using h v hv
  · intro h w hw
    rcases eq_or_ne w v with rfl | h'
    · simpa using h hw
    · simp [h']

theorem exists_finset_mem_level (x : Idele K) :
    ∃ s : Finset (Place K), x ∈ level (s : Set (Place K)) := by
  have h : {v | x v ∉ v.ringUnits}.Finite := x.eventually
  exact ⟨h.toFinset, fun v hv => by simpa using hv⟩

end Idele

/-- `S`-units of a number field. -/
def sUnits (s : Set (Place K)) : Subgroup Kˣ :=
  (Idele.level s).comap (Idele.principal K)

theorem sUnits_mono : Monotone (sUnits (K := K)) :=
  fun _ _ h => Subgroup.comap_mono (Idele.level_mono h)

theorem mem_sUnits {s : Set (Place K)} {x : Kˣ} :
    x ∈ sUnits s ↔ Idele.principal K x ∈ Idele.level s :=
  Iff.rfl

namespace IdeleClass

/-- `S`-idele classes as subgroup of all idele classes. -/
def level (s : Set (Place K)) : Subgroup (IdeleClass K) :=
  (Idele.level s).map (mk K)

variable {s : Set (Place K)}

theorem mem_level {x : IdeleClass K} : x ∈ level s ↔ ∃ y ∈ Idele.level s, mk K y = x :=
  Iff.rfl

theorem level_mono : Monotone (level (K := K)) :=
  fun _ _ h => Subgroup.map_mono (Idele.level_mono h)

theorem isOpen_level (s : Set (Place K)) : IsOpen (level s : Set (IdeleClass K)) :=
  (isOpenQuotientMap_mk K).isOpenMap _ (Idele.isOpen_level _)

theorem isClosed_level (s : Set (Place K)) : IsClosed (level s : Set (IdeleClass K)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_level _)

theorem mk_mem_level {x : Idele K} (hx : x ∈ Idele.level s) : mk K x ∈ level s :=
  ⟨_, hx, rfl⟩

theorem single_mem_level {v : Place K} (x : v.Compˣ) (h : v ∉ s → x ∈ v.ringUnits) :
    single v x ∈ level s :=
  mk_mem_level ((Idele.single_mem_level _).mpr h)

theorem exists_finset_mem_level (x : IdeleClass K) :
    ∃ s : Finset (Place K), x ∈ level (s : Set (Place K)) := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  obtain ⟨s, hs⟩ := Idele.exists_finset_mem_level x
  exact ⟨s, mk_mem_level hs⟩

end IdeleClass

end OAI.NumberTheory.Langlands
