module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.SlotMap

/-!
# Local evaluation of rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter CategoryTheory

namespace Count

open CountCat

variable {σ : Scale}

/-- Evaluation into a slot whose ceiling clears the pole. -/
def evalSlot (c : Coords σ) (F : Level) (p : Pole) (v : Place F) (h d : ℝ) :
    room c F p ⟶ slot c F v h d :=
  CountCat.byRule fun I u t =>
    ∃ x, BB σ F p x ∧ roomRead c F p I x = u ∧
      slotRead c F v h d I (localLists F v x) = t

variable {c c' : Coords σ} {F : Level} {v : Place F} {p q : Pole} {h d h' d' : ℝ}
variable {I : Index} {x : Lists I c}

theorem evalSlot_read (hp : p.Valid F) (hv : p.down F v ≤ h) (hx : BB σ F p x) :
    app I (evalSlot c F p v h d) (roomRead c F p I x) =
      slotRead c F v h d I (localLists F v x) := by
  unfold evalSlot
  refine GoodRule.spec ?_ ⟨x,hx,rfl,rfl⟩
  constructor
  · intro I u
    obtain ⟨x,hx,rfl⟩ := roomRead_surj hp u
    exact ⟨_,x,hx,rfl,rfl⟩
  · rintro I _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,e,rfl⟩
    rw [slotRead_eq ((hx.loc v).mono hv) ((hy.loc v).mono hv), ← localLists_sub]
    apply Near.of_cost
    exact le_antisymm ((cost_map_le σ (x-y) (fun _ z i => localize F v (z i))).trans
      ((roomRead_eq hp hx hy).mp e.symm).le) zero_le
  · rintro I _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨x+y,hx.add hy,roomRead_add hp hx hy,
      by rw [localLists_add, slotRead_add ((hx.loc v).mono hv) ((hy.loc v).mono hv)]⟩
  · rintro I J _ _ f ⟨x,hx,rfl,rfl⟩
    rw [reindex_roomRead hp hx, reindex_slotRead ((hx.loc v).mono hv)]
    exact ⟨_,hx.reindex f,rfl,rfl⟩

theorem evalSlot_comp (hp : p.Valid F) (hv : p.down F v ≤ h)
    (hc : h ≤ h') (hk : h-d ≤ h'-d') :
    evalSlot c F p v h d ≫ slotComp c F v h d h' d' = evalSlot c F p v h' d' := by
  apply room_ext hp
  intro I x hx
  rw [app_comp, evalSlot_read hp hv hx, slotComp_read hc hk ((hx.loc v).mono hv),
    evalSlot_read hp (hv.trans hc) hx]

theorem roomMap_evalSlot (hp : p.Valid F) (hq : q.Valid F)
    (hpv : p.down F v ≤ h) (hqv : q.down F v ≤ h')
    {M : Mat c c'} (hM : MatBound σ F (q-p) M)
    (hv : Safe σ h d h' d' (localMat F v M)) :
    roomMap c c' F p q M ≫ evalSlot c' F q v h' d' =
      evalSlot c F p v h d ≫ slotMap c c' F v h d h' d' (localMat F v M) := by
  apply room_ext hp
  intro I x hx
  rw [app_comp, app_comp, roomMap_read hp hq hM hx, evalSlot_read hq hqv (hM.run hx),
    evalSlot_read hp hpv hx, slotMap_read hv ((hx.loc v).mono hpv),
    slotRead_eq (((hM.run hx).loc v).mono hqv) (hv.run ((hx.loc v).mono hpv))]
  apply Near.zero.congr
  filter_upwards [hM.mem] with n hn
  rw [Pi.sub_apply, localLists_run F v M x n (fun a b => hn (a,b)), sub_self]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
