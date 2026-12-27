module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomRead

/-!
# Global matrix action
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter CategoryTheory

namespace Count

open CountCat

variable {σ : Scale} {c c' c'' : Coords σ} {F : Level} {p q r : Pole}
variable {I : Index} {x : Lists I c} {M N : Mat c c'}

theorem MatBound.run (hM : MatBound σ F (q-p) M) (hx : BB σ F p x) :
    BB σ F q (run M x) :=
  (hM.act hx c.slow).mono (sub_add_cancel ..).le

theorem room_ext (hp : p.Valid F) {Y : CountCat σ} {f g : room c F p ⟶ Y}
    (h : ∀ I x, BB σ F p x →
      app I f (roomRead c F p I x) = app I g (roomRead c F p I x)) : f = g := by
  apply hom_ext
  intro I u
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp u
  exact h I x hx

variable (hp : p.Valid F) (hq : q.Valid F)
include hp hq

theorem roomMap_read (hM : MatBound σ F (q-p) M) (hx : BB σ F p x) :
    app I (roomMap c c' F p q M) (roomRead c F p I x) =
      roomRead c' F q I (run M x) := by
  unfold roomMap
  refine GoodRule.spec ?_ ⟨x,hx,rfl,rfl⟩
  constructor
  · intro I u
    obtain ⟨x,hx,rfl⟩ := roomRead_surj hp u
    exact ⟨_,x,hx,rfl,rfl⟩
  · rintro I _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,e,rfl⟩
    rw [roomRead_eq hq (hM.run hx) (hM.run hy), ← run_sub]
    exact le_antisymm ((cost_map_le σ (x-y) (fun n => (M n).mulVec)).trans
      ((roomRead_eq hp hx hy).mp e.symm).le) zero_le
  · rintro I _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨x+y,hx.add hy, roomRead_add hp hx hy,
      by rw [run_add, roomRead_add hq (hM.run hx) (hM.run hy)]⟩
  · rintro I J _ _ f ⟨x,hx,rfl,rfl⟩
    rw [reindex_roomRead hp hx, reindex_roomRead hq (hM.run hx)]
    exact ⟨_,hx.reindex f,rfl,rfl⟩

theorem roomIncl_read (hpq : p ≤ q) (hx : BB σ F p x) :
    app I (roomIncl c F p q) (roomRead c F p I x) = roomRead c F q I x := by
  classical
  rw [roomIncl, roomMap_read hp hq (MatBound.one.mono (sub_nonneg.mpr hpq)) hx, one_run]

theorem roomMap_add (hM : MatBound σ F (q-p) M) (hN : MatBound σ F (q-p) N) :
    roomMap c c' F p q (M+N) = roomMap c c' F p q M + roomMap c c' F p q N := by
  apply room_ext hp
  intro I x hx
  rw [roomMap_read hp hq (hM.add hN) hx, app_add,
    roomMap_read hp hq hM hx, roomMap_read hp hq hN hx, add_run]
  exact roomRead_add hq (hM.run hx) (hN.run hx)

theorem roomMap_comp (hr : r.Valid F) {D : Mat c' c''}
    (hM : MatBound σ F (q-p) M) (hD : MatBound σ F (r-q) D) :
    roomMap c c' F p q M ≫ roomMap c' c'' F q r D =
      roomMap c c'' F p r (fun n => D n * M n) := by
  have h := (hD.mul hM c'.slow).mono (sub_add_sub_cancel r q p).le
  apply room_ext hp
  intro I x hx
  rw [app_comp, roomMap_read hp hq hM hx, roomMap_read hq hr hD (hM.run hx),
    run_run, roomMap_read hp hr h hx]

theorem roomMap_congr (hM : MatBound σ F (q-p) M)
    (h : ∀ᶠ n in σ.f, M n = N n) :
    roomMap c c' F p q M = roomMap c c' F p q N := by
  have hN := hM.congr h
  apply room_ext hp
  intro I x hx
  rw [roomMap_read hp hq hM hx, roomMap_read hp hq hN hx,
    roomRead_eq hq (hM.run hx) (hN.run hx)]
  refine (cost_congr (y := 0) ?_).trans (cost_zero σ)
  filter_upwards [h] with n hn
  funext i; simp [run,hn]

theorem roomMap_zero :
    roomMap c c' F p q 0 = 0 := by
  apply room_ext hp
  intro I x hx
  rw [app_zero, roomMap_read hp hq MatBound.zero hx, zero_run, roomRead_zero hq]

theorem roomMap_one [∀ n, DecidableEq (c n)] (h : p ≤ q) :
    roomMap c c F p q 1 = roomIncl c F p q := by
  apply room_ext hp
  intro I x hx
  rw [roomMap_read hp hq (MatBound.one.mono (sub_nonneg.mpr h)) hx, one_run,
    roomIncl_read hp hq h hx]

omit hq in
theorem roomIncl_refl : roomIncl c F p p = 𝟙 _ := by
  apply room_ext hp
  intro I x hx
  rw [app_id, roomIncl_read hp hp le_rfl hx]

theorem roomIncl_comp (hr : r.Valid F) (h : p ≤ q) (k : q ≤ r) :
    roomIncl c F p q ≫ roomIncl c F q r = roomIncl c F p r := by
  apply room_ext hp
  intro I x hx
  rw [app_comp, roomIncl_read hp hq h hx,
    roomIncl_read hq hr k (hx.mono h), roomIncl_read hp hr (h.trans k) hx]

theorem roomIncl_mono (h : p ≤ q) : Mono (roomIncl c F p q) where
  right_cancellation f g e := by
    apply hom_ext
    intro I x
    obtain ⟨a,ha,ea⟩ := roomRead_surj hp (app I f x)
    obtain ⟨b,hb,eb⟩ := roomRead_surj hp (app I g x)
    rw [← ea, ← eb, roomRead_eq hp ha hb,
      ← roomRead_eq hq (ha.mono h) (hb.mono h), ← roomIncl_read hp hq h ha,
      ← roomIncl_read hp hq h hb, ea, eb, ← app_comp, ← app_comp, e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
