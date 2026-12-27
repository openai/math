module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Codec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair

/-!
# Reading globally bounded lists
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

variable {σ : Scale} {c : Coords σ} {F : Level} {p : Pole} {I J : Index}

theorem cost_roomDecode (z) :
    cost σ (roomDecode c F p I z) = cost σ z :=
  le_antisymm (cost_map_le σ z _) <|
    cost_le_of_fibers (Eventually.of_forall fun n _ _ h => roomLift_injective c F p n h)

variable (hp : p.Valid F)
include hp

private theorem codec (c : Coords σ) (I : Index) :
    Codec ((room c F p).test I) (roomDecode c F p I) (negligible σ I _)
      (BB σ F p) (roomRead c F p I) where
  carry := (room_realization c hp I).carry
  ker z := by
    change cost σ (roomDecode _ _ _ _ _) = 0 ↔ _
    rw [cost_roomDecode, ← map_zero ((room c F p).test I), Reduced.mk_eq_mk, sub_zero]
  read {x} hx := by
    have h := (room_realization c hp I).cover hx
    exact ⟨h.choose, h.choose_spec, by rw [roomRead,_root_.dite_eq_left h]⟩

theorem roomDecode_bound (z) : BB σ F p (roomDecode c F p I z) :=
  (room_realization c hp I).bound z

variable {x y : Lists I c}

theorem roomRead_test (hx : BB σ F p x) (z) :
    roomRead c F p I x = (room c F p).test I z ↔
      cost σ (x - roomDecode c F p I z) = 0 :=
  (codec hp c I).read_test hx z

theorem roomRead_eq (hx : BB σ F p x) (hy : BB σ F p y) :
    roomRead c F p I x = roomRead c F p I y ↔ cost σ (x - y) = 0 :=
  (codec hp c I).read_eq hx hy

theorem roomRead_add (hx : BB σ F p x) (hy : BB σ F p y) :
    roomRead c F p I (x+y) = roomRead c F p I x + roomRead c F p I y :=
  (codec hp c I).read_add hx hy (hx.add hy)

theorem roomRead_zero : roomRead c F p I 0 = 0 := by
  simpa using roomRead_add (c:=c) (I:=I) hp BB.zero BB.zero

theorem roomRead_sub (hx : BB σ F p x) (hy : BB σ F p y) :
    roomRead c F p I (x-y) = roomRead c F p I x - roomRead c F p I y := by
  rw [eq_sub_iff_add_eq, ← roomRead_add hp (hx.sub hy) hy, sub_add_cancel]

theorem roomRead_decode (z) :
    roomRead c F p I (roomDecode c F p I z) = (room c F p).test I z := by
  rw [roomRead_test hp (roomDecode_bound hp z), sub_self, cost_zero]

theorem roomRead_surj (u : (room c F p).Test I) :
    ∃ x, BB σ F p x ∧ roomRead c F p I x = u := by
  obtain ⟨z,rfl⟩ := Reduced.mk_surj u
  exact ⟨_, roomDecode_bound hp z, roomRead_decode hp z⟩

theorem charge_roomRead (hx : BB σ F p x) :
    Reduced.charge (roomRead c F p I x) = cost σ x := by
  obtain ⟨z,hz⟩ := Reduced.mk_surj (roomRead c F p I x)
  rw [← hz, Reduced.charge_mk, ← cost_roomDecode]
  exact (cost_eq_of_sub ((roomRead_test hp hx z).mp hz.symm)).symm

theorem reindex_roomRead (hx : BB σ F p x) (f : ∀ n, J n → I n) :
    Reduced.reindex (J:=J) f (roomRead c F p I x) =
      roomRead c F p J (fun n j => x n (f n j)) := by
  obtain ⟨z,hz⟩ := Reduced.mk_surj (roomRead c F p I x)
  rw [← hz]
  symm
  apply (roomRead_test hp (hx.reindex f) (fun n j => z n (f n j))).mpr
  exact le_antisymm ((cost_reindex_le σ (x - roomDecode c F p I z) f).trans
    ((roomRead_test hp hx z).mp hz.symm).le) zero_le

theorem roomRead_uniform (hu : p = p.width • Pole.H) (hx : BB σ F p x)
    (he : ∀ᶠ n in σ.f, ∀ i j, IsIntegral ℤ (x n i j)) :
    roomRead c F p I x = (room c F p).test I
      (fun n i j => encode F (σ.k n) p.width (x n i j)) :=
  (roomRead_test hp hx _).mpr ((room_realization c hp I).uniform hu hx he)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
