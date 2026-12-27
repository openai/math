module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.SlotSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Codec

/-!
# Reading locally bounded lists
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

variable {σ : Scale} {c : Coords σ} {F : Level} {v : Place F} {h d : ℝ} {I J : Index}

private theorem codec (c : Coords σ) (F : Level) (v : Place F) (h d : ℝ) (I : Index) :
    Codec ((slot c F v h d).test I) (slotDecode c F v h d I)
      { carrier := {x | Near σ (h-d) x}
        zero_mem' := Near.zero
        add_mem' := Near.add
        neg_mem' := Near.neg }
      (LocalBB σ h) (slotRead c F v h d I) where
  carry := (slot_realization c F v h d I).carry
  ker z := by
    rw [← map_zero ((slot c F v h d).test I), Reduced.mk_eq_mk, sub_zero]
    refine ⟨(slot_realization c F v h d I).faithful z, fun hz => ?_⟩
    exact Near.of_cost <| le_antisymm ((cost_map_le σ z _).trans hz.le) zero_le
  read {x} hx := by
    have g := (slot_realization c F v h d I).cover hx
    exact ⟨g.choose, g.choose_spec, by rw [slotRead,_root_.dite_eq_left g]⟩

theorem slotDecode_bound (z) : LocalBB σ h (slotDecode c F v h d I z) :=
  (slot_realization c F v h d I).bound z

variable {x y : Lists I c v.Completion}

theorem slotRead_test (hx : LocalBB σ h x) (z) :
    slotRead c F v h d I x = (slot c F v h d).test I z ↔
      Near σ (h-d) (x - slotDecode c F v h d I z) :=
  (codec c F v h d I).read_test hx z

theorem slotRead_eq (hx : LocalBB σ h x) (hy : LocalBB σ h y) :
    slotRead c F v h d I x = slotRead c F v h d I y ↔ Near σ (h-d) (x - y) :=
  (codec c F v h d I).read_eq hx hy

theorem slotRead_add (hx : LocalBB σ h x) (hy : LocalBB σ h y) :
    slotRead c F v h d I (x+y) = slotRead c F v h d I x + slotRead c F v h d I y :=
  (codec c F v h d I).read_add hx hy (hx.add hy)

theorem slotRead_zero : slotRead c F v h d I 0 = 0 := by
  simpa using slotRead_add (c:=c) (I:=I) (F:=F) (v:=v) (h:=h) (d:=d) LocalBB.zero LocalBB.zero

theorem slotRead_sub (hx : LocalBB σ h x) (hy : LocalBB σ h y) :
    slotRead c F v h d I (x-y) = slotRead c F v h d I x - slotRead c F v h d I y := by
  rw [eq_sub_iff_add_eq, ← slotRead_add (hx.sub hy) hy, sub_add_cancel]

theorem slotRead_decode (z) :
    slotRead c F v h d I (slotDecode c F v h d I z) = (slot c F v h d).test I z := by
  rw [slotRead_test (slotDecode_bound z), sub_self]; exact Near.zero

theorem slotRead_surj (u : (slot c F v h d).Test I) :
    ∃ x, LocalBB σ h x ∧ slotRead c F v h d I x = u := by
  obtain ⟨z,rfl⟩ := Reduced.mk_surj u
  exact ⟨_, slotDecode_bound z, slotRead_decode z⟩

theorem reindex_slotRead (hx : LocalBB σ h x) (f : ∀ n, J n → I n) :
    Reduced.reindex (J:=J) f (slotRead c F v h d I x) =
      slotRead c F v h d J (fun n j => x n (f n j)) := by
  obtain ⟨z,hz⟩ := Reduced.mk_surj (slotRead c F v h d I x)
  rw [← hz]
  symm
  apply (slotRead_test (hx.reindex f) (fun n j => z n (f n j))).mpr
  exact ((slotRead_test hx z).mp hz.symm).reindex f

theorem slotRead_eq_zero (hx : LocalBB σ h x) :
    slotRead c F v h d I x = 0 ↔ Near σ (h-d) x := by
  rw [← slotRead_zero, slotRead_eq hx LocalBB.zero, sub_zero]


theorem slotRead_finite (c : Coords σ) (F : Level) (v : FPlace F) (h d : ℝ)
    (I : Index) (x : Lists I c (LocalInt v.Completion)) :
    slotRead c F (.finite v) h d I (fun n i => scaleSlot c F v h n (x n i)) =
      (slot c F (.finite v) h d).test I (fun n i => reduceSlot c F v h d n (x n i)) := by
  rw [slotRead_test (F:=F) (v:=.finite v) (scaleSlot_bound c F v h x)]
  apply Near.of_bound
  apply LocalBound.of_exact
  refine Eventually.of_forall ?_
  intro n
  rintro ⟨i,j⟩
  exact scaleSlot_close c F v h d n (reduce_lift c F v h d n
    (reduceSlot c F v h d n (x n i))).symm j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
