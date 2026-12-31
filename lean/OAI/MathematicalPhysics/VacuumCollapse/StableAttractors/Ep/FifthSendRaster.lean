module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrush

-- internal

/-!
# Ideal emissions and their aggregate

The price-stripped spray of a spot is the LF source obtained as an
interaction coefficient. The aggregate puts it back into physical
units and tiles across epochs.

More precisely, we keep two choices of sign on the A fast slot
(`sign = true`: positive); positive choice on B fast slot, and
opposite signs on the bias slots. The two corresponding fields are
given by `gleam`; `gleamD` gives the corresponding bound fields
(extended like them on all spacetime). Add these gleams and their
conjugates: this is our `spray`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- Signed mixed emission (`isD` = false) or bound field
(`isD` = true). -/
def gleamField [Epoch] [Cur] (isD : Bool)
    (v : Low) (s : Spot) (n : ℤ) (sign : Bool) (x : X 4) : ER.Ten ℂ := /-impl-/
  brushMask s n x • brushPage v s n sign Finset.univ (brushTag isD) .lf x

abbrev gleam [Epoch] [Cur] := gleamField false

abbrev gleamD [Epoch] [Cur] := gleamField true

/-- Spray: price-stripped emission at the spot. -/
def spray [Epoch] [Cur] (v : Low) (s : Spot) (i : ℤ) : ER.TenF := /-impl-/
  fun x j => 2 * (∑ sign : Bool, (gleam v s i sign x j).re)

variable [Epoch] [Cur]

theorem spray_gleam (v : Low) (s : Spot) (n : ℤ) (x : X 4) (j : ER.IdS) :
    spray v s n x j = 2 * ∑ sign : Bool, (gleam v s n sign x j).re := /-impl-/ by rfl

/-- Aggregate restoring the price per spot, for one epoch. -/
@[expose] def rasterAt (a : Album) (v : Low) (i : ℤ) : ER.TenF :=
  (a.map (fun s => K.val ^ (-s.tint.price) • spray v s i)).sum

/-- Emission from an album. -/
@[expose] def raster (a : Album) (v : Low) : ER.TenF :=
  tile (rasterAt a v)

theorem rasterAt_zero (v : Low) (i : ℤ) :
    rasterAt 0 v i = 0 := by
  simp [rasterAt]

theorem rasterAt_singleton (s : Spot) (v : Low) (i : ℤ) :
    rasterAt {s} v i = K.val ^ (-s.tint.price) • spray v s i := by
  simp [rasterAt]

theorem rasterAt_add (a b : Album) (v : Low) (i : ℤ) :
    rasterAt (a + b) v i = rasterAt a v i + rasterAt b v i := by
  simp [rasterAt]

theorem raster_add (a b : Album) (v : Low) :
    raster (a + b) v = raster a v + raster b v := by
  unfold raster
  rw [← tile_add]
  exact congrArg tile (funext (rasterAt_add a b v))

theorem raster_zero (v : Low) :
    raster 0 v = 0 :=
  add_left_cancel ((raster_add 0 0 v).symm.trans (by rw [zero_add, add_zero]))

theorem rasterAt_cons (s : Spot) (a : Album) (v : Low) (i : ℤ) :
    rasterAt (s ::ₘ a) v i =
      K.val ^ (-s.tint.price) • spray v s i + rasterAt a v i := by
  simp [rasterAt]

theorem rasterAt_sum {ι : Type*} (t : Finset ι) (a : ι → Album) (v : Low) (i : ℤ) :
    rasterAt (∑ j ∈ t, a j) v i = ∑ j ∈ t, rasterAt (a j) v i :=
  map_sum (⟨⟨fun b => rasterAt b v i, rasterAt_zero v i⟩,
    fun b c => rasterAt_add b c v i⟩ : Album →+ ER.TenF) a t

theorem raster_sum {ι : Type*} (t : Finset ι) (a : ι → Album) (v : Low) :
    raster (∑ j ∈ t, a j) v = ∑ j ∈ t, raster (a j) v :=
  map_sum (⟨⟨fun b => raster b v, raster_zero v⟩,
    fun b c => raster_add b c v⟩ : Album →+ ER.TenF) a t

/-! ### The early emission is independent of drives -/

variable {v w : Low}

theorem gleamField_early (isD : Bool) (hl : v.lf = w.lf)
    (s : Spot) (hs : s.loom.sender = false) (n : ℤ) (sign : Bool) :
    gleamField isD v s n sign = gleamField isD w s n sign := /-impl-/ by
  have hf : brushFlash v s n = brushFlash w s n := by
    funext i
    have hu : flashUses (s.loom.beam i.1) i.2 = false := by
      have ht : (s.loom.beam i.1).sender = false := (Loom.sender_beam _ _).trans hs
      revert ht
      cases s.loom.beam i.1 with
      | early => exact fun _ => rfl
      | late => exact fun h => nomatch h
    simp [brushFlash, flash, flashDrive, hu, hl]
  funext x
  simp only [gleamField, brushPage, brushInput, brushFeed, hl, hf]

theorem spray_early (hl : v.lf = w.lf)
    (s : Spot) (hs : s.loom.sender = false) (n : ℤ) :
    spray v s n = spray w s n := by
  funext x j
  have h : ∀ sign, gleam v s n sign = gleam w s n sign :=
    gleamField_early false hl _ hs _
  simp only [spray_gleam, h]

theorem rasterAt_early (a : Album) (ha : ∀ s ∈ a, s.loom.sender = false)
    (hl : v.lf = w.lf) (n : ℤ) :
    rasterAt a v n = rasterAt a w n := by
  unfold rasterAt
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro s hs
  rw [spray_early hl s (ha s hs)]

theorem raster_early (a : Album) (ha : ∀ s ∈ a, s.loom.sender = false)
    (hl : v.lf = w.lf) :
    raster a v = raster a w :=
  congrArg tile (funext (rasterAt_early a ha hl))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
