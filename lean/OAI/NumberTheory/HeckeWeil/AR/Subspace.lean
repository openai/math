module

public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Subspaces

`Region S` for `S : Set X` carries inherited structure via
the following proof classes in `Region`:

* `Pointed` (zero)
* `Lat` (lattice closed)
* `ShiftClosed`
* `Geo` (closed geoconvex)
* `NoTail` (tight)
* `DilClosed`

There are no other conditions: corresponding inherited structures
are instances whenever these are available. Metric and valuation
on the region are always strictly inherited (use a different wrapper if
changing either of these).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped unitInterval Topology

variable {X : Type*}

/-- Subtype for geometry defined on a subset. -/
@[ext] structure Region (S : Set X) where
  val : X
  mem : val ∈ S

namespace Region

class Pointed [Zero X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S

class Lat [Lattice X] (S : Set X) : Prop where
  inf_mem {x y : X} : x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup_mem {x y : X} : x ∈ S → y ∈ S → x ⊔ y ∈ S

class ShiftClosed [Shift X] (S : Set X) : Prop where
  shift_mem {x : X} : x ∈ S → ∀ t, shift x t ∈ S

class DilClosed [Dil X] (S : Set X) : Prop where
  dil_mem {x : X} : x ∈ S → ∀ t, dil t x ∈ S

class Geo [Cat X] (S : Set X) : Prop where
  closed : IsClosed S
  convex : Geoconvex S

class NoTail [WBT X] (S : Set X) : Prop where
  tight {x : X} : x ∈ S → Tight x

variable {S : Set X}

instance [BT X] : NoTail S := ⟨fun _ => bt_tight _⟩

instance : CoeOut (Region S) X := ⟨val⟩

lemma val_injective : Function.Injective (val : Region S → X) :=
  fun _ _ => Region.ext

@[simp] lemma range_val : Set.range (val : Region S → X) = S :=
  Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun h => ⟨⟨x, h⟩, rfl⟩⟩

@[simp] lemma val_mk (x : X) (h : x ∈ S) : (mk x h).val = x := rfl

instance [Zero X] [Pointed S] : Zero (Region S) := ⟨⟨0, Pointed.zero_mem⟩⟩

@[simp] lemma val_zero [Zero X] [Pointed S] : (0 : Region S).val = 0 := rfl

section
variable [MetricSpace X]

instance : MetricSpace (Region S) := MetricSpace.induced val val_injective inferInstance

lemma isometry_val : Isometry (val : Region S → X) :=
  Isometry.of_dist_eq fun _ _ => rfl

lemma dist_val (x y : Region S) : dist x.val y.val = dist x y := rfl

@[fun_prop] lemma continuous_val : Continuous (val : Region S → X) :=
  isometry_val.continuous

lemma size_val [Zero X] [Pointed S] (x : Region S) : size x.val = size x := rfl
lemma pair_val [Zero X] [Pointed S] (x y : Region S) : pair x.val y.val = pair x y := rfl

end

instance [LE X] : LE (Region S) := ⟨fun x y => x.val ≤ y.val⟩

instance [LT X] : LT (Region S) := ⟨fun x y => x.val < y.val⟩

lemma le_val [LE X] {x y : Region S} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
lemma lt_val [LT X] {x y : Region S} : x.val < y.val ↔ x < y := Iff.rfl

section
variable [Lattice X] [Lat S]

instance : Min (Region S) :=
  ⟨fun x y => ⟨x.val ⊓ y.val, Lat.inf_mem x.mem y.mem⟩⟩

instance : Max (Region S) :=
  ⟨fun x y => ⟨x.val ⊔ y.val, Lat.sup_mem x.mem y.mem⟩⟩

@[simp] lemma val_inf (x y : Region S) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_sup (x y : Region S) : (x ⊔ y).val = x.val ⊔ y.val := rfl

instance : Lattice (Region S) :=
  Function.Injective.lattice val val_injective le_val lt_val val_sup val_inf

end

instance [Len X] : Len (Region S) := ⟨fun x => len x.val⟩
lemma len_val_coe [Len X] (x : Region S) : len x.val = len x := rfl

instance [ValLat X] [Lat S] : ValLat (Region S) where
  len_mono _ _ h := len_mono (le_val.mpr h)
  len_val x y := ValLat.len_val x.val y.val

lemma gap_val [ValLat X] [Lat S] (x y : Region S) : gap x.val y.val = gap x y := rfl
lemma d1_val [ValLat X] [Lat S] (x y : Region S) : d1 x.val y.val = d1 x y := rfl

instance [Shift X] [ShiftClosed S] : Shift (Region S) where
  shift x t := ⟨shift x.val t, ShiftClosed.shift_mem x.mem t⟩
  rate := rate X

@[simp] lemma val_shift [Shift X] [ShiftClosed S] (x : Region S) (t : ℝ) :
    (shift x t).val = shift x.val t := rfl

@[simp] lemma rate_region [Shift X] [ShiftClosed S] : rate (Region S) = rate X := rfl

instance [Axis X] [Pointed S] [ShiftClosed S] : Axis (Region S) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := Region.ext (shift_zero x.val)
  shift_shift x s t := Region.ext (shift_shift x.val s t)
  len_zero := Axis.len_zero (X := X)
  len_shift x s := len_shift x.val s

@[simp] lemma val_anchor [Axis X] [Pointed S] [ShiftClosed S] (t : ℝ) :
    (anchor t : Region S).val = anchor t := rfl

section
variable [ShiftLat X] [Pointed S] [Lat S] [ShiftClosed S]

instance : ShiftLat (Region S) where
  shift_mono s _ _ h := shift_mono s (le_val.mpr h)
  monotone_shift x _ _ h := monotone_shift x.val h

lemma capped_val {x : Region S} : Capped x.val ↔ Capped x := Iff.rfl

@[simp] lemma val_clip (x : Region S) (a b : ℝ) :
    (clip x a b).val = clip x.val a b := rfl

end

section
variable [Cat X] [Pointed S] [Geo S]

instance : Cat (Region S) where
  comparison := OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [range_val]; exact Geo.convex) isometry_val
  complete := isometry_val.isUniformInducing.completeSpace
    (by rw [range_val]; exact Geo.closed.isComplete)

@[simp] lemma val_chord (x y : Region S) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  isometry_val.map_chord x y t

@[simp] lemma val_halfChord (x y : Region S) :
    (halfChord x y).val = halfChord x.val y.val :=
  val_chord x y halfTime

end

instance [Axial X] [Pointed S] [Geo S] [ShiftClosed S] : Axial (Region S) where
  dist_sq_shift x y s := dist_sq_shift x.val y.val s

section
variable [Cone X] [Pointed S] [Geo S] [DilClosed S]

instance : Cone (Region S) where
  dil s x := ⟨dil s x.val, DilClosed.dil_mem x.mem s⟩
  dil_nonpos hs x := Region.ext (dil_nonpos hs x.val)
  dil_one x := Region.ext (dil_one x.val)
  dil_mul hs ht x := Region.ext (dil_mul hs ht x.val)
  dist_dil hs x y := dist_dil hs x.val y.val
  dist_dil_self hs ht x := dist_dil_self hs ht x.val

@[simp] lemma val_dil (t : ℝ) (x : Region S) :
    (dil t x).val = dil t x.val := rfl

@[simp] lemma val_cadd (x y : Region S) :
    (cadd x y).val = cadd x.val y.val := by
  simp [cadd]

end

instance [AxialCone X] [Pointed S] [Geo S] [ShiftClosed S] [DilClosed S] :
    AxialCone (Region S) where

section
variable [WBT X] [Pointed S] [Geo S] [Lat S] [ShiftClosed S]

instance : WBT (Region S) where
  dist_sq_sort x y z w := dist_sq_sort x.val y.val z.val w.val

lemma tight_val {x : Region S} : Tight x.val ↔ Tight x := by
  constructor
  · intro h
    have hc : Tendsto (fun s => clip x (-s) s) atTop (𝓝 x) := by
      rw [isometry_val.tendsto_nhds_iff]
      exact h.tendsto_clip
    exact isClosed_tight.mem_of_tendsto hc (.of_forall fun _ => (capped_clip ..).tight)
  · intro h
    exact map_mem_closure continuous_val h fun _ hy => capped_val.mpr hy

instance [NoTail S] : BT (Region S) where
  tight x := tight_val.mp (NoTail.tight x.mem)

end

section
variable [WBTCone X] [Pointed S] [Geo S] [Lat S] [ShiftClosed S] [DilClosed S]

instance : WBTCone (Region S) where
  dil_mono t _ _ h := dil_mono t (le_val.mpr h)

instance [NoTail S] : BTCone (Region S) where

end

section
variable [WBT X]
instance : Pointed (tightSet X) := ⟨tight_zero⟩
instance : Lat (tightSet X) := ⟨Tight.inf, Tight.sup⟩
instance : Geo (tightSet X) := ⟨isClosed_tight, geoconvex_tight⟩
instance : ShiftClosed (tightSet X) := ⟨Tight.shift⟩
instance : NoTail (tightSet X) := ⟨id⟩
end

instance [WBTCone X] : DilClosed (tightSet X) := ⟨Tight.dil⟩

end Region

end OAI.NumberTheory.HeckeWeil.AR
