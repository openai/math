module
public import OAI.NumberTheory.HeckeWeil.AR.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval
open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Opposite-sign copy. -/
@[ext] structure Rev (X : Type*) where
  val : X

namespace Rev
variable {X Y : Type*}

def equiv : Rev X ≃ X := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

theorem val_injective : Function.Injective (val : Rev X → X) :=
  equiv.injective

def map (f : X → Y) (x : Rev X) : Rev Y := ⟨f x.val⟩
theorem val_map (f : X → Y) (x : Rev X) : (map f x).val = f x.val := rfl

instance [Zero X] : Zero (Rev X) := ⟨⟨0⟩⟩
instance [Len X] : Len (Rev X) := ⟨fun x => -len x.val⟩
instance [Shift X] : Shift (Rev X) :=
  ⟨fun x s => ⟨shift x.val (-s)⟩, rate X⟩
instance [Dil X] : Dil (Rev X) := ⟨fun t => map (dil t)⟩
instance [Lattice X] : Lattice (Rev X) where
  sup x y := ⟨x.val ⊓ y.val⟩
  inf x y := ⟨x.val ⊔ y.val⟩
  le x y := y.val ≤ x.val
  lt x y := y.val < x.val
  le_refl x := le_refl x.val
  le_trans _ _ _ h h' := le_trans h' h
  le_antisymm _ _ h h' := val_injective (le_antisymm h' h)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ := le_inf
  inf_le_left _ _ := le_sup_left
  inf_le_right _ _ := le_sup_right
  le_inf _ _ _ := sup_le

theorem val_zero [Zero X] : (0 : Rev X).val = 0 := rfl
theorem val_shift [Shift X] (x : Rev X) (s : ℝ) : (shift x s).val = shift x.val (-s) := rfl
theorem val_dil [Dil X] (s : ℝ) (x : Rev X) : (dil s x).val = dil s x.val := rfl
theorem val_inf [Lattice X] (x y : Rev X) : (x ⊓ y).val = x.val ⊔ y.val := rfl
theorem val_sup [Lattice X] (x y : Rev X) : (x ⊔ y).val = x.val ⊓ y.val := rfl
theorem le_iff [Lattice X] {x y : Rev X} : x ≤ y ↔ y.val ≤ x.val := .rfl
theorem len_eq [Len X] (x : Rev X) : len x = -len x.val := rfl
theorem rate_eq [Shift X] : rate (Rev X) = rate X := rfl

instance [ValLat X] : ValLat (Rev X) where
  len_mono _ _ h := neg_le_neg (len_mono (le_iff.mp h))
  len_val x y := by
    rw [len_eq, val_inf, len_eq, val_sup, len_eq x, len_eq y]
    linear_combination - len_val x.val y.val

theorem gap_eq [ValLat X] (x y : Rev X) : gap x y = gap y.val x.val := by
  rw [gap, gap, len_eq, len_eq, val_inf, inf_comm]
  linear_combination len_val x.val y.val

instance [Axis X] : Axis (Rev X) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := val_injective (by rw [val_shift, neg_zero, shift_zero])
  shift_shift x s t := val_injective (by rw [val_shift, val_shift, val_shift, shift_shift,
    neg_add])
  len_zero := by rw [len_eq, val_zero, len_zero, neg_zero]
  len_shift x s := by rw [len_eq, len_eq, val_shift, rate_eq, len_shift]; ring

theorem val_anchor [Axis X] (s : ℝ) : (anchor s : Rev X).val = anchor (-s) := rfl

instance [ShiftLat X] : ShiftLat (Rev X) where
  shift_mono s _ _ h := le_iff.mpr (shift_mono (-s) (le_iff.mp h))
  monotone_shift x _ _ h := le_iff.mpr (monotone_shift x.val (neg_le_neg h))

section
variable [MetricSpace X]

instance : MetricSpace (Rev X) := MetricSpace.induced val val_injective inferInstance

theorem dist_eq (x y : Rev X) : dist x y = dist x.val y.val := rfl
theorem size_eq [Zero X] (x : Rev X) : size x = size x.val := rfl

theorem isometry_val : Isometry (val : Rev X → X) := fun _ _ => rfl
theorem isometry_mk : Isometry (mk : X → Rev X) := fun _ _ => rfl

def iso : Rev X ≃ᵢ X := ⟨equiv, isometry_val⟩

instance [CompleteSpace X] : CompleteSpace (Rev X) :=
  iso.completeSpace_iff.mpr inferInstance

instance [Space X] : Space (Rev X) where
  segment x y t := by
    obtain ⟨z, hz⟩ := Space.segment x.val y.val t
    exact ⟨⟨z⟩, fun w => hz w.val⟩

theorem val_chord [Space X] (x y : Rev X) (t : I) :
    (chord x y t).val = chord x.val y.val t := isometry_val.map_chord ..

end

instance [Cat X] : Cat (Rev X) where
  comparison := inferInstance
  complete := inferInstance

instance [Cone X] : Cone (Rev X) where
  dil_nonpos h x := val_injective (dil_nonpos h x.val)
  dil_one x := val_injective (dil_one x.val)
  dil_mul h k x := val_injective (dil_mul h k x.val)
  dist_dil h x y := dist_dil h x.val y.val
  dist_dil_self h k x := dist_dil_self h k x.val

instance [Axial X] : Axial (Rev X) where
  dist_sq_shift x y s := by
    rw [dist_eq, val_shift, dist_sq_shift, dist_eq, len_eq, len_eq, rate_eq]
    ring

instance [AxialCone X] : AxialCone (Rev X) where

instance [WBT X] : WBT (Rev X) where
  dist_sq_sort x y z w := by
    rw [add_comm]
    exact dist_sq_sort x.val y.val z.val w.val

instance [WBTCone X] : WBTCone (Rev X) where
  dil_mono t _ _ h := le_iff.mpr (dil_mono t (le_iff.mp h))

theorem inCap_iff [ShiftLat X] {a b : ℝ} {x : Rev X} :
    InCap a b x ↔ InCap (-b) (-a) x.val := and_comm

theorem capped_iff [ShiftLat X] {x : Rev X} : Capped x ↔ Capped x.val := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨-b, -a, hb, ha⟩
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨-b, -a, inCap_iff.mpr ?_⟩
    rw [neg_neg, neg_neg]
    exact ⟨ha, hb⟩

theorem tight_iff [WBT X] {x : Rev X} : Tight x ↔ Tight x.val := by
  have h : Set.MapsTo val {y : Rev X | Capped y} {z | Capped z} := fun _ => capped_iff.mp
  have k : Set.MapsTo mk {y : X | Capped y} {z | Capped z} := fun _ => capped_iff.mpr
  exact ⟨fun e => h.closure isometry_val.continuous e,
    fun e => k.closure isometry_mk.continuous e⟩

instance [BT X] : BT (Rev X) where
  tight x := tight_iff.mpr (BT.tight x.val)

instance [BTCone X] : BTCone (Rev X) where

theorem charge_eq [Cone X] [Cat Y] (R : X → Y) (x : Rev X) (z : Rev Y) :
    charge (map R) x z = charge R x.val z.val := rfl

end Rev

variable {ι X : Type*} {ν : ι → ℝ} {Y : ι → Type*}
  {R : ∀ i, X → Y i} {h : X → WithTop ℝ}

theorem AxialSolar.rev {Z : Type*} [AxialCone X] [Axial Z]
    {f : X → Z} (hf : AxialSolar f) : AxialSolar (Rev.map f) where
  size x := hf.size x.val
  dist_le x y := hf.dist_le x.val y.val
  shift x t := Rev.val_injective (hf.shift x.val (-t))

theorem GoodHeight.rev [AxialCone X] [∀ i, Axial (Y i)]
    (H : GoodHeight ν R h) :
    GoodHeight ν (fun i => Rev.map (R i)) (fun x => h x.val) where
  weights := H.weights
  solar i := (H.solar i).rev
  nonneg x := H.nonneg x.val
  anchor s := H.anchor (-s)
  homog _ h x := H.homog h x.val
  lsc := H.lsc.comp Rev.isometry_val.continuous
  aug_convex s z x y t := by
    let a := aug ν R h s (fun i => (z i).val) 0
    change a (chord x y t).val ≤ _
    rw [Rev.val_chord]
    exact H.aug_convex s (fun i => (z i).val) x.val y.val t

theorem Arithmetic.rev [BTCone X] [∀ i, WBT (Y i)]
    (H : Arithmetic ν R h) :
    Arithmetic ν (fun i => Rev.map (R i)) (fun x => h x.val) where
  toGoodHeight := H.toGoodHeight.rev
  mono i _ _ h := Rev.le_iff.mpr (H.mono i (Rev.le_iff.mp h))
  aug_submod s z x y := by
    rw [add_comm]
    exact H.aug_submod s (fun i => (z i).val) x.val y.val

end OAI.NumberTheory.HeckeWeil.AR
