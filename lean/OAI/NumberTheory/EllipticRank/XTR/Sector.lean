module

public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Subquotient hi/lo; also a cut on an identity arrow.
Hence uses componentwise order (not interval inclusion). -/
@[ext] structure Sector (V : C.Obj) where
  lo : V.Sub
  hi : V.Sub
  le : lo ≤ hi

namespace Sector

instance : Law (Sector V) (C.zoneSpace.prod C.zoneSpace) :=
  Law.pull fun s => (s.lo, s.hi)
instance : AllLegal (Sector V) :=
  ⟨fun s I => ⟨legal_all s.lo I, legal_all s.hi I⟩⟩

@[legal] theorem legal_mk : Legal (@Sector.mk G κ C) := by
  legal_intro I V hV l hl r hr h hh
  exact ⟨hl,hr⟩
@[legal] theorem legal_lo : Legal (@lo G κ C) := by
  legal_intro I V hV s hs; exact hs.1
@[legal] theorem legal_hi : Legal (@hi G κ C) := by
  legal_intro I V hV s hs; exact hs.2

variable (s : Sector V)

def obj : C.Obj :=
  ⟨V.wire, s.hi.zone, s.lo.zone, Sub.zone_le.mpr s.le⟩

/-- Lifting a cut. -/
def up (U : s.obj.Sub) : V.Sub :=
  ⟨U.zone, s.lo.lo.trans U.lo, U.hi.trans s.hi.hi⟩

/-- Descending a cut: intersect then project. -/
def down (U : V.Sub) : s.obj.Sub :=
  s.obj.hull U.zone

@[legal] theorem legal_obj : Legal (@obj G κ C) := by unfold obj; legal
@[legal] theorem legal_up : Legal (@up G κ C) := by unfold up; legal
@[legal] theorem legal_down : Legal (@down G κ C) := by unfold down; legal

@[simp] theorem up_zone (U : s.obj.Sub) : (s.up U).zone = U.zone := rfl

@[simp] theorem up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem up_inf (U W) : s.up (U ⊓ W) = s.up U ⊓ s.up W := rfl
@[simp] theorem up_sup (U W) : s.up (U ⊔ W) = s.up U ⊔ s.up W := rfl

@[simp] theorem up_le_up {U W} : s.up U ≤ s.up W ↔ U ≤ W := by
  rw [← Sub.zone_le]
  exact Sub.zone_le (U := U) (V := W)

theorem up_injective : Function.Injective s.up := by
  intro U W h; exact le_antisymm ((s.up_le_up).mp h.le) ((s.up_le_up).mp h.ge)

@[simp] theorem up_inj {U W} : s.up U = s.up W ↔ U = W := s.up_injective.eq_iff

@[simp] theorem lo_le (U) : s.lo ≤ s.up U := s.up_le_up.mpr bot_le
@[simp] theorem le_hi (U) : s.up U ≤ s.hi := s.up_le_up.mpr le_top

theorem up_down (U) : s.up (s.down U) = U ⊓ s.hi ⊔ s.lo := rfl

theorem up_down' (U) : s.up (s.down U) = (U ⊔ s.lo) ⊓ s.hi := by
  rw [up_down, sup_comm U, sup_inf_assoc_of_le _ s.le, sup_comm]

theorem up_down_of_between {U} (l : s.lo ≤ U) (h : U ≤ s.hi) :
    s.up (s.down U) = U := by
  rw [up_down, inf_eq_left.mpr h, sup_eq_left.mpr l]

@[simp] theorem down_up (U) : s.down (s.up U) = U :=
  s.up_injective (s.up_down_of_between (s.lo_le U) (s.le_hi U))

theorem down_mono : Monotone s.down := by
  intro U W h
  rw [← s.up_le_up, up_down, up_down]
  exact sup_le_sup_right (inf_le_inf_right _ h) _

@[simp] theorem down_bot : s.down ⊥ = ⊥ := s.up_injective (by simp [up_down])
@[simp] theorem down_top : s.down ⊤ = ⊤ := s.up_injective (by simp [up_down'])

theorem dim_up (U) : (s.up U).dim = U.dim + s.lo.dim := by
  change U.zone.dim - V.den.dim =
    (U.zone.dim - s.lo.zone.dim) + (s.lo.zone.dim - V.den.dim)
  ring

theorem dim_obj : s.obj.dim = s.hi.dim - s.lo.dim :=
  (eq_sub_iff_add_eq).mpr (s.dim_up ⊤).symm

@[simp] theorem leak_up (U W) : (s.up U).leak (s.up W) = U.leak W := by
  rw [Sub.leak,← up_inf,dim_up,dim_up,Sub.leak]
  ring

theorem dim_down (U : V.Sub) :
    (s.down U).dim = (U ⊓ s.hi).dim - (U ⊓ s.lo).dim := by
  have d := s.dim_up (s.down U)
  rw [up_down] at d
  have e := (U ⊓ s.hi).dim_inf_add_sup s.lo
  rw [d, inf_assoc, inf_eq_right.mpr s.le] at e
  linarith only [e]

/-- Compose intervals. Obj equality by reduction. -/
def sub (t : Sector s.obj) : Sector V :=
  ⟨s.up t.lo, s.up t.hi, s.up_le_up.mpr t.le⟩

@[legal] theorem legal_sub : Legal (@sub G κ C) := by unfold sub; legal

theorem sub_obj (t : Sector s.obj) : (s.sub t).obj = t.obj := rfl

theorem sub_down (t : Sector s.obj) (U : V.Sub) :
    (s.sub t).down U = t.down (s.down U) := by
  apply (s.sub t).up_injective
  rw [up_down]
  change U ⊓ s.up t.hi ⊔ s.up t.lo = s.up (t.up (t.down _))
  rw [up_down, up_sup, up_inf, s.up_down, sup_comm _ s.lo,
    sup_inf_assoc_of_le _ (s.lo_le t.hi), inf_assoc,
    inf_eq_right.mpr (s.le_hi t.hi), sup_comm s.lo, sup_assoc, sup_eq_right.mpr (s.lo_le t.lo)]

def full (V : C.Obj) : Sector V := ⟨⊥,⊤,bot_le⟩

@[legal] theorem legal_full : Legal (@full G κ C) := by unfold full; legal

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj

/-! Sectors on V also serve as cuts on the identity vertical arrow V → V. -/

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sector
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

instance : Lattice (Sector V) where
  le a b := a.lo ≤ b.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.trans g.2⟩
  le_antisymm _ _ h g := Sector.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)
  sup a b := ⟨_,_,sup_le_sup a.le b.le⟩
  inf a b := ⟨_,_,inf_le_inf a.le b.le⟩
  le_sup_left _ _ := ⟨le_sup_left,le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right,le_sup_right⟩
  sup_le _ _ _ h g := ⟨sup_le h.1 g.1,sup_le h.2 g.2⟩
  inf_le_left _ _ := ⟨inf_le_left,inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right,inf_le_right⟩
  le_inf _ _ _ h g := ⟨le_inf h.1 g.1,le_inf h.2 g.2⟩

instance : BoundedOrder (Sector V) where
  top := ⟨⊤,⊤,le_rfl⟩
  bot := ⟨⊥,⊥,le_rfl⟩
  le_top _ := ⟨le_top,le_top⟩
  bot_le _ := ⟨bot_le,bot_le⟩

variable (a b : Sector V)

theorem le_def : a ≤ b ↔ a.lo ≤ b.lo ∧ a.hi ≤ b.hi := .rfl

@[simp] theorem lo_top : (⊤ : Sector V).lo = ⊤ := rfl
@[simp] theorem lo_bot : (⊥ : Sector V).lo = ⊥ := rfl
@[simp] theorem lo_inf : (a ⊓ b).lo = a.lo ⊓ b.lo := rfl
@[simp] theorem lo_sup : (a ⊔ b).lo = a.lo ⊔ b.lo := rfl

@[simp] theorem hi_top : (⊤ : Sector V).hi = ⊤ := rfl
@[simp] theorem hi_bot : (⊥ : Sector V).hi = ⊥ := rfl
@[simp] theorem hi_inf : (a ⊓ b).hi = a.hi ⊓ b.hi := rfl
@[simp] theorem hi_sup : (a ⊔ b).hi = a.hi ⊔ b.hi := rfl

@[legal] theorem legal_top : Legal (fun X : C.Obj => (⊤ : X.Sector)) := by legal
@[legal] theorem legal_bot : Legal (fun X : C.Obj => (⊥ : X.Sector)) := by legal
@[legal] theorem legal_inf : Legal (fun (X : C.Obj) (a b : X.Sector) => a ⊓ b) := by legal
@[legal] theorem legal_sup : Legal (fun (X : C.Obj) (a b : X.Sector) => a ⊔ b) := by legal

/-- Vertical image on the interval [a,b] in the arrow lattice, as a sector in V. -/
def through : Sector V := ⟨a.hi,b.lo ⊔ a.hi,le_sup_right⟩

@[legal] theorem legal_through : Legal (@through G κ C) := by unfold through; legal

theorem through_dim : (a.through b).obj.dim = b.lo.leak a.hi := by
  rw [dim_obj]
  change (b.lo ⊔ a.hi).dim - _ = _
  unfold through Sub.leak
  dsimp
  linarith [b.lo.dim_inf_add_sup a.hi]

end OAI.NumberTheory.RankCircuits.HX.Obj.Sector
