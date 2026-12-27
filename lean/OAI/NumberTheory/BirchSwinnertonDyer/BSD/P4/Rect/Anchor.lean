module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellRefines



@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open P2 SharedCat


namespace Slab

variable (I : Slab)

/-- Lower bound after normalizing a reversed interval. -/
def bottom : ℝ := min I.lo I.hi

theorem bottom_hi : I.bottom ≤ I.hi := min_le_right ..

theorem bottom_lo : I.bottom ≤ I.lo := min_le_left ..

theorem bottom_eq (h : I.lo ≤ I.hi) : I.bottom = I.lo := min_eq_left h

def leg : Leg := Leg.band I.bottom I.hi

theorem leg_nonneg : 0 ≤ I.leg := Leg.band_nonneg.mpr I.bottom_hi

theorem leg_zero (h : I.hi ≤ I.lo) : I.leg = 0 := by
  simp [leg, bottom, h]


def cut (i : ℝ) : Cut (TT ℝ) := LegTwist.legCut i ⟨I.leg, I.leg_nonneg⟩



@[simp] theorem val_cut (i) : (I.cut i).val = LegTwist.oneLeg i I.leg := rfl

theorem cut_zero (i) (h : I.hi ≤ I.lo) : I.cut i = 0 :=
  Subtype.ext (by simp [I.leg_zero h])

theorem leg_anti : Antitone leg := by
  intro I J h
  rcases le_total J.lo J.hi with hj|hj
  · exact Leg.band_mono (by rw [J.bottom_eq hj]; exact I.bottom_lo.trans h.1) h.2
  · exact (J.leg_zero hj).le.trans I.leg_nonneg

theorem cut_anti (i) : Antitone fun J : Slab => J.cut i :=
  fun _ _ h ↦ OrderHomClass.monotone (LegTwist.oneLeg i) (leg_anti h)

end Slab

namespace Plate

variable (A : Plate) (n : ℕ)

def root : ℝ := A.face.min' A.nonempty

theorem root_mem : A.root ∈ A.face := Finset.min'_mem _ _

@[simp] theorem single_root (i I) : (single i I).root = i :=
  Finset.mem_singleton.mp (single i I).root_mem

def cuts : Multiset (Cut (TT ℝ)) := A.face.val.map fun i ↦ n • (A.slab i).cut i

theorem cut_mem {i} (h : i ∈ A.face) : n • (A.slab i).cut i ∈ A.cuts n :=
  Multiset.mem_map.mpr ⟨i,h,rfl⟩

@[simp] theorem single_cuts (i I) : (single i I).cuts n = {n • I.cut i} := by simp [cuts, single]

end Plate

/-- The cuts of the uniform-spoked ribbon. -/
def uniformCuts (s : Scene) : Multiset (Cut (TT ℝ)) :=
  Ribbon.cuts ⟨s.uniform, 0, 1, 1⟩

theorem uniformCuts_single (i) : uniformCuts (Aster.single i) = 0 := by
  simp [uniformCuts, Ribbon.cuts, Ribbon.leaves, Aster.single]



/-- Ribbon pole space: depth over rational places. -/
abbrev Caps := Wide.Pole (Place ℚ)

namespace Packet

variable (p : Packet) (n : ℕ)

@[instance_reducible]
def root : ℝ := match p with
| step s _ => s.root
| cell A => A.root

@[simp] theorem step_root (s I) : (step s I).root = s.root := rfl

@[simp] theorem cell_root (A) : (cell A).root = A.root := rfl

theorem root_mem : p.root ∈ p.face := by
  cases p with
  | step s _ => exact s.root_mem
  | cell A => exact A.root_mem

@[instance_reducible]
def slab : Slab := match p with
| step _ I => I
| cell A => A.slab A.root

@[simp] theorem step_slab (s I) : (step s I).slab = I := rfl

@[simp] theorem cell_slab (A) : (cell A).slab = A.slab A.root := rfl

@[instance_reducible]
def cuts : Multiset (Cut (TT ℝ)) := match p with
| step s I => (n • I.cut s.root) ::ₘ uniformCuts s
| cell A => A.cuts n

@[simp] theorem step_cuts (s I) : (step s I).cuts n = (n • I.cut s.root) ::ₘ uniformCuts s := rfl

@[simp] theorem cell_cuts (A) : (cell A).cuts n = A.cuts n := rfl

theorem cut_mem : n • p.slab.cut p.root ∈ p.cuts n := by
  cases p with
  | step => simp
  | cell A => exact A.cut_mem n A.root_mem


@[instance_reducible]
def ins (Y : Primary) (c : ℝ) : Wrd ℝ := .ins (.plus Y) p.root c

def pole (a : Caps) : TT ℝ := LegTwist.unary p.root (Pole.uniform a)


theorem pole_mono : Monotone p.pole :=
  fun _ _ h ↦ OrderHomClass.monotone _ (Pole.uniform_le.mpr h)

@[simp] theorem pole_zero : p.pole 0 = 0 := by simp [pole]

end Packet

namespace Backdrop

variable {C : Context} (D : Backdrop C) (n : ℕ)

@[instance_reducible] def rect : TT ℝ := LegTwist.rectangle D.base

/-- Packet slot with arbitrary word, at the given relative pole. -/
@[instance_reducible]
def pocket (p : Packet) (w : Wrd ℝ) (a : Caps) : Dress C :=
  TCell.dress ⟨w,p.cuts n,D.rect + p.pole a⟩ C (D.foot p.face)

theorem pocket_cell (p w a) :
    (D.pocket n p w a).cell = ⟨w, p.cuts n, D.rect + p.pole a⟩ := rfl

theorem pocket_refines (p w) {a b} (h : a ≤ b) :
    (D.pocket n p w a).cell.Refines (D.pocket n p w b).cell :=
  .of_subset rfl (add_le_add le_rfl (p.pole_mono h)) (fun _ k ↦ k)

/-- Packet slot with a primary at the root. -/
@[instance_reducible]
def cuff (Y : Primary) (p : Packet) (c : ℝ) (a : Caps) (τ : ℕ := Y.height) :=
  D.pocket τ p (p.ins Y c) a

@[simp] theorem cuff_support (Y p c a τ) :
    (D.cuff Y p c a τ).support = D.foot p.face := rfl

theorem cuff_refines (Y : Primary) (p c) {a b} (h : a ≤ b) (τ : ℕ := Y.height) :
    (D.cuff Y p c a τ).cell.Refines (D.cuff Y p c b τ).cell :=
  D.pocket_refines _ _ _ h


/-- Inserted slot beneath the step. -/
abbrev legging (Y s I c a) := D.cuff Y (.step s I) c a


/-- Scalar step slot at relative pole zero. -/
abbrev legging_zero (s I) := D.pocket n (.step s I) 1 0

@[simp] theorem legging_zero_support (s I) :
    (D.legging_zero n s I).support = D.foot s.face := rfl

theorem legging_zero_cell (s I) :
    (D.legging_zero n s I).cell = ⟨1, (n • I.cut s.root) ::ₘ uniformCuts s, D.rect⟩ := by
  rw [legging_zero, pocket_cell, Packet.pole_zero, add_zero]
  rfl


/-- Section slot. -/
abbrev dressE (Y s c a) := ((D.deed Y s c).wire C).dressE a

theorem legging_cell (Y s I c a) :
    (D.legging Y s I c a).cell = (D.dressE Y s c a).cell.cut (Y.height • I.cut s.root) := rfl

theorem refines_legging (Y s I c a) :
    (D.dressE Y s c a).cell.Refines (D.legging Y s I c a).cell :=
  (TCell.Refines.refl _).cut_right _

@[simp] theorem legging_support (Y s I c a) :
    (D.legging Y s I c a).support = D.foot s.face := rfl

theorem legging_refines (Y s I c) {a b} (h : a ≤ b) :
    (D.legging Y s I c a).cell.Refines (D.legging Y s I c b).cell :=
  D.cuff_refines _ _ _ h


end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
