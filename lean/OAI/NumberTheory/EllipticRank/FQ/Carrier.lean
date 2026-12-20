module
public import OAI.NumberTheory.EllipticRank.FQ.Input
public import OAI.NumberTheory.RankCircuits.HX.Signature

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

namespace Input

variable (z : Input)

@[internal] def shapes : NSA.Obj.{1} := ★[g := z.g](Shape g)
@[internal] def vol (a : z.shapes) : ℝˢ := ★(a.vol)

@[trop_unfold] def Active (a : z.shapes) : Prop := z.G.Mod (z.vol a)

/-- FQ wires. -/
abbrev Reg := {a : z.shapes // z.Active a}

/-- Arrow object (internal). -/
@[internal] def Map (a b : z.Reg) : NSA.Obj.{0} :=
  ★[a := a.val, b := b.val](a.Hom b)

/-- Volume on wires. -/
@[internal] def sz (a : z.Reg) := z.vol a

@[trop_trigger sz] theorem sz_mod (a : z.Reg) : 0 ≤ z.sz a ∧ z.G.Mod (z.sz a) :=
  ⟨by standardize; exact Shape.vol_nonneg _,a.property⟩

section
variable (a b : z.Reg)
instance : Zero (z.Map a b) := ⟨★(0)⟩
instance : Add (z.Map a b) := ⟨fun x y => ★(x+y)⟩
instance : Neg (z.Map a b) := ⟨fun x => ★(-x)⟩
instance : Sub (z.Map a b) := ⟨fun x y => ★(x-y)⟩

instance : AddCommGroup (z.Map a b) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  zero_add := by standardize; exact zero_add
  add_zero := by standardize; exact add_zero
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  neg_add_cancel := by standardize; exact neg_add_cancel
end

def empty : z.Reg :=
  ⟨★(Shape.empty _), by
    have : z.vol (★(Shape.empty _)) = 0 := by standardize; simp
    trop⟩

@[internal] def pairShape (a b : z.shapes) : z.shapes := ★(a.prod b)

@[implicit_reducible] def pair (a b : z.Reg) : z.Reg :=
  ⟨z.pairShape a.val b.val, by
    have : z.vol (z.pairShape a.val b.val) = z.sz a + z.sz b := by
      standardize; simp
    trop⟩

open Classical in
def focus (a : z.shapes) : z.Reg :=
  if h : z.Active a then ⟨a,h⟩ else z.empty

theorem focus_base {a} (h : z.Active a) : (z.focus a).val = a := by simp [focus,h]

variable {I : NSA.Obj.{0}}

@[internal] def pi₀ (w : I ⟶ᵢ z.shapes) : z.shapes := by
  classical
  exact ★(if _ : Finite I then Shape.pi w else Shape.empty _)

theorem pi_active [sm : z.G.Small I] (w : I ⟶ᵢ z.shapes)
    (h : ∀ i, z.Active (w i)) : z.Active (z.pi₀ w) := by
  have fin := sm.finite
  have l := Scale.sum_approx (G := z.G) (g := fun i => z.vol (w i))
    (f := fun i => z.G.res (z.vol (w i))) (by legal) (fun i => by rtrop [h i])
  have e : hsum (fun i => z.vol (w i)) = z.vol (z.pi₀ w) := by
    standardize with fin
    let := Fintype.ofFinite I
    simp [fin,finsum_eq_sum_of_fintype]
  rtrop

@[internal] def skeleton (w : I → z.Reg) : I ⟶ᵢ z.shapes :=
  opack fun i => (w i).val

@[simp] theorem skeleton_apply [Testable I] (w : I → z.Reg) (hw : Legal w) (i) :
    z.skeleton w i = (w i).val := opack_apply (by legal) _

/-- Product wire for small legal family. -/
def many (w : I → z.Reg) : z.Reg :=
  z.focus (z.pi₀ (z.skeleton w))

theorem many_base [z.G.Small I] (w : I → z.Reg) (hw : Legal w := by legal) :
    (z.many w).val = z.pi₀ (z.skeleton w) := by
  apply z.focus_base (z.pi_active _ fun i => ?_)
  rw [skeleton_apply _ _ hw]
  exact (w i).property

@[legal] theorem legal_many : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @many z I) := by
  legal_intro P I hI t ht w hw
  change Plot fun i => (z.many (w i)).val
  rw [funext fun i => z.many_base _ (hw.legal i)]
  legal

@[legal] theorem legal_map : Legal z.Map := by legal
@[legal] theorem legal_vol : Legal z.vol := by legal
@[legal] theorem legal_sz : Legal z.sz := by legal
@[legal] theorem legal_pair : Legal z.pair := by unfold pair; legal
@[legal] theorem legal_add :
    Legal (fun a b (f g : z.Map a b) => f + g) := by legal
@[legal] theorem legal_zero :
    Legal (fun a b => (0 : z.Map a b)) := by legal
@[legal] theorem legal_sub :
    Legal (fun a b (f g : z.Map a b) => f - g) := by legal
@[legal] theorem legal_neg :
    Legal (fun a b (f : z.Map a b) => -f) := by legal

/-- Turn an internal family of shapes into wires. -/
@[implicit_reducible] def reg (w : I ⟶ᵢ z.shapes) (h : ∀ i, z.Active (w i)) (i : I) :
    z.Reg := ⟨w i,h i⟩

theorem unpack [Testable I] {w : I → z.Reg} (hw : Legal w) :
    ∃ W h, w = z.reg W h := by
  refine ⟨z.skeleton w, fun i => ?_, ?_⟩
  · rw [skeleton_apply _ _ hw]; exact (w i).property
  · exact funext fun i => Subtype.ext (z.skeleton_apply _ hw i).symm
