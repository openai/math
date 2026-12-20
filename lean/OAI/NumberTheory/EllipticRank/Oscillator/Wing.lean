module
public import OAI.NumberTheory.EllipticRank.Oscillator.Molt
public import OAI.NumberTheory.EllipticRank.Oscillator.Medoid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

/-- Addressing with local permutation action on a solid core. -/
structure Wing (p : z.Scope) (n : ℕˢ) where
  short : z.G.Mod n
  key : z.coords ⟶ᵢ Dice n
  core : IPred z.coords
  solid : p.Solid core
  hoist : HPerm (Dice n) ⟶ᵢ HPerm z.coords
  hoist_mul β γ : hoist (β * γ) = hoist β * hoist γ
  core_eq β i : hoist β i ∈ core ↔ i ∈ core
  key_eq β i : i ∈ core → key (hoist β i) = β (key i)
  key_local β γ i : i ∈ core → β (key i) = γ (key i) → hoist β i = hoist γ i

namespace Dice

def tumblerBits {n} (x : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun y i := x i ^^ y i
  invFun y i := x i ^^ y i
  left_inv y := funext fun _ => by simp
  right_inv y := funext fun _ => by simp

@[internal] def tumbler (x : Dice n) : HPerm (Dice n) := ★(tumblerBits x)

@[simp] theorem tumbler_apply (x y : Dice n) : tumbler x y = turn x y := by standardize; rfl

theorem tumbler_mul (x y : Dice n) : tumbler (turn x y) = tumbler x * tumbler y :=
  HEquiv.ext (fun _ => by simp [turn_assoc])

theorem plain_turn (x y : Dice n) (k : ℕˢ) :
    plain (turn x y) k ↔ (plain x k ↔ plain y k) := by
  standardize
  by_cases h : k < n
  · lift k to Fin n using h
    simp only [Fin.val_inj,_root_.forall_eq]
    cases x k <;> cases y k <;> decide
  · simp [show ∀ i : Fin n, i.val ≠ k from fun i => by omega]

end Dice

namespace Wing
variable (w : Wing p n)

@[internal] def tag (k : ℕˢ) : IPred z.coords :=
  let key := w.key
  ★(fun i => ∀ b : Fin n, b.val = k → key i b = false)

theorem mem_tag (k i) : i ∈ w.tag k ↔ plain (w.key i) k := by standardize; rfl

@[simp] theorem hoist_one : w.hoist 1 = 1 := by
  have e := (w.hoist_mul 1 1).symm
  rw [one_mul] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

abbrev belt (β) := p.tint (w.hoist β)

@[legal] theorem legal_belt : Legal w.belt := by unfold belt; legal

@[simp] theorem belt_one : w.belt 1 = 1 := by simp [belt]

theorem belt_mul (β γ) : w.belt (β * γ) = w.belt β * w.belt γ := by
  rw [belt,w.hoist_mul,tint_mul]

def rig : Rig n p.tape where
  short := w.short
  mask k := p.shade (w.tag k)
  xorLane x := w.belt (tumbler x)
  legal_mask := by legal
  legal_lane := by legal
  proj _ := p.shade_proj _
  comm _ _ := p.shade_comm _ _
  xor_mul x y := by rw [tumbler_mul,belt_mul]
  bright x k e := w.solid.slide (w.hoist (tumbler x)) (w.tag k) (w.tag k) fun i hi => by
    rw [mem_tag,mem_tag,w.key_eq _ i hi,tumbler_apply,plain_turn]
    simp [e]
  dark x k e := by
    have h := w.solid.slide (w.hoist (tumbler x)) (w.tag k) (otherSide (w.tag k)) fun i hi => by
      rw [other_mem,mem_tag,mem_tag,w.key_eq _ i hi,tumbler_apply,plain_turn]
      simp [e]
    rw [shade_other] at h
    exact h

/-- Pointwise tight input (in particular, ink). -/
abbrev Seed (p : z.Scope) (n : ℕˢ) :=
  {A : Swatch (Dice n) p.tape // ∀ x, p.Tight (A.val x)}

theorem ink [Testable (Dice n)] (A : Seed p n) : w.rig.Ink A.val where
  shade _ := soft_of_all (fun x => (A.property x).shade_le _)
  lit _ := soft_of_all (fun y => ((A.property y).tint_fix _ (fun _ => rfl)).le)

end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
