module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRekey

/-!
# Rotating three-coordinate arrays

A coding detail for regrouping products (direct sums) of cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open Key

/-- Rotate `((x,y),z)` to `((y,z),x)`: coordinate map. -/
def spin (k : Key) : Key :=
  if bit k = 0 then
    if bit (pop k) = 0 then pushBit 1 (pop (pop k))
    else pushBit 0 (pushBit 0 (pop (pop k)))
  else pushBit 0 (pushBit 1 (pop k))

theorem spin3 (k : Key) : spin (spin (spin k)) = k := by
  cases k using Key.cases
  · rename_i k; cases k using Key.cases <;> rfl
  · rfl

def spinEmb : Key ↪ Key :=
  ⟨spin, Function.LeftInverse.injective (g := spin ∘ spin) spin3⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem spinEmb_add (k : Key) {l : Key} (hl : l.2 = 0) :
    spinEmb (k+l) = spinEmb k + l := by
  change spin (k+l) = spin k + l
  obtain ⟨u,U⟩ := k
  obtain ⟨v,V⟩ := l
  change V = 0 at hl
  subst V
  simp only [Prod.mk_add_mk, add_zero, spin, bit, pop, pushBit]
  split_ifs <;> simp

variable {S : PP Mat}

/-- Rotate `((x,y),z)` to `((y,z),x)`. -/
def rot (X : Cut S) : Cut S := rekey spinEmb X

set_option backward.isDefEq.respectTransparency.types false in
theorem mem_rot {X : Cut S} {x y z : Pt S} :
    pair (pair y z) x ∈ rot X ↔ pair (pair x y) z ∈ X := by
  classical
  obtain ⟨a,e,p,rfl⟩ := X.exists_place
  rw [rot, rekey_place, mem_place, mem_place]
  simp only [Pt.ext_iff]
  have surj : Function.Surjective spinEmb := fun k => ⟨_, spin3 k⟩
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [surj.forall]
  simp only [Frame.pack_apply, Frame.rekey_apply, spinEmb.injective.eq_iff]
  refine forall_congr' fun k => ?_
  cases k using Key.cases
  · rename_i k; cases k using Key.cases <;> rfl
  · rfl

theorem rot_prod (X Y Z : Cut S) :
    rot ((X.prod Y).prod Z) = (Y.prod Z).prod X := by
  apply ext_pair
  intro yz x
  cases yz using pair_induction
  simp only [mem_rot, pair_mem_prod]
  exact and_assoc.trans and_comm
