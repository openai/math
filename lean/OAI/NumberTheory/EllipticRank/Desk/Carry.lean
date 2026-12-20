module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {G H : Scale}

/-- Agreement of a residue element above with one below. -/
def Carry (x : H.R) (a : G.R) : Prop := x.val =ₐ[G.v] a.val

namespace Carry

variable {x y : H.R} {a b : G.R}

lemma sub (p : Carry x a) (q : Carry y b) : Carry (x-y) (a-b) := by
  unfold Carry; rw [Scale.R.val_sub,Scale.R.val_sub]
  change _ - _ ≺ₐ[_] 1
  rw [sub_sub_sub_comm]
  exact Scale.Tiny.sub p q

lemma add (p : Carry x a) (q : Carry y b) : Carry (x+y) (a+b) := by
  unfold Carry; rw [Scale.R.val_add,Scale.R.val_add]
  change _ - _ ≺ₐ[_] 1
  rw [add_sub_add_comm]
  exact Scale.Tiny.add p q

lemma mul (p : Carry x a) (q : Carry y b) : Carry (x*y) (a*b) := by
  unfold Carry at *
  have : x.val*y.val =ₐ[G.v] a.val*y.val := by
    change _ - _ ≺ₐ[_] 1; rw [←sub_mul]; rtrop
  have : a.val*y.val =ₐ[G.v] a.val*b.val := by
    change _ - _ ≺ₐ[_] 1; rw [←mul_sub]; rtrop
  rtrop

lemma res (le : G ≤ H) {r : ℝˢ} (hr : G.Mod r) :
    Carry (H.res r) (G.res r) := by unfold Carry; rtrop

lemma one : Carry (1 : H.R) (1 : G.R) := by unfold Carry; rtrop
lemma zero : Carry (0 : H.R) (0 : G.R) := by unfold Carry; rtrop
lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    Carry (ofNat(n) : H.R) (ofNat(n) : G.R) := by unfold Carry; rtrop

lemma tiny (p : Carry x a) (h : G.Tiny x.val) : a = 0 := by unfold Carry at *; rtrop

lemma mono (p : Carry x a) (q : Carry y b) (h : x ≤ y) : a ≤ b := by
  unfold Carry at *; rtrop

lemma transit {L : Scale} {c : L.R} (le : L ≤ G) (p : Carry x a) (q : Carry a c) :
    Carry x c := by unfold Carry at *; rtrop

lemma div (p : Carry x a) (q : Carry y b) (h : b ≠ 0) : Carry (x / y) (a / b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply p.mul
  unfold Carry at *
  rw [Scale.R.val_inv, Scale.R.val_inv]
  change _ - _ ≺ₐ[_] 1
  rw [inv_sub_inv (by rtrop) (by rtrop)]
  rtrop

end Carry
end OAI.NumberTheory.EllipticRank.Desk
