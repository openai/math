module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Copies amplifying a slot to a full-width wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

namespace Imprint

def stack (S : Space) (x : S.pred Mat.one) : (d : ℕ) → S.pred (bundle d)
  | 0 => x
  | d+1 => S.prod x (stack S x d)

variable (x y : S.pred Mat.one)

theorem stack_top (S : Space) (d) : stack S ⊤ d = ⊤ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change S.prod ⊤ (stack S ⊤ d) = ⊤
    rw [ih, S.prod_top_top]

theorem stack_sup (d) : stack S (x ⊔ y) d = stack S x d ⊔ stack S y d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change S.prod (x ⊔ y) (stack S (x ⊔ y) d) =
      S.prod x (stack S x d) ⊔ S.prod y (stack S y d)
    rw [S.prod_sup_prod, ih]

theorem stack_mono {x y : S.pred Mat.one} (h : x ≤ y) (d) :
    stack S x d ≤ stack S y d := by
  rw [← sup_eq_right, ← stack_sup, sup_eq_right.mpr h]

theorem sp_stack (w : S.Window) {x y : S.pred Mat.one} (h : w.sp x ≤ w.sp y) (d) :
    w.sp (stack S x d) ≤ w.sp (stack S y d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change w.sp (S.prod x (stack S x d)) ≤ w.sp (S.prod y (stack S y d))
    rw [w.sp_prod, w.sp_prod]
    exact w.dst.prod_mono h ih

theorem stack_smul (g : Sym) (d) :
    stack S (g • x) d = g • stack S x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change S.prod (g • x) (stack S (g • x) d) = g • S.prod x (stack S x d)
    rw [ih]
    exact ((S.rename g).app_prod x _).symm

theorem len_stack (d) :
    S.len (stack S x d) = ↑(d+1 : ℕ) * S.len x := by
  induction d with
  | zero => norm_num; rfl
  | succ d ih =>
    change S.len (S.prod x (stack S x d)) = _
    rw [S.len.prod, Nat.cast_add (d+1), ih, Nat.cast_one,
      add_mul, one_mul, add_comm]

theorem gauge_stack (h : S.Gauge) (d) :
    h (stack S x d) = ↑(d+1 : ℕ) * h x := by
  induction d with
  | zero => norm_num; rfl
  | succ d ih =>
    change h (S.prod x (stack S x d)) = _
    rw [h.add, Nat.cast_add (d+1), ih, Nat.cast_one,
      add_mul, one_mul, add_comm]

def towerTerm {V : Mat → Type} (x : V Mat.one) : (d : ℕ) → PPTerm V (bundle d)
  | 0 => .var x
  | d+1 => .inf (.pre bip.fst (.var x)) (.pre bip.snd (towerTerm x d))

theorem towerTerm_eval {V : Mat → Type} (e : ∀ {a}, V a → S.pred a) (x : V Mat.one) (d) :
    (towerTerm x d).eval e = stack S (e x) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [stack, ← ih]
    rfl

namespace PacketName
variable (p : PacketName)

def pack : Pack := ⟨p.n + 2, p.copy⟩
@[simp] theorem pack_wire : p.pack.wire = p.wire := rfl
theorem pack_smul (g : Sym) : (g • p).pack = g • p.pack := rfl

theorem size_eq : p.pack.size = p.width := by
  change ↑(p.n + 2 : ℕ) = (p.n : ℝ) + 2
  norm_cast

theorem width_pos : 0 < p.width := p.size_eq ▸ p.pack.size_pos

def fill (x : S.pred Mat.one) : S.pred p.shape :=
  stack S x (p.n + 1)

theorem fill_top : p.fill (S := S) ⊤ = ⊤ := stack_top ..
theorem fill_sup : p.fill (x ⊔ y) = p.fill x ⊔ p.fill y := stack_sup ..
theorem fill_mono {x y : S.pred Mat.one} (h : x ≤ y) : p.fill x ≤ p.fill y := stack_mono h _
theorem fill_sp (w : S.Window) {x y : S.pred Mat.one} (h : w.sp x ≤ w.sp y) :
    w.sp (p.fill x) ≤ w.sp (p.fill y) := sp_stack w h _
theorem fill_smul (g : Sym) : p.fill (g • x) = g • p.fill x := stack_smul ..

theorem len_fill : S.len (p.fill x) = p.width * S.len x := by
  rw [← p.size_eq]
  exact len_stack x (p.n + 1)

theorem gauge_fill (h : S.Gauge) : h (p.fill x) = ENNReal.ofReal p.width * h x := by
  rw [← p.size_eq, Pack.size, ENNReal.ofReal_natCast]
  exact gauge_stack x h (p.n + 1)

theorem full (S : Space) : S.len (⊤ : S.pred p.shape) = p.width := by
  rw [← p.fill_top, len_fill, S.len_one, mul_one]

end PacketName
end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
