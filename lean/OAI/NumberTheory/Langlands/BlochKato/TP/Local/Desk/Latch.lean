module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Slack

/-! # Graph and line needles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Monic graph y-term and constant. -/
structure Latch where
  i : ℕ
  xId : ℕ
  yId : ℕ
  apart : xId ≠ yId
  n : ℕ
  pos : 0 < n
  b : Intpt
  c : Intpt

namespace Latch

variable (g : Latch)

def line (i : ℕ) {x y : ℕ} (hxy : x ≠ y) (c : Intpt) : Latch :=
  ⟨i,x,y,hxy,1,Nat.one_pos,1,c⟩

def graph (i : ℕ) {x y : ℕ} (hxy : x ≠ y) {n : ℕ} (hn : 0 < n) (b : Intpt) : Latch :=
  ⟨i,x,y,hxy,n,hn,b^n,0⟩

abbrev x : Q := (g.i,g.xId)
abbrev y : Q := (g.i,g.yId)

def tail : Film := C (g.b : K) * X g.yId + C (g.c : K)

theorem tail_width : width g.tail g.xId = 0 := by
  apply le_antisymm _ (width_nonneg _ _)
  refine (width_add_le _ _ g.xId).trans ?_
  refine max_le ((width_mul_le _ _ g.xId).trans ?_) ?_
  · simp [width_C,width_X,g.apart]
  · simp [width_C]

def needle : Needle where
  x := g.x
  n := g.n
  pos := g.pos
  z := g.tail
  free := g.tail_width
  good := ((integral_C g.b.prop).mul (integral_X _)).add (integral_C g.c.prop)

@[simp] theorem needle_x : g.needle.x = g.x := rfl
@[simp] theorem needle_i : g.needle.i = g.i := rfl
@[simp] theorem needle_n : g.needle.n = g.n := rfl
@[simp] theorem needle_z : g.needle.z = g.tail := rfl

theorem eqn : g.needle.f + g.tail = X g.xId ^ g.n := sub_add_cancel ..

theorem np : (0:ℝ) < g.n := g.needle.np

end Latch

variable (D : Desk) (g : Latch)

theorem dress_tail : D.dress g.i g.tail ≤ D.top g.y := by
  apply (D.dress_add ..).trans
  refine sup_le ((D.dress_mul ..).trans ?_) ?_
  · rw [D.dress_C,D.dress_X,zero_add]
  · rw [D.dress_C]
    exact D.top_nonneg _

/-- Fee per polynomial, paying degree n on x and one on y. -/
def full := (g.n : ℝ) • D.top g.x + D.top g.y

theorem full_x : (g.n : ℝ) • D.top g.x ≤ D.full g :=
  le_add_of_nonneg_right (D.top_nonneg _)

theorem full_y : D.top g.y ≤ D.full g :=
  le_add_of_nonneg_left (smul_nonneg g.np.le (D.top_nonneg _))

theorem full_nonneg : 0 ≤ D.full g := (D.top_nonneg g.y).trans (D.full_y g)

theorem full_dress : D.dress g.i g.needle.f ≤ D.full g :=
  le_sup_left.trans ((D.dress_both g.needle).trans (add_le_add le_rfl (D.dress_tail g)))

variable {D} {S : Type} [AddCommGroup S] [Module ℝ S] [Lattice S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S] {F : Shape D.B S}

namespace Can

variable (hf : F.Regular)
include hf

/-- From a tariff through powers. -/
theorem root {i : ℕ} {f : Film} {n : ℕ} (hn : 0 < n) (hint : Integral f)
    {c : D.U} {s : S}
    (h : Can F i (f^n) ((n:ℝ) • c) ((n:ℝ) • s)) :
    Can F i f c s := by
  obtain ⟨k,_,h⟩ := h.get
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply Tariff.can_of hf (k := k/n)
  refine ⟨hint,?_⟩
  intro r hr
  have ht := div_nonneg hr hp.le
  have hm := (D.T_pow i hint ht n).symm.move hf (h.move ht)
  rwa [div_mul_cancel₀ _ hp.ne',smul_add,smul_smul,div_mul_cancel₀ _ hp.ne',
    smul_smul,smul_smul,div_mul_cancel₀ _ hp.ne',div_mul_eq_mul_div,
    mul_div_assoc, mul_smul, ← smul_add r c ((k/(n:ℝ)) • D.H i)] at hm

theorem tail {s : S}
    (hy : Can F g.i (X g.yId) (D.full g) s)
    (hc : g.c = 0 ∨ Can F g.i 1 (D.full g) s) :
    Can F g.i g.tail (D.full g) s := by
  unfold Latch.tail
  apply (hy.mul_scalar hf g.b.prop).add hf
  rcases hc with h|h
  · rw [h]
    simp only [ZeroMemClass.coe_zero,map_zero]
    exact zero hf ..
  · simpa using h.mul_scalar hf g.c.prop

end Can
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
