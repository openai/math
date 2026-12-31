module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Bose.TestOps
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import Mathlib.Data.Nat.Choose.Sum

/-! # Elementary calculus of taps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


structure Stage (E K : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] where
  p : Price E K
  τ : Tariff K
  b : ℝ
  pos : 0 < b
  law : p.Law τ
  sheet : p.SheetLaw τ
  flat : p.FlatGap τ
  na : τ.side = 0

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K]
  {A : Type} [CommRing A] [Algebra K A]

def Taps (σ : Stage E K) (s : Back E K A) (x : Sheet E A)
    (y : A) (e : AffineEnd E) : Prop :=
  Free σ.p s x (tap σ.b e y)

namespace Stage
variable (σ : Stage E K)


theorem local_under (s : Back E K A)
    {α β} [Countable α] [Countable β] (z : E)
    {F : SFormat E α} {G : SFormat E β}
    (hF : F.fmt = .single z) (hG : G.fmt = .single z)
    {v : α → A} {w : β → A}
    (M : β → α → K) (t : β → Finset α)
    (hw : ∀ j, w j = ∑ i ∈ t j, M j i • v i)
    (hc : ∀ j i, i ∈ t j → σ.τ.charge (M j i) + G.score j ≤ (F.score i : WithBot ℝ)) :
    Under σ.p s (.mk G w) (.mk F v) := by
  classical
  suffices ∀ (d : Back E K A), bill σ.p d (.mk G w) ≤ bill σ.p d (.mk F v) by
    intro r
    rw [mul_comm _ r, mul_comm (Sheet.mk F v), ← bill_adjoin, ← bill_adjoin]
    exact this _
  intro d
  induction d using Sheet.inductionOn with
  | mk B g =>
    rw [bill, bill, Back.applyTo, Back.applyTo, Sheet.zipWith_comm,
      Sheet.zipWith_comm _ (.mk F v), Sheet.zipWith_mk, Sheet.zipWith_mk,
      σ.sheet.cost_mk, σ.sheet.cost_mk]
    let N : Matrix β α K := fun j i => if i ∈ t j then M j i else 0
    have eq : (fun j : β × _ => g j.2 (w j.1)) =
        act N (fun i => g i.2 (v i.1)) := by
      ext ⟨j, k⟩
      simp [hw, act, N]
      rw [finsum_eq_sum_of_support_subset _ (s := t j)]
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
      · intro i hi; by_contra! ni; exact hi (ite_eq_right ni)
    rw [eq]
    refine (σ.sheet.matrix_le σ.na z B.fmt
      (by rw [SFormat.prod_fmt, hF]) (by rw [SFormat.prod_fmt, hG]) _ N 0 ?_ ?_).trans ?_
    · intro j k
      refine (t j).finite_toSet.subset fun i hi => ?_
      by_contra! ni
      exact hi (by simp [N, show i ∉ t j from ni])
    · intro i j k _
      simp only [N, SFormat.prod_score, WithBot.coe_add, ← add_assoc, add_zero]
      split_ifs with h
      · gcongr; exact hc _ _ h
      · simp
    · simp

theorem single_under (s : Back E K A)
    {α β} [Countable α] [Countable β] (z : E)
    {F : SFormat E α} {G : SFormat E β}
    (hF : F.fmt = .single z) (hG : G.fmt = .single z)
    {v : α → A} {w : β → A} (f : β → α)
    (hw : ∀ j, w j = v (f j))
    (hc : ∀ j, G.score j ≤ F.score (f j)) :
    Under σ.p s (.mk G w) (.mk F v) := by
  refine σ.local_under s z hF hG (fun _ _ => 1) (fun j => {f j}) (by simp [hw]) ?_
  simpa using hc


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem single_pair {α β : Type} (z : E) :
    (Format.single (α := α) z).prod (Format.single (α := β) z) = .single z := by
  ext y ⟨a, b⟩ ⟨c, d⟩
  simp [imp_and]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem single_triv (z : E) :
    (SFormat.triv : SFormat E Unit).fmt = .single z :=
  Format.ext fun _ _ _ => iff_of_true trivial (fun _ => rfl)

theorem tap_del (s : Back E K A) (y : A) (e : AffineEnd E) :
    Under σ.p s 1 (tap σ.b e y) := by
  rw [Sheet.one_def, Sheet.singleton, tap]
  exact σ.single_under s _ rfl (single_triv _) (fun _ => 0)
    (fun _ => (pow_zero _).symm) (fun _ => by simp)

theorem tap_self (s : Back E K A) (y : A) (e : AffineEnd E) :
    Taps σ s (tap σ.b e y) y e := by
  rw [Taps, Free, tap, Sheet.mk_mul]
  exact σ.single_under s _ rfl (single_pair _) (fun j => j.1+j.2)
    (fun _ => (pow_add ..).symm) (fun _ => by simp [add_mul])

theorem charge_nat (n : ℕ) : σ.τ.charge n ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (σ.τ.charge_add_nonarch σ.na ..).trans (max_le ih (by simp))


end Stage

namespace Taps

variable {σ : Stage E K} {s : Back E K A} {x : Sheet E A} {y z : A} {e : AffineEnd E}

theorem free (h : Taps σ s x y e) : Free σ.p s x (tap σ.b e y) := h

theorem right (h : Taps σ s x y e) (u : Sheet E A) : Taps σ s (x*u) y e := h.free.right _
theorem left (h : Taps σ s x y e) (u : Sheet E A) : Taps σ s (u*x) y e := h.free.left _

set_option backward.isDefEq.respectTransparency.types false in
theorem add (h : Taps σ s x y e) (g : Taps σ s x z e) : Taps σ s x (y+z) e := by
  apply (h.free.mul g.free).of_under
  simp only [tap, Sheet.mk_mul]
  let emb (j : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun i => (i, j-i), fun _ _ he => congrArg Prod.fst he⟩
  refine σ.local_under s _ (Stage.single_pair _) rfl
    (fun j i => j.choose i.1) (fun j => (Finset.range (j+1)).map (emb j)) ?_ ?_
  · intro j
    rw [Finset.sum_map, add_pow]
    exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]; rfl
  · intro j _ hi'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
    have : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [emb, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le this]
    exact add_le_of_nonpos_left (σ.charge_nat _)


theorem mono (h : Taps σ s x y e) {d : AffineEnd E}
    (he : d.1 = e.1) (hd : d.2 ≤ e.2) : Taps σ s x y d := by
  apply h.free.of_under
  rw [tap, tap, he]
  refine σ.single_under s _ rfl rfl id (fun _ => rfl) ?_
  intro j
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd σ.pos.le) (by positivity)

theorem mul {a : E} {b c : ℝ} (h : Taps σ s x y (a, b)) (g : Taps σ s x z (a, c)) :
    Taps σ s x (y*z) (a, b+c) := by
  apply (h.free.mul g.free).of_under
  simp only [tap, Sheet.mk_mul]
  exact σ.single_under s _ (Stage.single_pair _) rfl (fun j => (j, j))
    (fun _ => mul_pow ..) (by simp [add_div, mul_add])

theorem pow (h : Taps σ s x y e) (n : ℕ) : Taps σ s x (y^n) (e.1, n*e.2) := by
  apply h.free.of_under
  simp only [tap]
  exact σ.single_under s _ rfl rfl (fun j => n*j)
    (fun _ => (pow_mul ..).symm) (by intro; simp; exact le_of_eq (by ring))

theorem charge_pow {c : K} {d : ℝ} (hc : σ.τ.charge c ≤ ↑d) (n : ℕ) :
    σ.τ.charge (c^n) ≤ ↑(n*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, σ.τ.charge_mul, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add]
    exact add_le_add ih hc

theorem scalar {c : K} (hc : σ.τ.charge c ≤ ↑(-e.2/σ.b)) :
    Taps σ s x (algebraMap K A c) e := by
  apply Free.one.of_under
  rw [Sheet.one_def, Sheet.singleton, tap]
  refine σ.local_under s _ (Stage.single_triv _) rfl (fun j _ => c^j) (fun _ => {()})
    (by simp [Algebra.smul_def]) ?_
  intro j _ _
  refine (add_le_add (charge_pow hc j) le_rfl).trans ?_
  rw [← WithBot.coe_add, neg_div]
  simp

theorem zero : Taps σ s x 0 e := by
  rw [← map_zero (algebraMap K A)]
  exact scalar (by simp)

theorem smul (h : Taps σ s x y e) {c : K} {d : ℝ}
    (hc : σ.τ.charge c ≤ ↑(-d/σ.b)) : Taps σ s x (c • y) (e.1, e.2+d) := by
  rw [Algebra.smul_def, mul_comm]
  exact mul h (scalar hc)

theorem neg (h : Taps σ s x y e) : Taps σ s x (-y) e := by
  simpa using h.smul (c := -1) (d := 0) (by simp)

theorem sub (h : Taps σ s x y e) (g : Taps σ s x z e) : Taps σ s x (y-z) e := by
  rw [sub_eq_add_neg]; exact h.add g.neg

private def subgroup (σ : Stage E K) (s : Back E K A) (x : Sheet E A) (e : AffineEnd E) :
    AddSubgroup A where
  carrier := {y | Taps σ s x y e}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem zsmul (h : Taps σ s x y e) (n : ℤ) : Taps σ s x (n • y) e :=
  (subgroup σ s x e).zsmul_mem h _

theorem sum {ι} {t : Finset ι} {f : ι → A} (h : ∀ i ∈ t, Taps σ s x (f i) e) :
    Taps σ s x (∑ i ∈ t, f i) e :=
  (subgroup σ s x e).sum_mem h

end Taps
end OAI.NumberTheory.Langlands.Bose
