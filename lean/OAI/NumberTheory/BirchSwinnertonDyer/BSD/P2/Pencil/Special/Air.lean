module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Reduction at a nonarchimedean absolute place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special

open scoped Classical

/-- Residue field. Total reduction function; no interface outside integral elements. -/
structure Air (v : AbsPlace) where
  nonarch : ¬ v.IsArch
  k : Type
  [field : Field k]
  red : Qbar → k
  zero : red 0 = 0
  one : red 1 = 1
  add {x y} (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : red (x+y) = red x + red y
  mul {x y} (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : red (x*y) = red x * red y
  vanishes {x} (hx : v.abs x ≤ 1) : red x = 0 ↔ v.abs x < 1
  onto (a : k) : ∃ x, v.abs x ≤ 1 ∧ red x = a

namespace Air

attribute [instance] field

variable {v : AbsPlace}

open IsLocalRing in
lemma exists_of (h : ¬ v.IsArch) : Nonempty (Air v) := by
  let val : Valuation Qbar NNReal := {
    toFun x := ⟨v.abs x, v.abs.nonneg _⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_mul' _ _ := Subtype.ext (map_mul _ _ _)
    map_add_le_max' _ _ := AbsPlace.nonarch h _ _
  }
  let R := val.valuationSubring
  let f := residue R
  let g (x : Qbar) := if hx : x ∈ R then f ⟨x,hx⟩ else 0
  have eq (x : R) : g x = f x := _root_.dite_eq_left x.prop
  exact ⟨{
    nonarch := h
    k := ResidueField R
    red := g
    zero := (eq 0).trans (map_zero f)
    one := (eq 1).trans (map_one f)
    add {x y} hx hy := by
      rw [eq ⟨x,hx⟩, eq ⟨y,hy⟩, ← map_add]; exact eq (⟨x,hx⟩ + ⟨y,hy⟩)
    mul {x y} hx hy := by
      rw [eq ⟨x,hx⟩, eq ⟨y,hy⟩, ← map_mul]; exact eq (⟨x,hx⟩ * ⟨y,hy⟩)
    vanishes {x} hx := by
      rw [eq ⟨x,hx⟩, residue_eq_zero_iff]
      exact val.mem_maximalIdeal_iff _
    onto a := by
      obtain ⟨x,hx⟩ := residue_surjective a
      exact ⟨x,x.prop,(eq x).trans hx⟩
  }⟩

variable (A : Air v) {x y : Qbar}

lemma unit (hx : v.abs x ≤ 1) : A.red x ≠ 0 ↔ v.abs x = 1 := by
  rw [Ne, A.vanishes hx, not_lt]
  exact ⟨hx.antisymm, fun h ↦ h.ge⟩

include A in
lemma ok_add (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : v.abs (x+y) ≤ 1 :=
  (AbsPlace.nonarch A.nonarch x y).trans (max_le hx hy)

lemma ok_mul (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : v.abs (x*y) ≤ 1 :=
  (map_mul v.abs _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) hx) hy)

lemma pow (hx : v.abs x ≤ 1) (n : ℕ) : A.red (x^n) = (A.red x)^n := by
  induction n with
  | zero => simp [A.one]
  | succ n ih =>
    have hp : v.abs (x^n) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) hx
    rw [pow_succ, A.mul hp hx, ih, pow_succ]

open Polynomial in
instance : Infinite A.k := by
  refine ⟨fun h ↦ ?_⟩
  let := Fintype.ofFinite A.k
  let n := Fintype.card A.k
  have hlo : 1 < n := Fintype.one_lt_card
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X^n - (X + C (1 : Qbar))) (by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast (by omega : n ≠ 0)
    · rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hlo)
  rw [IsRoot.def, eval_sub, eval_pow, eval_add, eval_X, eval_C, sub_eq_zero] at hx
  have ok : v.abs x ≤ 1 := by
    by_contra! he
    have := AbsPlace.nonarch A.nonarch x 1
    rw [← hx, map_pow, map_one, max_eq_left he.le] at this
    exact this.not_gt (by simpa using pow_lt_pow_right₀ he hlo)
  have e := A.pow ok n
  rw [hx, A.add ok (map_one v.abs).le, A.one,
    show A.red x ^ n = A.red x from FiniteField.pow_card _] at e
  simp at e

variable {ι : Type*}

include A in
lemma ok_sum (s : Finset ι) (f : ι → Qbar) (hf : ∀ i, v.abs (f i) ≤ 1) :
    v.abs (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x ↦ v.abs x ≤ 1) (fun _ _ ↦ A.ok_add) (by simp) (fun i _ ↦ hf i)

lemma sum (s : Finset ι) (f : ι → Qbar) (hf : ∀ i, v.abs (f i) ≤ 1) :
    A.red (∑ i ∈ s, f i) = ∑ i ∈ s, A.red (f i) := by
  induction s using Finset.induction with
  | empty => exact A.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, A.add (hf _) (A.ok_sum s f hf), ih, Finset.sum_insert hi]

open PowerSeries

def series (s : Qbar⟦X⟧) : A.k⟦X⟧ :=
  PowerSeries.mk (fun j ↦ A.red (coeff j s))

lemma cf (s : Qbar⟦X⟧) (j : ℕ) : coeff j (A.series s) = A.red (coeff j s) :=
  coeff_mk ..

variable {s t : Qbar⟦X⟧}

lemma series_mul (hs : ∀ i, v.abs (PowerSeries.coeff i s) ≤ 1)
    (ht : ∀ i, v.abs (PowerSeries.coeff i t) ≤ 1) :
    A.series (s*t) = A.series s * A.series t := by
  ext i
  simp only [A.cf, coeff_mul]
  rw [A.sum _ _ (fun _ ↦ ok_mul (hs _) (ht _))]
  exact Finset.sum_congr rfl (fun _ _ ↦ A.mul (hs _) (ht _))

/-! ### Reduction of vector spaces in a coordinate lattice -/

def Int (v : AbsPlace) (x : ι → Qbar) : Prop := ∀ i, v.abs (x i) ≤ 1

def bar (x : ι → Qbar) : ι → A.k := fun i ↦ A.red (x i)

lemma bar_onto (z : ι → A.k) : ∃ x, Int v x ∧ A.bar x = z := by
  choose x ok hx using fun i ↦ A.onto (z i)
  exact ⟨x,ok,funext hx⟩

lemma bar_add {x y : ι → Qbar} (hx : Int v x) (hy : Int v y) :
    A.bar (x+y) = A.bar x + A.bar y := funext fun i ↦ A.add (hx i) (hy i)

lemma bar_smul {x : ι → Qbar} (hx : Int v x) {a : Qbar} (ha : v.abs a ≤ 1) :
    A.bar (a • x) = A.red a • A.bar x := funext fun i ↦ A.mul ha (hx i)

def fiber (V : Submodule Qbar (ι → Qbar)) : Submodule A.k (ι → A.k) where
  carrier := {z | ∃ x ∈ V, Int v x ∧ A.bar x = z}
  zero_mem' := ⟨0,V.zero_mem,fun _ ↦ (map_zero v.abs).trans_le zero_le_one, funext fun _ ↦ A.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,ix,rfl⟩ ⟨y,hy,iy,rfl⟩
    exact ⟨_, V.add_mem hx hy, fun i ↦ A.ok_add (ix i) (iy i), A.bar_add ix iy⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,ix,rfl⟩
    obtain ⟨a,ia,rfl⟩ := A.onto c
    exact ⟨_, V.smul_mem a hx, fun i ↦ ok_mul ia (ix i), A.bar_smul ix ia⟩

variable [Fintype ι]

private lemma pivot (V : Submodule Qbar (ι → Qbar)) (h : V ≠ ⊥) (v : AbsPlace) :
    ∃ x ∈ V, Int v x ∧ ∃ i, x i = 1 := by
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ v.abs (x i))
    ⟨j,Finset.mem_univ _⟩
  have pos : 0 < v.abs (x i) := (v.abs.pos hj).trans_le (hi j (Finset.mem_univ j))
  refine ⟨_, V.smul_mem (x i)⁻¹ hx, fun k ↦ ?_, i, inv_mul_cancel₀ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ pos, mul_one]
    exact hi k (Finset.mem_univ k)
  · exact fun he ↦ pos.ne' (by rw [he,map_zero])

open Module

lemma fiber_dim (V : Submodule Qbar (ι → Qbar)) :
    finrank Qbar V ≤ finrank A.k (A.fiber V) := by
  induction hr : finrank Qbar V using Nat.strong_induction_on generalizing V with
  | _ r ih =>
    by_cases h : V = ⊥
    · rw [← hr, h, finrank_bot]; exact Nat.zero_le _
    obtain ⟨x,hx,ix,i,he⟩ := pivot V h v
    let f := (LinearMap.proj i).domRestrict V
    let W := f.ker.map V.subtype
    have w (y : ι → Qbar) (hy : y ∈ W) : y ∈ V ∧ y i = 0 := by
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z.prop,LinearMap.mem_ker.mp hz⟩
    have lower : W < V := lt_of_le_not_ge
      (fun y hy ↦ (w y hy).1) (fun le ↦ one_ne_zero (he.symm.trans (w x (le hx)).2))
    have lower' : A.fiber W < A.fiber V := by
      apply lt_of_le_not_ge
      · rintro _ ⟨y,hy,h⟩; exact ⟨y,lower.le hy,h⟩
      · intro le
        obtain ⟨y,hy,-,eq⟩ := le (show A.bar x ∈ A.fiber V from ⟨x,hx,ix,rfl⟩)
        have e : A.red (y i) = A.red (x i) := congrFun eq i
        rw [(w y hy).2, he, A.zero, A.one] at e
        exact zero_ne_one e
    have := ih _ ((Submodule.finrank_lt_finrank_of_lt lower).trans_eq hr) W rfl
    have := Submodule.finrank_lt_finrank_of_lt lower'
    have := f.finrank_range_add_finrank_ker
    have := Submodule.finrank_le f.range
    rw [finrank_self] at this
    have : finrank Qbar W = finrank Qbar f.ker := V.finrank_map_subtype_eq _
    omega

include A in
lemma ok_sub (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : v.abs (x-y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact A.ok_add hx (by rwa [AbsoluteValue.map_neg])

lemma sub (hx : v.abs x ≤ 1) (hy : v.abs y ≤ 1) : A.red (x-y) = A.red x - A.red y := by
  rw [eq_sub_iff_add_eq, ← A.add (A.ok_sub hx hy) hy, sub_add_cancel]

/-- Elementary Nakayama. -/
lemma fill (P : (ι → Qbar) → Prop)
    (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ x a, P x → v.abs a ≤ 1 → P (a • x))
    (hit : ∀ z, ∃ y, Int v y ∧ P y ∧ A.bar y = z)
    (x : ι → Qbar) (hx : Int v x) : P x := by
  suffices ∀ T : Finset ι, ∀ x : ι → Qbar, Int v x →
      ∃ y, Int v y ∧ P y ∧ A.bar y = A.bar x ∧ ∀ j ∈ T, y j = x j by
    obtain ⟨y,-,hy,-,he⟩ := this Finset.univ x hx
    exact (funext fun j ↦ he j (Finset.mem_univ _)) ▸ hy
  intro T
  induction T using Finset.induction with
  | empty =>
    intro x _
    obtain ⟨y,iy,py,hy⟩ := hit (A.bar x)
    exact ⟨y,iy,py,hy,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨p,ip,pp,hp,ep⟩ := ih (fun j ↦ if j = i then 1 else 0) (by
      intro j; dsimp; split <;> simp)
    have unit : v.abs (p i) = 1 := by
      apply (A.unit (ip i)).mp
      have := congrFun hp i
      simp only [bar, ite_true, A.one] at this
      rw [this]; exact one_ne_zero
    have ne : p i ≠ 0 := by intro e; simp [e] at unit
    intro z iz
    obtain ⟨y,iy,py,hy,ey⟩ := ih z iz
    let a := (z i - y i) / p i
    have ia : v.abs a < 1 := by
      rw [map_div₀, unit, div_one, ← A.vanishes (A.ok_sub (iz i) (iy i)),
        A.sub (iz i) (iy i), sub_eq_zero]
      exact congrFun hy.symm i
    have ok : Int v (a • p) := fun j ↦ ok_mul ia.le (ip j)
    refine ⟨y + a • p, fun j ↦ A.ok_add (iy j) (ok j), add _ _ py (scale _ _ pp ia.le), ?_, ?_⟩
    · rw [A.bar_add iy ok, hy, A.bar_smul ip ia.le, (A.vanishes ia.le).mpr ia,
        zero_smul, add_zero]
    · intro j hj
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [div_mul_cancel₀ _ ne, add_sub_cancel]
      · rw [ey _ hj, ep _ hj, _root_.ite_eq_right (ne_of_mem_of_not_mem hj hi), mul_zero, add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Air
