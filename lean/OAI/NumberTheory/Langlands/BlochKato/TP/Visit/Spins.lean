module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Scale

/-!
# Spinning one axis gives the geometry of unary clips.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Finsupp Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- A twist of one axis in a high box, where that axis starts at width one. -/
structure Spins (b : ℕ → ℝ) (x : ℕ) (f : Pin → ℕ →₀ Pole K) : Prop where
  step v : f v = f 0 + single x (Pole.pin K v)
  high : BoxHigh b (f 0)
  axis : boxWidth b (f 0) x = 1

variable {b : ℕ → ℝ} {x : ℕ}

theorem vol_nonneg (bp : ∀ i, 0 < b i) (d : ℕ →₀ Pole K) : 0 ≤ boxVol b d :=
  finprod_nonneg fun i => div_nonneg (le_max_right _ _) (bp i).le

theorem vol_prod (bp : ∀ i, 0 < b i) (d : ℕ →₀ Pole K) {s : Finset ℕ} (hs : d.support ⊆ s) :
    boxVol b d = ∏ i ∈ s, max (boxWidth b d i) 0 / b i := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun i h => hs (mem_support_iff.mpr ?_)
  intro e
  apply h
  change max (boxWidth b d i) 0 / b i = 1
  rw [boxWidth,e,map_zero,add_zero,max_eq_left (bp i).le,div_self (bp i).ne']

theorem vol_axis (bp : ∀ i, 0 < b i) {d v : ℕ →₀ Pole K} {r : ℝ} (n : 0 ≤ r)
    (w : boxWidth b v x = r * boxWidth b d x)
    (o : ∀ i, i ≠ x → boxWidth b v i = boxWidth b d i) :
    boxVol b v = r * boxVol b d := by
  let s := insert x (v.support ∪ d.support)
  have p : x ∈ s := Finset.mem_insert_self ..
  have hv : v.support ⊆ s := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hd : d.support ⊆ s := Finset.subset_union_right.trans (Finset.subset_insert ..)
  rw [vol_prod bp v hv, vol_prod bp d hd,
    ← s.mul_prod_erase _ p, ← s.mul_prod_erase _ p, ← mul_assoc]
  congr 1
  · rw [w, ← mul_div_assoc, mul_max_of_nonneg _ _ n, mul_zero]
  · exact Finset.prod_congr rfl fun i hi => by rw [o i (Finset.mem_erase.mp hi).1]

namespace Spins

variable {f : Pin → ℕ →₀ Pole K} (s : Spins b x f)
include s

theorem mono : Monotone f := by
  intro u v l
  rw [s.step u, s.step v]
  exact add_le_add le_rfl (single_le_single.mpr (by simpa using l))

theorem sub (v p) : f (v-p) = f v - single x (Pole.pin K p) := by
  rw [s.step (v-p), s.step v, map_sub, single_sub, add_sub_assoc]

theorem width (v) : boxWidth b (f v) x = span v := by
  rw [s.step v, span, ← s.axis]
  simp [boxWidth, add_assoc]

theorem off (v i) (ne : i ≠ x) : boxWidth b (f v) i = boxWidth b (f 0) i := by
  rw [s.step v]
  simp [boxWidth, ne]

theorem above {v} (p : 0 ≤ span v) : BoxHigh b (f v) := by
  intro i
  by_cases h : i = x
  · rwa [h, s.width]
  · rw [s.off _ _ h]
    exact s.high i

theorem split {v u p} (c : Clip v u p) :
    BoxSplit b x (Pole.pin K (v-u)) (Pole.pin K p) (f v) (f u)
      (f v - single x (Pole.pin K p)) where
  high := s.above c.pos.le
  v_eq := by rw [← sub_eq_iff_eq_add, ← s.sub, sub_sub_cancel]
  w_eq := rfl
  inf := by rw [← Pole.pin_inf, c.off,map_zero]
  width := by rw [s.width,c.eq,Pole.width_pin]

theorem split' {v u p} (c : Clip v u p) :
    BoxSplit b x (Pole.pin K (v-u)) (Pole.pin K p) (f v) (f u) (f (v-p)) := by
  rw [s.sub]
  exact s.split c

theorem vol (bp : ∀ i, 0 < b i) (v) (p : 0 ≤ span v) :
    boxVol b (f v) = span v * boxVol b (f 0) :=
  vol_axis bp p (by rw [s.axis, s.width, mul_one]) (s.off v)

theorem grid {W : ℕ} {v} (e : span v = W) {p : Fin W → Pin}
    (c : ∀ i, Clip v 0 (p i)) (d : ∀ i j, i ≠ j → p i ⊓ p j = 0) :
    ∃ g : Finset (Pole K), Grid.Apart g ∧
      Pole.width (Grid.whole g) = boxWidth b (f v) x ∧
      ∀ a ∈ g, ∃ i, Pole.pin K (p i) = a := by
  classical
  let P i := Pole.pin K (p i)
  have w i : Pole.width (P i) = 1 := by unfold P; rw [Pole.width_pin, ← (c i).eq,span_zero]
  have h i j (l : i ≠ j) : P i ⊓ P j = 0 := by
    unfold P
    rw [← Pole.pin_inf, d i j l, map_zero]
  have inj : Function.Injective P := by
    intro i j eq
    by_contra l
    have hh := h i j l
    rw [eq, inf_idem] at hh
    simpa [hh] using w j
  refine ⟨Finset.univ.image P, ⟨?_,?_⟩,?_,fun _ m => ?_⟩
  · intro a ma
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ma
    simpa [P] using (c i).nn
  · intro a ma a' ma' ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ma'
    exact h i j (ne ∘ congrArg P)
  · rw [Grid.whole, Finset.sum_image inj.injOn, map_sum, s.width,e]
    simp [w]
  · simpa [P] using m
