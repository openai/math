module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave

/-!
# Colored dyadic cells, with lifts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave

open Real (exp)
open Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)


def step (_ : Octave K v) (n : ℕ) := v.period / (2:ℝ)^(n+1)

abbrev Bit (n : ℕ) := Fin (2^(n+1)) × O.G

structure Tile where
  level : ℕ
  bit : O.Bit level
  deck : ℤ

theorem step_pos (n) : 0 < O.step n := div_pos O.pos (by positivity)

theorem step_mul (n) : 2^(n+1) * O.step n = v.period :=
  mul_div_cancel₀ _ (by positivity)

theorem step_lt (n) : O.step n < v.period :=
  div_lt_self O.pos (one_lt_pow₀ (by norm_num) (by omega))

theorem step_lim : Tendsto O.step atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
   ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
     (tendsto_add_atTop_nat 1))

include O in
theorem around {x : ℝ} {n : ℤ} (h : x = n * v.period)
    (h₁ : x < v.period) (h₂ : -v.period < x) : n = 0 := by
  by_contra hn
  rcases (show 1 ≤ n ∨ n ≤ -1 from by omega) with e|e
  · exact h₁.not_ge (h.symm ▸ le_mul_of_one_le_left O.pos.le (by exact_mod_cast e))
  · exact h₂.not_ge (by
    simpa [h] using mul_le_mul_of_nonneg_right
      (show (n : ℝ) ≤ -1 from by exact_mod_cast e) O.pos.le)

namespace Tile

variable {O} (T U R : O.Tile)

def lo := T.bit.1.val * O.step T.level + T.deck * v.period
def hi := T.lo + O.step T.level
def hue := T.bit.2 * O.φ ^ T.deck

abbrev zone := Icc T.lo T.hi
abbrev core := Ioo T.lo T.hi

theorem length : T.hi - T.lo = O.step T.level := add_sub_cancel_left ..

theorem lt : T.lo < T.hi := sub_pos.mp (T.length.symm ▸ O.step_pos _)

theorem short : T.hi - T.lo < v.period := T.length.symm ▸ O.step_lt _

theorem left : T.lo ∈ T.zone := left_mem_Icc.mpr T.lt.le

theorem lo_bound : T.deck * v.period ≤ T.lo :=
  le_add_of_nonneg_left (mul_nonneg (by positivity) (O.step_pos _).le)

theorem hi_bound : T.hi ≤ v.period + T.deck * v.period := by
  have := mul_le_mul_of_nonneg_right
    (show (T.bit.1.val : ℝ) + 1 ≤ 2^(T.level+1) from by exact_mod_cast T.bit.1.isLt)
    (O.step_pos T.level).le
  rw [O.step_mul] at this
  unfold hi lo
  linarith

def base : O.Tile := {T with deck := 0}
def shift (k : ℤ) : O.Tile := {T with deck := T.deck + k}

@[simp] theorem base_shift (k) : (T.shift k).base = T.base := rfl
@[simp] theorem base_base : T.base.base = T.base := rfl
@[simp] theorem shift_base : T.base.shift T.deck = T := by cases T; simp [base,shift]

@[simp] theorem lo_shift (k) : (T.shift k).lo = T.lo + k * v.period := by
  simp [shift,lo, add_mul, add_assoc]

@[simp] theorem hi_shift (k) : (T.shift k).hi = T.hi + k * v.period := by
  rw [hi,lo_shift,add_right_comm]
  rfl

@[simp] theorem hue_shift (k) : (T.shift k).hue = T.hue * O.φ ^ k := by
  simp [shift,hue,zpow_add,mul_assoc]

@[simp] theorem zone_shift {k x} : x + k * v.period ∈ (T.shift k).zone ↔ x ∈ T.zone := by
  simp [zone]

structure Sub : Prop where
  deck : T.deck = U.deck
  hue : T.hue = U.hue
  zone : T.zone ⊆ U.zone

/-- Disjoint interiors when decks agree; use only on such pairs. -/
structure Apart : Prop where
  deck : T.deck = U.deck
  or' : T.hue = U.hue → T.hi ≤ U.lo ∨ U.hi ≤ T.lo

theorem refl : T.Sub T := ⟨rfl,rfl,Subset.rfl⟩

variable {T U R}

theorem Sub.trans (g : T.Sub U) (f : U.Sub R) : T.Sub R :=
  ⟨g.deck.trans f.deck, g.hue.trans f.hue, g.zone.trans f.zone⟩

theorem Sub.lo (g : T.Sub U) : U.lo ≤ T.lo := (g.zone T.left).1
theorem Sub.hi (g : T.Sub U) : T.hi ≤ U.hi := (g.zone (show T.hi ∈ _ from ⟨T.lt.le,le_rfl⟩)).2

theorem Sub.core (g : T.Sub U) : T.core ⊆ U.core := Ioo_subset_Ioo g.lo g.hi

theorem Sub.shift (g : T.Sub U) (k) : (T.shift k).Sub (U.shift k) := by
  constructor
  · simp [Tile.shift,g.deck]
  · simp [g.hue]
  · exact Icc_subset_Icc (by simpa using g.lo) (by simpa using g.hi)

theorem cancel_shift (T : O.Tile) : T.shift (-T.deck) = T.base := by
  cases T; simp [shift,base]

theorem Sub.base (g : T.Sub U) : T.base.Sub U.base := by
  rw [← cancel_shift, ← cancel_shift U, g.deck]
  exact g.shift _

theorem Apart.symm (g : T.Apart U) : U.Apart T :=
  ⟨g.deck.symm,fun e => (g.or' e.symm).symm⟩

theorem Apart.of_sub (g : T.Apart U) (f : R.Sub T) : R.Apart U :=
  ⟨f.deck.trans g.deck, fun e => (g.or' (f.hue.symm.trans e)).imp
    (f.hi.trans ·) (·.trans f.lo)⟩

theorem Apart.shift (g : T.Apart U) (k) : (T.shift k).Apart (U.shift k) := by
  constructor
  · simp [Tile.shift,g.deck]
  · simpa using g.or'

theorem Apart.base (g : T.Apart U) : T.base.Apart U.base := by
  rw [← cancel_shift, ← cancel_shift U, g.deck]
  exact g.shift _

theorem eq_zero (d : T.deck = U.deck) {x k} (p : x ∈ T.core)
    (q : x + (k:ℤ) * v.period ∈ U.zone) : k = 0 := by
  have l := U.lo_bound.trans q.1
  have r := q.2.trans U.hi_bound
  rw [←d] at l r
  apply O.around rfl
  · linarith [T.lo_bound, p.1]
  · linarith [T.hi_bound, p.2]

theorem Apart.miss (g : T.Apart U) {x} {k : ℤ} (p : x ∈ T.core)
    (q : x + k * v.period ∈ U.zone)
    (e : U.hue = T.hue * O.φ ^ (k:ℤ)) : False := by
  obtain rfl := eq_zero g.deck p q
  simp only [Int.cast_zero, zero_mul, add_zero, zpow_zero, mul_one] at *
  rcases g.or' e.symm with l|l
  · linarith [p.2,q.1]
  · linarith [p.1,q.2]

theorem miss (g : T.base.Apart U.base) {x} {k : ℤ} (p : x ∈ T.core)
    (q : x + k * v.period ∈ U.zone)
    (e : U.hue = T.hue * O.φ ^ k) : False := by
  rw [←cancel_shift, ← cancel_shift U] at g
  have p' : x + (-T.deck) * v.period ∈ (T.shift (-T.deck)).core := by
    simpa [core] using p
  apply g.miss (k := T.deck + k - U.deck) p'
  · rw [show x + (-T.deck) * v.period + ((T.deck + k - U.deck : ℤ) : ℝ) * v.period =
      (x + k * v.period) + ((-U.deck : ℤ) : ℝ) * v.period by push_cast; ring]
    exact U.zone_shift.mpr q
  · rw [hue_shift,hue_shift,e, mul_assoc,mul_assoc, ← zpow_add, ← zpow_add]
    rw [show -T.deck + (T.deck+k-U.deck) = k + -U.deck by omega]

private theorem bound (T : O.Tile) (n : ℕ) (h : T.level ≤ n) :
    ∃ a b : ℤ, T.lo = a * O.step n ∧ T.hi = b * O.step n := by
  let m := n - T.level
  have e : (2:ℝ)^m * O.step n = O.step T.level := by
    unfold step
    rw [show n+1 = m + (T.level+1) by unfold m; omega,pow_add]
    field_simp
  let a : ℤ := T.bit.1.val * 2^m + T.deck * 2^(n+1)
  have l : T.lo = a * O.step n := by
    unfold a
    push_cast
    rw [add_mul,mul_assoc,e,mul_assoc,O.step_mul]
    rfl
  refine ⟨a,a+2^m,l,?_⟩
  rw [hi,l]
  push_cast
  rw [add_mul,e]

theorem refine (d : T.deck = U.deck) (h : U.level ≤ T.level) :
    T.Sub U ∨ T.Apart U := by
  by_cases o : U.lo < T.hi ∧ T.lo < U.hi ∧ T.hue = U.hue
  · obtain ⟨a,b,l,r⟩ := U.bound _ h
    obtain ⟨c,_,f,_⟩ := T.bound _ le_rfl
    have g : T.hi = ((c+1:ℤ):ℝ) * O.step T.level := by
      rw [hi,f]; push_cast; ring
    rw [l,r,f,g, mul_lt_mul_iff_left₀ (O.step_pos _),mul_lt_mul_iff_left₀ (O.step_pos _)] at o
    obtain ⟨o₁,o₂,e⟩ := o
    norm_cast at o₁ o₂
    refine Or.inl ⟨d,e,Icc_subset_Icc ?_ ?_⟩
    · rw [l,f,mul_le_mul_iff_left₀ (O.step_pos _)]
      exact_mod_cast show a ≤ c by omega
    · rw [r,g,mul_le_mul_iff_left₀ (O.step_pos _)]
      exact_mod_cast show c+1 ≤ b by omega
  exact Or.inr ⟨d,fun _ => by grind⟩

theorem apart {n} {s t : O.Bit n} (h : s ≠ t) (d : ℤ) :
    (mk n s d).Apart (mk n t d) := by
  let a := mk n s d
  let b := mk n t d
  rcases refine (T := a) (U := b) rfl le_rfl with g|g
  · have e : a.lo = b.lo := le_antisymm (add_le_add_iff_right _ |>.mp g.hi) g.lo
    rw [lo,lo] at e
    change s.1.val * O.step n + d * v.period = t.1.val * O.step n + d * v.period at e
    exact (h (Prod.ext (Fin.ext (by simpa [(O.step_pos n).ne'] using e))
      (mul_right_cancel g.hue))).elim
  exact g

theorem small {P : O.Tile → Prop}
    (h : ∀ x ∈ T.zone, ∃ V ∈ 𝓝 x, ∀ U : O.Tile, U.Sub T → U.zone ⊆ V → P U) :
    ∃ n, T.level ≤ n ∧ ∀ U : O.Tile, U.Sub T → U.level = n → P U := by
  choose f m g using h
  let c := fun x : T.zone => interior (f x.val x.prop)
  obtain ⟨δ,d₀,l⟩ := lebesgue_number_lemma_of_metric (c := c) (s := T.zone)
    isCompact_Icc (fun _ => isOpen_interior) (fun x e =>
      mem_iUnion.mpr ⟨⟨x,e⟩, mem_interior_iff_mem_nhds.mpr (m x e)⟩)
  obtain ⟨n,b,j⟩ := ((eventually_ge_atTop T.level).and
    (O.step_lim.eventually (gt_mem_nhds d₀))).exists
  refine ⟨n,b,?_⟩
  rintro U u rfl
  obtain ⟨x,t⟩ := l _ (u.zone U.left)
  refine g x.val x.prop U u (fun y p => interior_subset (t ?_))
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr p.1)]
  exact lt_of_le_of_lt (by linarith [p.2,U.length]) (show O.step U.level < δ from j)

end Tile

end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
