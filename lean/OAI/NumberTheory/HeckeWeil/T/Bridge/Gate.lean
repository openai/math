module
public import OAI.NumberTheory.HeckeWeil.T.Backing.Defs
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Walsh gate for a pair of transported bits
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

namespace Shuttle

/-- Pair of input bits. -/
abbrev X := Bool × Bool

/-- Add a midpoint bit. -/
abbrev Y := X × Bool

variable (K : Type) [Field K]

/-- One Walsh phase, across half a segment. -/
def χ (p : X) : K := if p = (true, true) then -1 else 1

/-- Product of the two Walsh phases; a sign. -/
def phase (x : X) (c : Bool) := χ K (x.1, c) * χ K (x.2, c)

/-- Attach a midpoint bit. No division by two (integral even at dyadic places). -/
def gate : Matrix Y X K :=
  Matrix.of fun y x => if y.1 = x then phase K x y.2 else 0

/-- Swap the bits back and flip both by a common `t`. -/
def shift (t : Bool) (x : X) : X := (xor x.2 t, xor x.1 t)

/-- A local decoder branch for parity `t`. -/
def arm (t : Bool) (x : X) (y : Y) : K :=
  if x = shift t y.1 then χ K (t, y.2) / 2 else 0

/-- Decoder to the same alphabet on transposed sites. -/
def back : Matrix X Y K := Matrix.of fun x y => ∑ t : Bool, arm K t x y

lemma orth [CharZero K] (x : X) (t : Bool) :
    ∑ c : Bool, (χ K (t, c) / 2) * phase K x c = if t = xor x.1 x.2 then 1 else 0 := by
  rcases x with ⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩⟩ <;> cases t <;> norm_num [phase, χ]

lemma back_gate [CharZero K] : back K * gate K = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gate, back, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have s : shift (xor y.1 y.2) y = y := by
    rcases y with ⟨⟨⟩ | ⟨⟩, ⟨⟩ | ⟨⟩⟩ <;> rfl
  simp only [arm, ite_mul, zero_mul, Finset.sum_ite_irrel, orth, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single (xor y.1 y.2)]
  · simp [s, Matrix.one_apply]
  · intro t h; simp [h]

lemma abv_phase (v : AbsoluteValue K ℝ) (x : X) (c : Bool) :
    v (phase K x c) = 1 := by
  have : ∀ y, v (χ K y) = 1 := by intro; unfold χ; split <;> simp
  simp [phase, this]

lemma map_gate {F : Type} [Field F] (e : K →+* F) :
    (gate K).map e = gate F := by
  ext; simp [gate, phase, χ, apply_ite e]

variable (a b : Site)

/-- Endpoints layout. -/
def pair : Layout Site X := (Layout.atom a Bool).prod (Layout.atom b Bool)

/-- Midpoint. -/
def center := midpoint ℝ a b

/-- Layout after applying the gate, with auxiliary bit at the midpoint. -/
def triple : Layout Site Y := (pair a b).prod (Layout.atom (center a b) Bool)

lemma left : dist a (center a b) = dist a b / 2 := by
  rw [center, dist_left_midpoint]; norm_num; ring

lemma right : dist b (center a b) = dist a b / 2 := by
  rw [dist_comm, center, dist_midpoint_right]; norm_num; ring

lemma wide : width {a, b, center a b} = dist a b := by
  rw [width_triangle, right, dist_comm _ a, left]; ring

@[simp] lemma pair_rel (z : Site) (x y : X) :
    (pair a b).rel z x y ↔ ((z = a → x.1 = y.1) ∧ (z = b → x.2 = y.2)) := Iff.rfl

@[simp] lemma triple_rel (z : Site) (x y : Y) :
    (triple a b).rel z x y ↔ (pair a b).rel z x.1 y.1 ∧
      (z = center a b → x.2 = y.2) := Iff.rfl

lemma pair_one {C : Tariff K} [C.Full] (P : Price Site C) (hc : ¬ C.arch) :
    P.book.vval (pair a b).view 1 ≤ 0 := by
  have eq : tmul 1 1 = (1 : X → K) := by ext; simp
  change P.book.vval ((View.atom a Bool).prod (View.atom b Bool)) 1 ≤ 0
  rw [← eq, P.rules.vval_tmul, P.rules.vatom, P.rules.vatom]
  have : C.mass (1 : Bool → K) ≤ (0 : WithBot ℝ) := by
    simpa [C.c_nonarch hc] using C.mass_one_bound (X := Bool)
  exact add_nonpos this this

lemma arm_price (P : Price Site (Tariff.cold K)) (t : Bool) :
    P.book.vval ((pair b a).view.prod (triple a b).view)
      (Function.uncurry (arm K t)) ≤ 0 := by
  let T (c : Bool) := χ K (t, c) / 2
  rw [← P.rules.vval_embed (V := (pair a b).view.prod (View.atom (center a b) Bool))
    (T := tmul 1 T)
    (fun y : Y => (shift t y.1, y)) (fun _ _ h => congrArg Prod.snd h)]
  · rw [P.rules.vval_tmul, P.rules.vatom]
    refine add_nonpos (pair_one _ _ _ P not_false) ?_
    rw [Tariff.mass_eq, (Tariff.cold K).c_nonarch not_false, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine Finset.sup_le (fun c _ => ?_)
    by_cases h : T c = 0
    · simp [h]
    exact (Tariff.cold_scalar h).le
  · intro x _ y _ z
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    exact ⟨fun e => congrArg (xor · t) (h.1.2 e), fun e => congrArg (xor · t) (h.1.1 e)⟩
  · simp [T, arm]
  · rintro ⟨x, y⟩ h
    have e : x = shift t y.1 := by by_contra h'; simp [arm, h'] at h
    exact ⟨y, by rw [e]⟩

lemma back_price (P : Price Site (Tariff.cold K)) :
    P.choi (triple a b).view (pair b a).view (back K) ≤ ↑(dist a b * Real.log 2) := by
  let s : Finset Site := {a, b, center a b}
  have hs : ((pair b a).view.prod (triple a b).view).supp ⊆ s := by
    rintro z ⟨x, y, h⟩
    by_contra o
    have o : ¬ (z = a ∨ z = b ∨ z = center a b) := by simpa [s] using o
    push Not at o
    exact h (by simp [o])
  have : Function.uncurry (back K) = ∑ t, Function.uncurry (arm K t) := by
    ext; simp [back, Function.uncurry]
  rw [Price.choi, this]
  refine ((P.fold (s := s) (by simp [s])).crude.vbound hs _ (arm_price _ _ _ P)).trans ?_
  simp [Tariff.pad, (Tariff.cold K).c_nonarch not_false, s, wide]

variable {K} {C : Tariff K} (P : Price Site C)

lemma gate_choi :
    P.choi (pair a b).view (triple a b).view (gate K) ≤
      P.book.vval (pair a (center a b)).view (χ K) +
      P.book.vval (pair b (center a b)).view (χ K) := by
  let o := center a b
  let T (y : Y) := phase K y.1 y.2
  have p : P.book.vval (triple a b).view T =
      P.choi (pair a b).view (triple a b).view (gate K) := by
    refine P.rules.vval_embed (fun y => (y, y.1)) (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ _ _ _ => ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩) (by simp [gate, T]) ?_
    rintro ⟨y, x⟩ h
    have e : y.1 = x := by by_contra h'; simp [gate, h'] at h
    exact ⟨y, by rw [e]⟩
  let B : Set (X × X) := {x | x.1.2 = x.2.2}
  have hb : Box ((pair a o).view.prod (pair b o).view) B := by
    intro x h
    obtain ⟨y, e, r⟩ := h o
    exact (r.1.2 rfl).trans (e.trans (r.2.2 rfl).symm)
  rw [← p, ← P.rules.vval_tmul]
  refine Eq.trans_le ?_ (P.rules.vproject hb _)
  refine P.rules.vval_embed (fun y => ((y.1.1, y.2), (y.1.2, y.2))) ?_ ?_ ?_ ?_
  · exact fun _ _ h => congrArg (fun z : X × X => ((z.1.1, z.2.1), z.1.2)) h
  · intro _ _ _ _ _
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
  · simp [T, B, phase]
  · rintro ⟨⟨x, c⟩, y, d⟩ h
    have e : c = d := by by_contra h'; simp [Set.indicator, B, h'] at h
    exact ⟨((x, y), c), by simp [e]⟩

lemma half_price [C.Full] (hc : ¬ C.arch) :
    P.book.vval (pair a b).view (χ K) ≤
      soft (dist a b) (fun i : Bool => if i then C.scalar 2 else 0) := by
  let s : Finset Site := {a, b}
  have hs : (pair a b).view.supp ⊆ s := by
    rintro z ⟨x, y, h⟩
    by_contra o
    have o : ¬ (z = a ∨ z = b) := by simpa [s] using o
    push Not at o
    exact h (by simp [o])
  let T (i : Bool) : X → K := if i then Pi.single (true, true) (-2) else 1
  have : χ K = ∑ i, T i := by
    ext; simp [χ, T, Pi.single_apply]; split <;> ring
  rw [this]
  refine ((P.fold (s := s) (by simp [s])).vbound hs _).trans ?_
  rw [show C.pad s = dist a b by simp [Tariff.pad, C.c_nonarch hc, s, width_pair]]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono dist_nonneg ?_
  rintro (_ | _)
  · exact pair_one _ _ _ P hc
  · simp [T, P.rules.vval_single, Tariff.scalar]

end Shuttle

end OAI.NumberTheory.HeckeWeil.T
