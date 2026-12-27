module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Latch

/-!
# Filling cycles in the kernel — low layer

We construct the part of the homotopy dealing with active summands.
This is the whole construction in a full finite-horizon relay.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat SplitCube

variable {C : Type*} [Category* C] [Preadditive C] {R : Packet C}
variable {T T' : C}

/-- Precompose a vector. -/
def pull {X : Relay.Face → C} (f : T' ⟶ T) : Vec X T →+ Vec X T' where
  toFun x I := f ≫ x I
  map_zero' := funext fun _ => comp_zero
  map_add' _ _ := funext fun _ => comp_add ..

lemma pull_app {X : Relay.Face → C} (f : T' ⟶ T) (x : Vec X T) (I) :
    pull f x I = f ≫ x I := rfl

section
variable (f : T' ⟶ T) (x : Vec R.X T)

lemma pull_g (k : ℕ) : pull f (R.split.g k x) = R.split.g k (pull f x) := by
  funext I
  rw [pull_app, g_apply_at, comp_sum, g_apply_at]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [comp_zero]
  · rw [pull_app, Category.assoc]

lemma pull_diff : pull f (R.diff x) = R.diff (pull f x) := by
  funext J
  rw [pull_app, D_apply, comp_sum, D_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [up_eq _ _ (.of_mem hi), up_eq _ _ (.of_mem hi), comp_zsmul,
    pull_app, Category.assoc]

lemma pull_act : pull f (R.act x) = R.act (pull f x) :=
  funext fun _ => (Category.assoc ..).symm

lemma pull_turn (k : ℕ) : pull f (R.turn k x) = R.turn k (pull f x) := by
  simp only [turn_eq, map_sub, pull_diff, pull_act, pull_g]

lemma pull_spin (k n : ℕ) : pull f (R.spin k n x) = R.spin k n (pull f x) := by
  induction n with
  | zero => rw [spin_zero, spin_zero]
  | succ n ih => rw [spin_succ, spin_succ, pull_turn, ih]

lemma pull_trace (k n : ℕ) : pull f (R.traceG k n x) = R.traceG k n (pull f x) := by
  simp only [trace_apply, map_sum, pull_g, pull_spin]

end

variable (R) (s : Scale)

/-- Low-layer filler on vectors. In degree `n`, use two spins:
the first with prefix `n-1` gets rid of the initial face; the
second with prefix `n` gets rid of the rest. -/
def lowVec (n : ℕ) (x : Vec R.X T) : Vec R.X T :=
  R.traceG (n-1) (Recipe.fuel s n) x +
    R.traceG n (Recipe.fuel s (n+1)) (R.spin (n-1) (Recipe.fuel s n) x)

lemma pull_lowVec (f : T' ⟶ T) (n : ℕ) (x : Vec R.X T) :
    pull f (R.lowVec s n x) = R.lowVec s n (pull f x) := by
  rw [lowVec, lowVec, map_add, pull_trace, pull_trace, pull_spin]

lemma act_lowVec (n : ℕ) (x : Vec R.X T) :
    R.act (R.lowVec s n x) = R.lowVec s n x := by
  rw [lowVec, map_add, trace_act, trace_act]

lemma diff_trace (x : Vec R.X T) (ha : R.act x = x) (hc : R.diff x = 0)
    (k l : ℕ) : R.diff (R.traceG k l x) = x - R.spin k l x := by
  rw [← R.trace_diff x ha, hc, map_zero, zero_add]

variable {R s}

lemma lowVec_fills (w : R.FitsRange s) (n : ℕ) (x : Vec R.X T)
    (ha : R.act x = x) (hc : R.diff x = 0)
    (hz : x (initial n) ≫ R.latch s n = 0) :
    (∀ I : Relay.Face, I.card = n → R.diff (R.lowVec s n x) I = x I) ∧
      (∀ i : ℤ, i+1 = n → 0 ≤ i → R.lowVec s n x (initial i) = 0) := by
  let y := R.spin (n-1) (Recipe.fuel s n) x
  have ya : R.act y = y := R.act_spin x ha ..
  have yc : R.diff y = 0 := by unfold y; rw [diff_spin, hc, map_zero]
  have yz : y (initial n) = 0 := by
    simpa only [Int.toNat_natCast,hz,y] using R.spin_fuel n w x ha
  constructor
  · intro I hI
    rw [lowVec, map_add, R.diff_trace x ha hc, R.diff_trace y ya yc, Pi.add_apply, Pi.sub_apply,
      Pi.sub_apply, spin_fuel_vanish w ya yz hI, sub_zero]
    exact sub_add_cancel _ _
  · intro i hi hi'
    have sub : Finset.range (n-1) ⊆ initial i := Finset.range_mono (by omega)
    rw [lowVec, Pi.add_apply, R.trace_zero _ _ sub, zero_add]
    exact trace_low_zero w.window ya yz _ (by rw [initial_card]; omega)
      (Finset.range_mono (by omega))


namespace Driver

variable [cell.HasCochain C] (d : R.Driver)
variable {i j : ℤ}

abbrev source := cell.cochain d.diagram

def vec (x : T ⟶ d.source.X i) : Vec R.X T := fun I => x ≫ cell.π d.diagram i I

lemma vec_ext {x y : T ⟶ d.source.X i} (h : d.vec x = d.vec y) : x = y :=
  cell.π_ext _ fun I _ => congrFun h I

lemma vec_zero : d.vec (0 : T ⟶ d.source.X i) = 0 := funext fun _ => zero_comp

lemma vec_sub (x y : T ⟶ d.source.X i) : d.vec (x-y) = d.vec x - d.vec y :=
  funext fun _ => sub_comp ..

lemma vec_comp (f : T' ⟶ T) (x : T ⟶ d.source.X i) : d.vec (f ≫ x) = pull f (d.vec x) :=
  funext fun _ => Category.assoc ..

lemma vec_ne (x : T ⟶ d.source.X i) {I} (hi : cell.deg I ≠ i) : d.vec x I = 0 := by
  rw [vec, cell.π_zero _ hi, comp_zero]

lemma vec_d (e : i+1 = j) (x : T ⟶ d.source.X i) :
    d.vec (x ≫ d.source.d i j) = D (edges d.diagram) (d.vec x) := by
  subst j
  funext J
  rw [vec, Category.assoc, cell.d_π, cell.comp_δ, D_edges]
  rfl

/-- Active part. -/
def low (x : T ⟶ d.source.X i) := R.act (d.vec x)

lemma low_zero : d.low (0 : T ⟶ d.source.X i) = 0 := by
  rw [low, vec_zero, map_zero]

lemma low_sub (x y : T ⟶ d.source.X i) : d.low (x-y) = d.low x - d.low y := by
  rw [low, low, low, vec_sub, map_sub]

lemma low_comp (f : T' ⟶ T) (x : T ⟶ d.source.X i) : d.low (f ≫ x) = pull f (d.low x) := by
  rw [low, low, vec_comp, pull_act]

lemma low_ne (x : T ⟶ d.source.X i) {I} (hi : cell.deg I ≠ i) : d.low x I = 0 := by
  rw [low, diag_apply, d.vec_ne x hi, zero_comp]

lemma low_d (e : i+1 = j) (x : T ⟶ d.source.X i) :
    d.low (x ≫ d.source.d i j) = R.diff (d.low x) := by
  rw [low, vec_d d e, low, diff_act]
  funext J
  rw [diag_apply, D_apply, D_apply, sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [up_eq _ _ (.of_mem hi), up_eq _ _ (.of_mem hi), zsmul_comp, Category.assoc,
    edges, d.map_edge]

lemma low_full (h : R.Full) (x : T ⟶ d.source.X i) : d.low x = d.vec x := by
  funext I
  rw [low, diag_apply, h, Category.comp_id]

variable (s)

/-- Low-layer filler: zero on output components outside the degree
(when converted back to vector form). -/
def lowF (j i : ℤ) : d.source.X j ⟶ d.source.X i :=
  cell.lift d.diagram i fun I _ => R.lowVec s j.toNat (d.low (𝟙 (d.source.X j))) I

lemma lowF_vec (x : T ⟶ d.source.X j) {I} (hI : cell.deg I = i) :
    d.vec (x ≫ d.lowF s j i) I = R.lowVec s j.toNat (d.low x) I := by
  rw [vec, Category.assoc, lowF, cell.lift_π _ _ _ hI]
  rw [← pull_app, pull_lowVec, ← low_comp, Category.comp_id]

lemma lowF_low (x : T ⟶ d.source.X j) {I} (hI : cell.deg I = i) :
    d.low (x ≫ d.lowF s j i) I = R.lowVec s j.toNat (d.low x) I := by
  rw [low, diag_apply, d.lowF_vec s x hI]
  exact congrFun (R.act_lowVec s _ _) I

variable (w : R.FitsRange s)
include w

lemma lowF_fills (e : i+1 = j) (x : T ⟶ d.source.X j)
    (hc : x ≫ d.source.d j (j+1) = 0) (hz : d.low x (initial j) ≫ R.latch s j = 0) :
    d.low ((x ≫ d.lowF s j i) ≫ d.source.d i j) = d.low x ∧
      d.low (x ≫ d.lowF s j i) (initial i) = 0 := by
  rcases lt_or_ge j 0 with hj|hj
  · have hJ (I) : cell.deg I ≠ j := by rw [cell, cube_deg]; omega
    constructor
    · funext I
      rw [low_ne _ _ (hJ I), low_ne _ _ (hJ I)]
    · apply low_ne
      rw [cell, cube_deg]
      omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨_,Int.toNat_of_nonneg hj⟩
  have hc' : R.diff (d.low x) = 0 := by rw [← low_d _ rfl, hc, low_zero]
  obtain ⟨hf,hz'⟩ := lowVec_fills w n (d.low x) (R.act_idem _) hc' hz
  constructor
  · funext J
    by_cases hJ : cell.deg J = n
    · have hJ' : J.card = n := by simpa [cell] using hJ
      rw [d.low_d e, ← hf J hJ']
      refine D_congr _ _ _ _ (fun g => ?_)
      have hcI := g.card_eq
      rw [d.lowF_low, Int.toNat_natCast]
      rw [cell, cube_deg]; omega
    · rw [d.low_ne _ hJ, d.low_ne _ hJ]
  · rcases lt_or_ge i 0 with hi|hi
    · apply low_ne
      rw [cell, cube_deg]; omega
    rw [d.lowF_low _ _ (deg_initial hi), Int.toNat_natCast, hz' i e hi]


omit w

/-- Contraction data required off the active summands, on the kernel
of the projection to active summands. -/
structure Extra where
  g (j i : ℤ) (e : i+1 = j) : d.source.X j ⟶ d.source.X i
  fills {i j : ℤ} (e : i+1 = j) {T : C} (x : T ⟶ d.source.X j)
      (hc : x ≫ d.source.d j (j+1) = 0) (h : d.low x = 0) :
      (x ≫ g j i e) ≫ d.source.d i j = x ∧ d.low (x ≫ g j i e) = 0

def extraFull (h : R.Full) : d.Extra where
  g _ _ _ := 0
  fills _ _ x _ hx := by
    rw [d.low_full h] at hx
    have eq := d.vec_ext (hx.trans d.vec_zero.symm)
    rw [eq, zero_comp, zero_comp, d.low_zero]
    trivial

variable (E : d.Extra)

/-- Combined filler. -/
def F (j i : ℤ) (e : i+1 = j) : d.source.X j ⟶ d.source.X i :=
  d.lowF s j i + (𝟙 _ - d.lowF s j i ≫ d.source.d i j) ≫ E.g j i e

lemma low_add (x y : T ⟶ d.source.X i) : d.low (x+y) = d.low x + d.low y := by
  rw [← sub_eq_iff_eq_add, ← low_sub, add_sub_cancel_right]

include w

lemma F_fills (e : i+1 = j) (x : T ⟶ d.source.X j)
    (hc : x ≫ d.source.d j (j+1) = 0) (hz : d.low x (initial j) ≫ R.latch s j = 0) :
    (x ≫ d.F s E j i e) ≫ d.source.d i j = x ∧
      d.low (x ≫ d.F s E j i e) (initial i) = 0 := by
  obtain ⟨hf,hz'⟩ := d.lowF_fills s w e x hc hz
  let y := x - (x ≫ d.lowF s j i) ≫ d.source.d i j
  have yc : y ≫ d.source.d j (j+1) = 0 := by
    rw [show y = x - _ from rfl, sub_comp, hc]
    simp
  have yl : d.low y = 0 := by unfold y; rw [low_sub,hf,sub_self]
  have eq : x ≫ d.F s E j i e = x ≫ d.lowF s j i + y ≫ E.g j i e := by
    rw [F, comp_add, ← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc]
  obtain ⟨a,b⟩ := E.fills e y yc yl
  rw [eq, add_comp, a, low_add, b, add_zero]
  exact ⟨add_sub_cancel .., hz'⟩

end Driver
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
