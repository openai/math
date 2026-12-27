module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw

/-!
# Station geometry

* Open-place diagonal poles, negative on the positive-prefix side.
* The two-place override square.
* Head bound and gate for prefix formulas.

The gate bounds ensure that raising the pole at either override place
gives high degree. With neither place raised, the degree stays low.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide

/-- Open places and two distinguished places. A third place (for
compression) needn't actually be open. -/
structure Station (V : Type) where
  S : Finset V
  h : V → ℝ
  p : V
  q : V
  z : V
  p_mem : p ∈ S
  q_mem : q ∈ S
  ne : p ≠ q
  pz : p ≠ z
  qz : q ≠ z

variable {V I : Type} {u : I → ℝ}

namespace Station
variable (D : Station V)

/-- Constant pole on the open places, zero off them. -/
def diag (x : ℝ) : Pole V :=
  Finsupp.onFinset D.S (fun v => by classical exact if v ∈ D.S then x else 0)
    (by classical intro v; contrapose!; exact fun h => _root_.ite_eq_right h)

lemma diag_apply (x : ℝ) (v : V) [Decidable (v ∈ D.S)] :
    D.diag x v = if v ∈ D.S then x else 0 := by
  unfold diag
  rw [Finsupp.onFinset_apply]
  split_ifs <;> rfl

lemma diag_mem (x : ℝ) {v : V} (hv : v ∈ D.S) : D.diag x v = x := by
  classical
  rw [diag_apply, _root_.ite_eq_left hv]

lemma diag_out (x : ℝ) {v : V} (hv : v ∉ D.S) : D.diag x v = 0 := by
  classical
  rw [diag_apply, _root_.ite_eq_right hv]

@[gcongr] lemma diag_mono : Monotone D.diag := by
  classical
  intro x y h v
  rw [diag_apply, diag_apply]
  split_ifs
  · exact h
  · exact le_rfl

lemma diag_support (x : ℝ) : (D.diag x).support ⊆ D.S := by
  intro v hv
  by_contra he
  exact Finsupp.mem_support_iff.mp hv (diag_out D x he)

lemma deg_diag (x : ℝ) : deg (D.diag x) = D.S.card * x := by
  rw [deg, Finsupp.sum_of_support_subset _ (D.diag_support x) _ (by simp)]
  simp [Finset.sum_congr (s₂ := D.S) rfl (fun v hv => D.diag_mem x hv)]

lemma small_diag {x : I → ℝ} (hx : Moderate u x) :
    SmallPole D.h u (fun i => D.diag (x i)) :=
  .mk ((SmallSet.const ..).subset (fun _ => D.diag_support _))
    ((hx.comp Sigma.fst).congr (fun e => (D.diag_mem _ (D.diag_support _ e.2.property)).symm))

/-- Low pole (positive prefixes). -/
abbrev low (d : ℕ) := D.diag (-d)

/-- High pole (negative prefixes). -/
abbrev high (d : ℕ) := D.diag d

@[gcongr] lemma low_anti : Antitone D.low := fun _ _ h => diag_mono _ (by gcongr)
@[gcongr] lemma high_mono : Monotone D.high := fun _ _ h => diag_mono _ (by gcongr)

lemma small_low {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    SmallPole D.h u (fun i => D.low (d i)) := D.small_diag hd.neg

lemma small_high {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    SmallPole D.h u (fun i => D.high (d i)) := D.small_diag hd

/-- Two-place square convention: false at p, true at q. -/
def pole (d t : ℕ) (m : Finset Bool) : Pole V :=
  let a := D.low d
  let b := if true ∈ m then a.update D.q t else a
  if false ∈ m then b.update D.p t else b

section
variable (d t : ℕ) (m : Finset Bool)

@[simp] lemma pole_empty : D.pole d t ∅ = D.low d := rfl

lemma pole_false : D.pole d t {false} = (D.low d).update D.p t := rfl

lemma pole_true : D.pole d t {true} = (D.low d).update D.q t := rfl

@[simp] lemma pole_p : D.pole d t m D.p = if false ∈ m then (t:ℝ) else (-(d:ℝ)) := by
  simp only [pole]
  split_ifs <;> simp only [update_self_apply, update_of_ne _ _ D.ne, low, D.diag_mem _ D.p_mem]

@[simp] lemma pole_q : D.pole d t m D.q = if true ∈ m then (t:ℝ) else (-(d:ℝ)) := by
  simp only [pole]
  split_ifs <;> simp only [update_self_apply, update_of_ne _ _ D.ne.symm, low, D.diag_mem _ D.q_mem]

lemma pole_ne {v : V} (hp : v ≠ D.p) (hq : v ≠ D.q) :
    D.pole d t m v = D.low d v := by
  simp only [pole]
  split_ifs <;> simp only [update_of_ne _ _ hp, update_of_ne _ _ hq]

lemma pole_out {v : V} (hv : v ∉ D.S) : D.pole d t m v = 0 := by
  rw [D.pole_ne d t m (by rintro rfl; exact hv D.p_mem) (by rintro rfl; exact hv D.q_mem)]
  exact D.diag_out _ hv

lemma deg_pole_single (b : Bool) :
    deg (D.pole d t {b}) = t - ((D.S.card : ℝ) - 1)*d := by
  cases b
  · rw [pole_false, low, deg_update, deg_diag, D.diag_mem _ D.p_mem]; ring
  · rw [pole_true, low, deg_update, deg_diag, D.diag_mem _ D.q_mem]; ring

end

@[gcongr] lemma pole_mono {d d' t t' : ℕ} {m m' : Finset Bool}
    (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    D.pole d t m ≤ D.pole d' t' m' := by
  have h (b : Bool) :
      (if b ∈ m then (t:ℝ) else -d) ≤ if b ∈ m' then (t':ℝ) else -d' := by
    by_cases hb : b ∈ m
    · rw [_root_.ite_eq_left hb, _root_.ite_eq_left (hm hb)]; gcongr
    rw [_root_.ite_eq_right hb]; split
    · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · gcongr
  intro v
  by_cases hp : v = D.p
  · rw [hp, pole_p, pole_p]; exact h _
  by_cases hq : v = D.q
  · rw [hq, pole_q, pole_q]; exact h _
  rw [D.pole_ne d t m hp hq, D.pole_ne d' t' m' hp hq]
  exact low_anti _ hd v

lemma pole_subset (d t) {m m' : Finset Bool} (hm : m ⊆ m') :
    D.pole d t m ≤ D.pole d t m' :=
  D.pole_mono le_rfl le_rfl hm

lemma bump_p (d t) (m : Finset Bool) :
    Bump D.p (D.pole d t m) (D.pole d t (insert false m)) where
  le := D.pole_subset _ _ (Finset.subset_insert ..)
  away := by
    intro v hp
    by_cases hq : v = D.q
    · simp [hq]
    rw [D.pole_ne _ _ _ hp hq, D.pole_ne _ _ _ hp hq]

lemma bump_q (d t) (m : Finset Bool) :
    Bump D.q (D.pole d t m) (D.pole d t (insert true m)) where
  le := D.pole_subset _ _ (Finset.subset_insert ..)
  away := by
    intro v hq
    by_cases hp : v = D.p
    · simp [hp]
    rw [D.pole_ne _ _ _ hp hq, D.pole_ne _ _ _ hp hq]

lemma bump_true (d t) :
    Bump D.p (D.pole d t {true}) (D.pole d t Finset.univ) := by
  rw [show Finset.univ = insert false {true} by decide]
  exact D.bump_p ..

lemma bump_false (d t) :
    Bump D.q (D.pole d t {false}) (D.pole d t Finset.univ) := by
  rw [show Finset.univ = insert true {false} by decide]
  exact D.bump_q ..

lemma small_pole {d t : I → ℕ} (m : Finset Bool)
    (hd : Moderate u (fun i => d i)) (ht : Moderate u (fun i => t i)) :
    SmallPole D.h u (fun i => D.pole (d i) (t i) m) := by
  have ha : SmallPole D.h u (fun i => if true ∈ m then (D.low (d i)).update D.q (t i)
      else D.low (d i)) := by
    by_cases h : true ∈ m
    · simp only [_root_.ite_eq_left h]
      exact (D.small_low hd).update (.const ..) ht
    · simp only [_root_.ite_eq_right h]
      exact D.small_low hd
  unfold pole
  by_cases h : false ∈ m
  · simp only [_root_.ite_eq_left h]
    exact ha.update (.const ..) ht
  · simp only [_root_.ite_eq_right h]
    exact ha

lemma nonempty : D.S.Nonempty := ⟨_, D.p_mem⟩
lemma one_card : (1 : ℝ) ≤ D.S.card := by
  exact_mod_cast (show 1 ≤ D.S.card from D.nonempty.card_pos)

end Station

/-- Pointwise input data, wide system with chosen frame. -/
structure Oval (V : Type) (R : Type*) [Ring R] where
  wide : Wide V (Raw R)
  frame : wide.Frame

variable {R : Type*} [Ring R]

namespace Oval

/-- Head budget, chosen with room for threshold and rounding. -/
def head (X : Oval V R) : ℕ := 2 + ⌈|X.wide.ceil| + |X.wide.floor|⌉₊

variable (X : Oval V R) (D : Station V)

lemma head_bounds :
    2 + (|X.wide.ceil| + |X.wide.floor|) ≤ X.head ∧
    (X.head : ℝ) < 3 + (|X.wide.ceil| + |X.wide.floor|) := by
  unfold head; push_cast
  exact ⟨by gcongr; apply Nat.le_ceil, by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ |X.wide.ceil| + |X.wide.floor| by positivity)]⟩

lemma pos_head : 0 < X.head := by unfold head; omega

lemma ceil_le : X.wide.ceil ≤ X.head := by
  linarith [X.head_bounds.1, le_abs_self X.wide.ceil, abs_nonneg X.wide.floor]

lemma le_floor : -(X.head : ℝ) ≤ X.wide.floor := by
  linarith [X.head_bounds.1, neg_le_abs X.wide.floor, abs_nonneg X.wide.ceil]

lemma low {d} (hd : X.head ≤ d) : X.wide.Low (D.low d) := by
  refine le_trans ?_ X.le_floor
  rw [Station.low, Station.deg_diag, mul_neg, neg_le_neg_iff]
  exact (Nat.cast_le.mpr hd).trans (le_mul_of_one_le_left (by positivity) D.one_card)

lemma high {d} (hd : X.head ≤ d) : X.wide.High (D.high d) := by
  refine X.ceil_le.trans ?_
  rw [Station.high, Station.deg_diag]
  exact (Nat.cast_le.mpr hd).trans (le_mul_of_one_le_left (by positivity) D.one_card)

end Oval

namespace Station

/-- Admissible head depth and override height. -/
structure Gate (D : Station V) (X : Oval V R) (d t : ℕ) : Prop where
  depth : X.head ≤ d
  size : X.wide.ceil ≤ t - ((D.S.card : ℝ) - 1)*d

namespace Gate

variable {D : Station V} {X : Oval V R} {d t : ℕ}

lemma of_le (hd : X.head ≤ d) (ht : X.head + D.S.card * d ≤ t) :
    D.Gate X d t := by
  refine ⟨hd, ?_⟩
  have : X.head + (D.S.card : ℝ) * d ≤ t := by exact_mod_cast ht
  linarith [X.ceil_le]

lemma mono {d' t'} (g : D.Gate X d t)
    (h : X.head ≤ d') (hd : d' ≤ d) (ht : t ≤ t') : D.Gate X d' t' := by
  refine ⟨h, g.size.trans ?_⟩
  have : 0 ≤ (D.S.card : ℝ) - 1 := sub_nonneg.mpr D.one_card
  gcongr

lemma low (g : D.Gate X d t) : X.wide.Low (D.pole d t ∅) := X.low D g.depth

lemma single (g : D.Gate X d t) (b : Bool) : X.wide.High (D.pole d t {b}) := by
  change X.wide.ceil ≤ deg _
  rw [Station.deg_pole_single]
  exact g.size

lemma high (g : D.Gate X d t) {m : Finset Bool} (hm : m.Nonempty) :
    X.wide.High (D.pole d t m) := by
  obtain ⟨b, hb⟩ := hm
  exact (g.single b).mono (D.pole_subset d t (Finset.singleton_subset_iff.mpr hb))

lemma top (g : D.Gate X d t) : X.wide.High (D.pole d t Finset.univ) :=
  g.high Finset.univ_nonempty

end Gate
end Station

lemma Oval.moderate_head {X : I → Oval V R} {T : TameSys (Raw R)} {h : V → ℝ}
    (hX : Wide.Tame T h u (fun i => (X i).wide)) :
    Moderate u (fun i => (X i).head) := by
  refine ((Moderate.const _ 3).add (hX.here.ceil.abs.add hX.here.floor.abs)).of_le' ?_
  intro i
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (X i).head)]
  exact (X i).head_bounds.2.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
