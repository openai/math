module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc

open scoped Names

open_stabilization_methods

/-!
# Kinematics of the quartic calculation

* Crossing configurations: four or five null covectors in
  Minkowski with sum zero, this relation unique, and no pair
  orthogonal. The sums are also null on all-but-one subsets,
  and non-null on all intermediate subsets. These are the
  configurations we get from the kinematic conditions on
  patterns (including in logic case the negative output).
* Our explicit pattern choices. For write we take two pairs
  of antipodal directions, one at the positive slots and
  one at the negative slots. For logic we deform one pair.
* Pole limits for these choices.
* The kinematic (soft) tensor and its TT projection.
* Frame kinematics: pulling back to Minkowski. We set up
  what is needed for the kernel to transform covariantly.
  The main remaining input there is `PureNatural`: naturality
  of the homogeneous equation for constant linear changes of
  coordinates.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Cc

open Finset Filter
open scoped Topology Matrix

local notation "η" => eta 4

/-! ## Crossing configurations -/

section Crossing

variable {α : Type} [Fintype α]

structure Crossing (k : α → V 4) : Prop where
  size : Fintype.card α = 4 ∨ Fintype.card α = 5
  ne (a) : k a ≠ 0
  null (a) : bil η (k a) (k a) = 0
  pair {a b} : a ≠ b → bil η (k a) (k b) ≠ 0
  total : freq k univ = 0
  unique (c : α → ℝ) : (∑ a, c a • k a) = 0 → ∀ a b, c a = c b

namespace Crossing

variable {k : α → V 4}

theorem at_pair (h : Crossing k) (S : Finset α) (hc : S.card = 2) :
    charDen η k S ≠ 0 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  rw [charDen, freq, sum_pair hab, bil_add_self (isSymm_eta _),
    h.null, h.null, zero_add, add_zero]
  exact mul_ne_zero two_ne_zero (h.pair hab)

theorem comp_freq [DecidableEq α] (h : Crossing k) (a : α) :
    freq k (univ \ {a}) = -k a :=
  eq_neg_of_add_eq_zero_right ((freq_leaf_add k (mem_univ a)).trans h.total)

theorem reson (h : Crossing k) : Resonance η k (Fintype.card α - 1) := by
  classical
  have cp (S : Finset α) : charDen η k S = charDen η k Sᶜ := by
    have e : freq k S = -freq k Sᶜ :=
      eq_neg_of_add_eq_zero_left ((sum_add_sum_compl S k).trans h.total)
    rw [charDen, charDen, e, bil_neg_neg]
  have hs := h.size
  have leaf (a) : charDen η k {a} = 0 := by rw [charDen, freq, sum_singleton, h.null]
  refine ⟨by omega, leaf, fun S h₂ hm => ?_, fun S hS => ?_⟩
  · by_cases he : S.card = 2
    · exact h.at_pair S he
    rw [cp]
    exact h.at_pair _ (by rw [card_compl]; omega)
  · obtain ⟨a, ha⟩ := card_eq_one.mp (show Sᶜ.card = 1 by rw [card_compl]; omega)
    rw [cp, ha, leaf]

end Crossing

end Crossing
theorem Resonance.restrict {α β : Type} {k : α → V 4} {k' : β → V 4}
    {A : Mat 4 4} {m : ℕ} (hr : Resonance A k' m)
    (e : α ↪ β) (hk : ∀ a, k' (e a) = k a) :
    Resonance A k m := by
  have hd (S : Finset α) : charDen A k S = charDen A k' (S.map e) := by
    rw [charDen, charDen, freq_map e hk]
  refine ⟨hr.two, fun i => ?_, fun S hs hm => ?_, fun S hs => ?_⟩
  · rw [hd, map_singleton, hr.one]
  · rw [hd]
    exact hr.off _ (by rwa [card_map]) (by rwa [card_map])
  · rw [hd, hr.root _ (by rwa [card_map])]

/-! ## From patterns to crossing -/

def sign5 : Option (Fin 4) → ℝ
  | none => -1
  | some i => Hb.sign i

theorem sign_ne (i) : Hb.sign i ≠ 0 := by unfold Hb.sign; split <;> simp

theorem sign5_ne (i) : sign5 i ≠ 0 := by cases i <;> simp [sign5, sign_ne]

namespace Pattern
open SmoothBranching.Cc.Pattern

def five (P : Pattern) (i : Option (Fin 4)) : V 4 :=
  sign5 i • P.phase i

abbrev four (P : Pattern) : Fin 4 → V 4 := signedInputs P.phase

theorem five_none (P : Pattern) : P.five none = -(P.phase none) := neg_one_smul ℝ _

theorem five_some (P : Pattern) (i) : P.five (some i) = P.four i := rfl

namespace Good
open SmoothBranching.Cc.Pattern.Good

variable {P : Pattern} {w : Bool}

theorem phase_ne (h : P.Good w) (i) : P.phase i ≠ 0 := by
  intro e
  exact (h.null i).1.ne' (congrFun e 0)

theorem five_ne (h : P.Good w) (i) : P.five i ≠ 0 :=
  smul_ne_zero (sign5_ne i) (h.phase_ne i)

theorem five_null (h : P.Good w) (i) : bil η (P.five i) (P.five i) = 0 := by
  rw [five, bil_smul_smul, (h.null i).2, mul_zero]

theorem five_pair (h : P.Good w) {i j} (hij : i ≠ j) :
    bil η (P.five i) (P.five j) ≠ 0 := by
  rw [five, five, bil_smul_left, bil_smul_right]
  exact mul_ne_zero (sign5_ne _) (mul_ne_zero (sign5_ne _) (h.sep _ _ hij).ne)

theorem logic (h : P.Good false) : Crossing P.five := by
  have hb : ∑ i, P.four i = P.phase none := h.balance rfl
  refine ⟨Or.inr (by simp), h.five_ne, h.five_null, h.five_pair, ?_, fun c hc a b => ?_⟩
  · rw [freq, Fintype.sum_option, five_none]
    exact neg_add_eq_zero.mpr hb.symm
  · rw [Fintype.sum_option, five_none, smul_neg] at hc
    let d i := (c (some i) - c none) * Hb.sign i
    have hd : ∑ i, d i • P.phase (some i) = 0 := by
      simp only [d, mul_smul, sub_smul, sum_sub_distrib, ← smul_sum]
      change (∑ i, c (some i) • P.four i) - c none • (∑ i, P.four i) = 0
      rw [hb, sub_eq_add_neg, add_comm]
      exact hc
    have hz : ∀ i, c i = c none
      | none => rfl
      | some i => by
        have he := Fintype.linearIndependent_iff.mp (h.indep rfl) d hd i
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sign_ne i))
    exact (hz a).trans (hz b).symm

theorem write (h : P.Good true) : Crossing P.four := by
  have hw := (h.wr rfl).2.2
  have hb : ∑ i, P.four i = 0 := hw.balance
  refine ⟨Or.inl (by simp), fun i => h.five_ne (some i),
    fun i => h.five_null (some i), fun hij => h.five_pair (Option.some_inj.not.mpr hij),
    hb, fun c hc a b => ?_⟩
  let d i := (c i - c b) * Hb.sign i
  let v := Function.update (fun i => P.phase (some i)) b Hb.red
  have hd : ∑ i, d i • v i = 0 := calc
    ∑ i, d i • v i = ∑ i, (c i - c b) • P.four i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : i = b
      · simp [he, d]
      · rw [show v i = P.phase (some i) from Function.update_of_ne he ..]
        exact mul_smul ..
    _ = 0 := by simp [sub_smul, sum_sub_distrib, ← smul_sum, hb, hc]
  have he := Fintype.linearIndependent_iff.mp (hw.indep b) d hd a
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sign_ne a))

theorem reson_logic (h : P.Good false) : Resonance η P.four 4 := by
  simpa using h.logic.reson.restrict Function.Embedding.some P.five_some

theorem reson_write (h : P.Good true) : Resonance η P.four 3 := by
  simpa using h.write.reson

theorem bil_out (h : P.Good w) (i) : bil η (P.four i) (P.phase none) ≠ 0 := by
  rw [four, signedInputs, bil_smul_left]
  exact mul_ne_zero (sign_ne _) (h.sep _ _ (by simp)).ne

theorem root_zero (h : P.Good true) : charDen η P.four univ = 0 := by
  rw [charDen, h.write.total, bil_zero_left]

theorem denom_ne (h : P.Good w) {r : ℝ} (hr : r ≠ 0) (S : Finset (Fin 4))
    (h₂ : 2 ≤ S.card) (h₃ : S.card ≤ 3) :
    denom η P.four w (r • P.phase none) S ≠ 0 := by
  cases w with
  | false =>
    rw [denom_false]
    exact h.reson_logic.off S h₂ (by omega)
  | true =>
    by_cases hc : S.card = 3
    · obtain ⟨i, hi⟩ := card_eq_one.mp (show Sᶜ.card = 1 by rw [card_compl, hc]; simp)
      have he : S = univ \ {i} := by rw [← hi]; exact (compl_compl S).symm
      rw [denom, ite_eq_left ⟨rfl, hc⟩, he, h.write.comp_freq, bil_neg_left, bil_smul_right]
      exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr (h.bil_out i)))
    · rw [denom, ite_eq_right (fun he => hc he.2)]
      exact h.reson_write.off S h₂ (by omega)

end Good

end Pattern

/-! ## Ray formulas, including a positive screen -/

namespace Rays

def UnitDir (p : V 2) : Prop := p 0 ^ 2 + p 1 ^ 2 = 1

def det (p q : V 2) : ℝ := p 0 * q 1 - p 1 * q 0

structure Transverse (p q : V 2) : Prop where
  unitL : UnitDir p
  unitR : UnitDir q
  ne : det p q ≠ 0

def time (b : ℝ) := (1 + b ^ 2) / 2
def zed (b : ℝ) := (1 - b ^ 2) / 2

def ray (b : ℝ) (p : V 2) : V 4 :=
  ![time b, b * p 0, b * p 1, zed b]

def scr (b : ℝ) (p : V 2) : Fin 2 → V 4 :=
  ![![0, -p 1, p 0, 0],
    ![0, -(zed b / time b) * p 0, -(zed b / time b) * p 1, b / time b]]

theorem time_pos (b : ℝ) : 0 < time b := by unfold time; positivity

theorem bil_four (v w : V 4) :
    bil η v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [bil, dotProduct, Fin.sum_univ_four, eta_mulVec_apply]

theorem bil_red (b) (p : V 2) : bil η (ray b p) Hb.red = -1 := by
  simp [bil_four, ray, Hb.red, time, zed]; rarith

variable {b r : ℝ} {p q : V 2}

theorem UnitDir.eq (hp : UnitDir p) : p 0 ^ 2 + p 1 ^ 2 = 1 := hp

theorem UnitDir.neg (hp : UnitDir p) : UnitDir (-p) := by
  simpa [UnitDir] using hp

theorem ray_null (hp : UnitDir p) (b) : Hb.PastNull (ray b p) := by
  refine ⟨time_pos _, ?_⟩
  simp [bil_four, ray, time, zed]
  rarith [hp.eq * b^2]

theorem ray_one (p) : ray 1 p = ![1, p 0, p 1, 0] := by
  norm_num [ray, time, zed]

theorem ray_oppo (hp : UnitDir p) : bil η (ray 1 p) (ray 1 (-p)) = -2 := by
  simp [bil_four, ray_one]
  rarith [hp.eq]

theorem scr_good (hp : UnitDir p) (b) : MinkScreen (ray b p) (scr b p) := by
  have ht := time_pos b
  have hs : zed b ^ 2 + b ^ 2 = time b ^ 2 := by unfold zed time; rarith
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, sp_apply, scr, ray]
    · rarith
    · rarith [hp.eq * (b * zed b / time b)]
  · fin_cases i <;> fin_cases j <;> simp [bil_four, scr]
    · rarith [hp.eq]
    · rarith
    · rarith
    · field_simp
      rarith [hs, hp.eq * zed b^2]
  · simp [Matrix.det_fin_three, sp_apply, scr, ray]
    field_simp
    rarith [hs, hp.eq * (b^2 + zed b^2), ht * ht]

theorem red_null (hr : 0 < r) : Hb.PastNull (r • Hb.red) := by
  simp [Hb.PastNull, Hb.red, bil_four, hr]

theorem red_scr (hr : 0 < r) : MinkScreen (r • Hb.red) redScreen := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · fin_cases i <;> simp [redScreen]
  · fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, sp_apply, redScreen, Hb.red]
  · fin_cases i <;> fin_cases j <;> simp [bil_four, redScreen]
  · simpa [Matrix.det_fin_three, sp_apply, redScreen, Hb.red] using hr

/-! ## Four inputs -/

def speed (b : ℝ) : Fin 4 → ℝ := ![b, b, 1, 1]
def dir (p q : V 2) : Fin 4 → V 2 := ![p, -p, q, -q]
def inp (b : ℝ) (p q : V 2) (i) := ray (speed b i) (dir p q i)
def inpScr (b : ℝ) (p q : V 2) (i) := scr (speed b i) (dir p q i)

theorem dir_unit (hp : UnitDir p) (hq : UnitDir q) (i) : UnitDir (dir p q i) := by
  fin_cases i
  · exact hp
  · exact hp.neg
  · exact hq
  · exact hq.neg

theorem balance (b p q) :
    ∑ i, Hb.sign i • inp b p q i = (b ^ 2 - 1) • Hb.red := by
  funext j
  rw [Fin.sum_univ_four]
  fin_cases j <;>
    simp [Hb.sign, inp, speed, dir, ray, Hb.red, time, zed]
  rarith

theorem relation (ht : Transverse p q) (hb : b ≠ 0) (c : Fin 4 → ℝ)
    (he : ∑ i, c i • inp b p q i = r • Hb.red) :
    (∀ i, c i = c 0 * Hb.sign i) ∧ r = c 0 * (b ^ 2 - 1) := by
  rw [Fin.sum_univ_four] at he
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  simp [inp, speed, dir, ray, Hb.red] at h₁ h₂
  have hc₁ : c 1 = c 0 := by
    apply mul_right_cancel₀ (mul_ne_zero hb ht.ne)
    unfold det
    rarith [h₁ * q 1, h₂ * q 0]
  have hc₃ : c 3 = c 2 := by
    apply mul_right_cancel₀ ht.ne
    unfold det
    rarith [h₁ * p 1, h₂ * p 0]
  rw [hc₁, hc₃] at he
  have h₀ := congrFun he 0
  have h₃ := congrFun he 3
  simp [inp, speed, dir, ray, time, zed, Hb.red] at h₀ h₃
  refine ⟨fun i => ?_, by rarith [h₃]⟩
  have hc₂ : c 2 = -c 0 := by rarith [h₀, h₃]
  fin_cases i <;> simp [hc₁, hc₃, hc₂, Hb.sign]

theorem rel_zero (ht : Transverse p q) (hb : b ≠ 0) (c : Fin 4 → ℝ)
    (he : ∑ i, c i • inp b p q i = r • Hb.red)
    (j) (hj : c j = 0) :
    (∀ i, c i = 0) ∧ r = 0 := by
  obtain ⟨hc, hr⟩ := relation ht hb c he
  rw [hc j] at hj
  have hz := (mul_eq_zero.mp hj).resolve_right (sign_ne j)
  exact ⟨fun i => by rw [hc i, hz, zero_mul], by rw [hr, hz, zero_mul]⟩

theorem indep (ht : Transverse p q) (hb : b ≠ 0) (hb' : b ^ 2 - 1 ≠ 0) :
    LinearIndependent ℝ (inp b p q) := by
  refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
  obtain ⟨hc, hr⟩ := relation ht hb c (r := 0) (by rw [he, zero_smul])
  have hz := (mul_eq_zero.mp hr.symm).resolve_right hb'
  rw [hc i, hz, zero_mul]

theorem update_indep (ht : Transverse p q) (hb : b ≠ 0) (j) :
    LinearIndependent ℝ (Function.update (inp b p q) j Hb.red) := by
  refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
  let d := Function.update c j 0
  have hd : ∑ i, d i • inp b p q i = (-c j) • Hb.red := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, ← he]
    rw [← Fintype.sum_ite_eq' j (fun i => c i • Hb.red)]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : k = j <;> simp [d, e]
  obtain ⟨hz, hr⟩ := rel_zero ht hb d hd j (by simp [d])
  by_cases e : i = j
  · rw [e]; exact neg_eq_zero.mp hr
  · simpa [d, e] using hz i

theorem red_perp {v : V 4} (hz : bil η v Hb.red = 0) (hn : bil η v v ≤ 0) :
    v = (v 0) • Hb.red := by
  simp [bil_four, Hb.red] at hz hn
  have he : v 3 = -v 0 := by rarith [hz]
  rw [he] at hn
  funext i
  fin_cases i <;> simp [he, Hb.red]
  · by_contra h; rarith [sq_pos_of_ne_zero h, hn, sq_nonneg (v 2)]
  · by_contra h; rarith [sq_pos_of_ne_zero h, hn, sq_nonneg (v 1)]

theorem inp_sep (ht : Transverse p q) (hb : b ≠ 0) {i j} (hij : i ≠ j) :
    bil η (inp b p q i) (inp b p q j) < 0 := by
  by_contra! hn
  let v := inp b p q i - inp b p q j
  have nul (a) : bil η (inp b p q a) (inp b p q a) = 0 :=
    (ray_null (dir_unit ht.unitL ht.unitR a) _).2
  have hv : v = (v 0) • Hb.red := by
    apply red_perp
    · simp [v, bil_sub_left, inp, bil_red]
    · unfold v
      rw [bil_sub_self (isSymm_eta _), nul, nul]
      rarith [hn]
  obtain ⟨a, ha⟩ : ({i, j}ᶜ : Finset (Fin 4)).Nonempty := by
    rw [← card_pos, card_compl, card_pair hij, Fintype.card_fin]; decide
  simp at ha
  let c (k) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have he : ∑ k, c k • inp b p q k = (v 0) • Hb.red := by
    rw [← hv]
    simp [c, sub_smul, sum_sub_distrib, ite_smul, v]
  have hz := (rel_zero ht hb c he a (by simp [c, ha])).1 i
  simp [c, hij] at hz

/-! ## Rationality -/

def rat : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem in_rat (t : ℚ) : (t : ℝ) ∈ rat := ⟨t, rfl⟩

theorem has_rat {x : ℝ} (hx : x ∈ rat) : ∃ t : ℚ, x = (t : ℝ) := by
  obtain ⟨t, ht⟩ := hx
  exact ⟨t, ht.symm⟩

structure Valid (p q : V 2) : Prop extends Transverse p q where
  ratL (i) : p i ∈ rat
  ratR (i) : q i ∈ rat

theorem speed_rat (hb : b ∈ rat) (i) : speed b i ∈ rat := by
  fin_cases i <;> simp [speed, hb]

theorem dir_rat (hp : Valid p q) (i j) : dir p q i j ∈ rat := by
  fin_cases i <;> simp [dir, hp.ratL, hp.ratR]

theorem time_rat (hb : b ∈ rat) : time b ∈ rat :=
  rat.div_mem (rat.add_mem rat.one_mem (rat.pow_mem hb _)) (ofNat_mem _ _)

theorem zed_rat (hb : b ∈ rat) : zed b ∈ rat :=
  rat.div_mem (rat.sub_mem rat.one_mem (rat.pow_mem hb _)) (ofNat_mem _ _)

theorem ray_rat (hb : b ∈ rat) (hp : ∀ j, p j ∈ rat) (i) : ray b p i ∈ rat := by
  fin_cases i
  · exact time_rat hb
  · exact rat.mul_mem hb (hp _)
  · exact rat.mul_mem hb (hp _)
  · exact zed_rat hb

theorem scr_rat (hb : b ∈ rat) (hp : ∀ i, p i ∈ rat) (i j) : scr b p i j ∈ rat := by
  have h := rat.div_mem (zed_rat hb) (time_rat hb)
  fin_cases i <;> fin_cases j <;> simp [scr, hp]
  · exact rat.mul_mem h (hp _)
  · exact rat.mul_mem h (hp _)
  · exact rat.div_mem hb (time_rat hb)

/-! ## Patterns -/

def pat (b r : ℝ) (p q : V 2) : Pattern where
  phase
    | none => r • Hb.red
    | some i => inp b p q i
  scr
    | none => redScreen
    | some i => inpScr b p q i

def write (p q) := pat 1 1 p q

def logic (b p q) := pat b (b ^ 2 - 1) p q

def k (b p q) (i) := Hb.sign i • inp b p q i

theorem pat_four (b r p q) : (pat b r p q).four = k b p q := rfl

theorem pat_out (b r p q) : (pat b r p q).phase none = r • Hb.red := rfl

theorem write_out (p q) : (write p q).phase none = Hb.red := one_smul ℝ _

theorem k_univ (b p q) : freq (k b p q) univ = (b ^ 2 - 1) • Hb.red :=
  balance b p q

theorem k_null (hp : UnitDir p) (hq : UnitDir q) (b i) :
    bil η (k b p q i) (k b p q i) = 0 := by
  rw [k, bil_smul_smul, inp, (ray_null (dir_unit hp hq i) _).2, mul_zero]

theorem k_red (b p q i) : bil η (k b p q i) Hb.red = -Hb.sign i := by
  simp [k, bil_smul_left, inp, bil_red]

theorem pat_good (hv : Valid p q) (hb : b ≠ 0) (hr : 0 < r)
    (hbr : b ∈ rat) (hrr : r ∈ rat) (w : Bool)
    (hw : w = true → b = 1 ∧ r = 1)
    (hl : w = false → r = b ^ 2 - 1) :
    (pat b r p q).Good w := by
  have ho (i) : bil η ((pat b r p q).phase (some i)) ((pat b r p q).phase none) < 0 := by
    change bil η (inp b p q i) (r • Hb.red) < 0
    rw [bil_smul_right, inp, bil_red]; rarith [hr]
  refine {
    null := ?_
    sep := ?_
    scr := ?_
    wr := fun h => ?_
    balance := fun h => ?_
    indep := fun h => indep hv.toTransverse hb ((hl h) ▸ hr.ne')
    phase_rat := ?_
    scr_rat := ?_
  }
  · rintro (_|i)
    · exact red_null hr
    · exact ray_null (dir_unit hv.unitL hv.unitR i) _
  · rintro (_|i) (_|j) hij
    · exact (hij rfl).elim
    · rw [bil_comm (isSymm_eta _)]; exact ho j
    · exact ho i
    · exact inp_sep hv.toTransverse hb (fun e => hij (congrArg some e))
  · rintro (_|i)
    · exact red_scr hr
    · exact scr_good (dir_unit hv.unitL hv.unitR i) _
  · obtain ⟨rfl, rfl⟩ := hw h
    refine ⟨one_smul ℝ _, rfl, ⟨?_, update_indep hv.toTransverse hb, fun i => ?_⟩⟩
    · simpa [pat] using balance 1 p q
    · simpa only [pat_out, one_smul] using ho i
  · rw [hl h]; exact balance _ _ _
  · rintro (_|i) j
    · exact has_rat (rat.mul_mem hrr (show Hb.red j ∈ rat by fin_cases j <;> simp [Hb.red]))
    · exact has_rat (ray_rat (speed_rat hbr i) (dir_rat hv i) j)
  · rintro (_|i) a j
    · apply has_rat
      change redScreen a j ∈ rat
      fin_cases a <;> fin_cases j <;> simp [redScreen]
    · exact has_rat (scr_rat (speed_rat hbr i) (dir_rat hv i) a j)

theorem write_good (hv : Valid p q) : (write p q).Good true :=
  pat_good hv one_ne_zero one_pos rat.one_mem rat.one_mem _ (by simp) (by simp)

theorem gap_pos (hb : 1 < b) : 0 < b ^ 2 - 1 := by rarith [hb, hb * hb]

theorem logic_good (hv : Valid p q) (hb : 1 < b) (hr : b ∈ rat) :
    (logic b p q).Good false :=
  pat_good hv (by rarith [hb]) (gap_pos hb) hr
    (rat.sub_mem (rat.pow_mem hr _) rat.one_mem) _ (by simp) (by simp)

/-! ## Pole limits for these choices -/

section

variable {b' : ℕ → ℝ} {p' q' : ℕ → V 2}

theorem speed_limit (hb : Tendsto b' atTop (𝓝 b)) (i) :
    Tendsto (fun n => speed (b' n) i) atTop (𝓝 (speed b i)) := by
  fin_cases i
  · exact hb
  · exact hb
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem dir_limit (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q)) (i) :
    Tendsto (fun n => dir (p' n) (q' n) i) atTop (𝓝 (dir p q i)) := by
  fin_cases i
  · exact hp
  · exact hp.neg
  · exact hq
  · exact hq.neg

theorem time_limit (hb : Tendsto b' atTop (𝓝 b)) :
    Tendsto (fun n => time (b' n)) atTop (𝓝 (time b)) :=
  (tendsto_const_nhds.add (hb.pow 2)).div_const _

theorem zed_limit (hb : Tendsto b' atTop (𝓝 b)) :
    Tendsto (fun n => zed (b' n)) atTop (𝓝 (zed b)) :=
  (tendsto_const_nhds.sub (hb.pow 2)).div_const _

theorem ray_limit (hb : Tendsto b' atTop (𝓝 b)) (hp : Tendsto p' atTop (𝓝 p)) :
    Tendsto (fun n => ray (b' n) (p' n)) atTop (𝓝 (ray b p)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact time_limit hb
  · exact hb.mul (tendsto_pi_nhds.mp hp 0)
  · exact hb.mul (tendsto_pi_nhds.mp hp 1)
  · exact zed_limit hb

theorem scr_limit (hb : Tendsto b' atTop (𝓝 b)) (hp : Tendsto p' atTop (𝓝 p)) :
    Tendsto (fun n => scr (b' n) (p' n)) atTop (𝓝 (scr b p)) := by
  have hz := ((zed_limit hb).div (time_limit hb) (time_pos b).ne').neg
  have hx := tendsto_pi_nhds.mp hp
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact (hx 1).neg
  · exact hx 0
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hz.mul (hx 0)
  · exact hz.mul (hx 1)
  · exact hb.div (time_limit hb) (time_pos b).ne'

theorem inpScr_limit (hb : Tendsto b' atTop (𝓝 b))
    (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q)) (i) :
    Tendsto (fun n => inpScr (b' n) (p' n) (q' n) i) atTop (𝓝 (inpScr b p q i)) :=
  scr_limit (speed_limit hb i) (dir_limit hp hq i)

theorem k_limit (hb : Tendsto b' atTop (𝓝 b))
    (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q)) :
    Tendsto (fun n => k (b' n) (p' n) (q' n)) atTop (𝓝 (k b p q)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.smul
    (ray_limit (speed_limit hb i) (dir_limit hp hq i))

variable {I : Type} [Fintype I] (T : JetTable I)
    {h : ℕ → Fin 4 → I → ℂ} {h₀ : Fin 4 → I → ℂ}

theorem gap_ratio (hv : Valid p q) (hb : 1 < b) (i) :
    (b ^ 2 - 1) / charDen η (k b p q) (univ \ {i}) =
      (2 * bil η (freq (k 1 p q) (univ \ {i})) Hb.red)⁻¹ := by
  have hf (x : ℝ) :
      freq (k x p q) (univ \ {i}) = (x ^ 2 - 1) • Hb.red - k x p q i := by
    rw [eq_sub_iff_add_eq, add_comm, freq_leaf_add _ (mem_univ _), k_univ]
  have hz : bil η Hb.red Hb.red = 0 := by
    simpa using (red_null zero_lt_one).2
  rw [charDen, hf, hf, one_pow, sub_self, zero_smul, zero_sub, bil_neg_left, k_red,
    bil_sub_self (isSymm_eta _), k_null hv.unitL hv.unitR, bil_smul_smul, hz,
    bil_smul_left, bil_comm (isSymm_eta _) Hb.red, k_red]
  field_simp [(gap_pos hb).ne', sign_ne]
  ring

/-- Limit from logic to writing (amplitudes arbitrary). -/
theorem logic_limit (hv : Valid p q)
    (hb : Tendsto b' atTop (𝓝 1)) (hb' : ∀ n, 1 < b' n)
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => (b' n ^ 2 - 1) •
        output T (k (b' n) p q) (charDen η (k (b' n) p q)) univ (h n)) atTop
      (𝓝 (kernel T (k 1 p q) (denom η (k 1 p q) true Hb.red) true h₀)) := by
  refine write_limit T η (k_limit hb tendsto_const_nhds tendsto_const_nhds)
    hh (Fintype.card_fin _) ?_ _ (write_good hv).write.at_pair (fun i => ?_)
  · simpa using (hb.pow 2).sub_const 1
  · exact tendsto_const_nhds.congr (fun n => (gap_ratio hv (hb' n) i).symm)

def trio : Finset (Fin 4) := univ \ {3}

theorem forward_zero (p) : k 1 p p 0 = ray 1 p := one_smul ℝ _
theorem forward_one (p) : k 1 p p 1 = ray 1 (-p) := one_smul ℝ _
theorem forward_two (p) : k 1 p p 2 = -(ray 1 p) := neg_one_smul ℝ _
theorem forward_three (p) : k 1 p p 3 = -(ray 1 (-p)) := neg_one_smul ℝ _

theorem forward_pole (hp : UnitDir p) (i) (hi : i ∈ trio) :
    charDen η (k 1 p p) (trio \ {i}) = 0 ↔ i = 1 := by
  have pair (a b) (hne : a ≠ b) :
      charDen η (k 1 p p) {a,b} = 2 * bil η (k 1 p p a) (k 1 p p b) := by
    rw [charDen, freq, sum_pair hne, bil_add_self (isSymm_eta _),
      k_null hp hp, k_null hp hp, zero_add, add_zero]
  rw [show trio = {0, 1, 2} by decide] at hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [show trio \ {0} = {2,1} by decide, pair _ _ (by decide), forward_two,
      forward_one, bil_neg_left, ray_oppo hp]
    norm_num
  · rw [show trio \ {1} = {0,2} by decide, pair _ _ (by decide), forward_zero,
      forward_two, bil_neg_right, (ray_null hp _).2]
    simp
  · rw [show trio \ {2} = {0,1} by decide, pair _ _ (by decide), forward_zero,
      forward_one, ray_oppo hp]
    norm_num

def smallPole (p q : V 2) : ℝ :=
  charDen η (k 1 p q) {0,2}

/-- Forward limit of the cubic sub-output. -/
theorem forward_limit (hp : UnitDir p)
    (hp' : Tendsto p' atTop (𝓝 p)) (hq' : Tendsto q' atTop (𝓝 p))
    (hv : ∀ n, Valid (p' n) (q' n))
    (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => smallPole (p' n) (q' n) • output T (k 1 (p' n) (q' n))
        (charDen η (k 1 (p' n) (q' n))) trio (h n)) atTop
      (𝓝 (binary T (ray 1 (-p)) 0 (h₀ 1)
        (binary T (ray 1 p) (-(ray 1 p)) (h₀ 0) (h₀ 2)))) := by
  have hm := cubic_limit T η
    (k_limit (tendsto_const_nhds (x := 1)) hp' hq') hh
    (by decide) (by decide) (forward_pole hp)
    (Eventually.of_forall fun n => (write_good (hv n)).write.at_pair _ (by decide))
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  rw [show trio \ {1} = {0,2} by decide, output_two _ _ _ _ h02,
    freq, sum_pair h02, forward_one, forward_zero, forward_two, add_neg_cancel] at hm
  exact hm

end

end Rays

/-! ## Kinematic factor for the soft pole

The soft formula will involve a scalar depending on
amplitudes times a fixed tensor. Here we introduce that
tensor and record its Lorenz condition. We also calculate
its TT coordinates for write patterns.
-/

open Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

def sqTen (ζ : V 4) : Ten ℝ :=
  (2⁻¹ : ℝ) • (symGauge ζ *ᵥ ζ)

theorem sqTen_ix (ζ i j) : sqTen ζ (ix i j) = ζ i * ζ j := by
  rw [sqTen, Pi.smul_apply, symGauge_ix, smul_eq_mul]
  ring

theorem sqTen_mat (ζ) : mat (sqTen ζ) = Matrix.vecMulVec ζ ζ :=
  Matrix.ext fun i j => sqTen_ix ζ i j

theorem sqTen_neg (ζ) : sqTen (-ζ) = sqTen ζ := by
  exact ten_ext fun i j => by simp [sqTen_ix]

def soft (k : Fin 4 → V 4) (w : V 4) : Ten ℝ :=
  ∑ i, (2 * bil η (-(k i)) w)⁻¹ • sqTen (k i)

theorem sqTen_lorenz {g : Ten ℝ} {ζ} (hg : mat g = η)
    (hζ : bil η ζ ζ = 0) (w) :
    lorenz g w *ᵥ sqTen ζ = bil η ζ w • ζ := by
  have hd : (mat g).det ≠ 0 := hg.symm ▸ (lorentz_eta 4).det_ne
  have ht : tr g (sqTen ζ) = 0 := by
    rw [tr, sqTen, dotProduct_smul, ← tr, tr_symGauge, hg, inv_eta, ← bil, hζ,
      mul_zero, smul_zero]
  rw [lorenz_formula hd, ht, zero_div, zero_smul, sub_zero, hg, inv_eta,
    sqTen_mat, Matrix.vecMulVec_mulVec, op_smul_eq_smul, bil]

theorem soft_lorenz {g : Ten ℝ} {k : Fin 4 → V 4} {w}
    (hg : mat g = η) (h : Crossing k) (hne : ∀ i, bil η (k i) w ≠ 0) :
    lorenz g w *ᵥ soft k w = 0 := by
  rw [soft, Matrix.mulVec_sum]
  calc
    _ = ∑ i, (-2⁻¹ : ℝ) • k i := by
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, sqTen_lorenz hg (h.null i), ← mul_smul,
        bil_neg_left, mul_neg, inv_neg, mul_inv, neg_mul, mul_assoc,
        inv_mul_cancel₀ (hne i), mul_one]
    _ = 0 := by rw [← Finset.smul_sum, ← freq, h.total, smul_zero]

namespace Rays

def shear (p : V 2) : V 2 :=
  ![(p 0 ^ 2 - p 1 ^ 2) / 2, -(p 0 * p 1)]

theorem shear_neg (p) : shear (-p) = shear p := by simp [shear]

theorem shear_ray (p) : screen redScreen *ᵥ sqTen (ray 1 p) = shear p := by
  rw [screen_mulVec, sqTen_mat]
  funext i
  simp only [← bil.eq_def, bil_vecMulVec]
  fin_cases i <;> simp [redScreen, ray_one, shear, sq]

theorem soft_screen (p q) :
    screen redScreen *ᵥ soft (k 1 p q) Hb.red = shear p - shear q := by
  rw [soft, Matrix.mulVec_sum]
  simp only [bil_neg_left, k_red, neg_neg, Matrix.mulVec_smul]
  rw [Fin.sum_univ_four]
  simp [k, inp, speed, dir, Hb.sign, sqTen_neg, shear_ray, shear_neg]
  module

/-! ## Reflection choices

The shear difference gives one TT axis when the directions
are reflections: swapping coordinates for axis 0 and flipping
the second coordinate for axis 1. It is nonzero precisely
when the pair is transverse. We need such rational directions
approaching each other, i.e., approaching the reflection line.
-/

def reflect (a : Fin 2) (p : V 2) : V 2 :=
  if a = 0 then ![p 1, p 0] else ![p 0, -p 1]

theorem reflect_shear (a p) :
    shear p - shear (reflect a p) = Pi.single a (det p (reflect a p)) := by
  funext i
  fin_cases a <;> fin_cases i <;> simp [shear, reflect, det] <;> rarith

theorem soft_axis (a p) :
    screen redScreen *ᵥ soft (k 1 p (reflect a p)) Hb.red =
      Pi.single a (det p (reflect a p)) :=
  (soft_screen _ _).trans (reflect_shear _ _)

theorem reflect_unit (a) {p} (hp : UnitDir p) : UnitDir (reflect a p) := by
  fin_cases a <;> simp [UnitDir, reflect] <;> rarith [hp.eq]

theorem reflect_rat (a) {p : V 2} (hp : ∀ i, p i ∈ rat) (i) :
    reflect a p i ∈ rat := by
  fin_cases a <;> fin_cases i <;> simp [reflect, hp]

theorem reflect_limit (a) {p : ℕ → V 2} {p₀} (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n => reflect a (p n)) atTop (𝓝 (reflect a p₀)) := by
  have h := tendsto_pi_nhds.mp hp
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases a <;> fin_cases i
  · exact h 1
  · exact h 0
  · exact h 0
  · exact (h 1).neg

def arc (t : ℝ) : V 2 :=
  ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]

theorem arc_unit (t) : UnitDir (arc t) := by
  simp [UnitDir, arc]
  field_simp
  ring

theorem arc_rat {t} (ht : t ∈ rat) (i) : arc t i ∈ rat := by
  have hs := rat.pow_mem ht 2
  have hd := rat.add_mem rat.one_mem hs
  fin_cases i
  · exact rat.div_mem (rat.sub_mem rat.one_mem hs) hd
  · exact rat.div_mem (rat.mul_mem (ofNat_mem _ 2) ht) hd

theorem arc_limit {t : ℕ → ℝ} {x} (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun n => arc (t n)) atTop (𝓝 (arc x)) := by
  have hd := (ht.pow 2).const_add 1
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact ((ht.pow 2).const_sub 1).div hd (by positivity)
  · exact (ht.const_mul 2).div hd (by positivity)

def center (a : Fin 2) : ℝ :=
  if a = 0 then Real.sqrt 2 - 1 else 0

theorem center_mem (a) : 0 ≤ center a ∧ center a < 1 := by
  rw [center]
  split
  · have hl : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hu : Real.sqrt 2 < 2 := by norm_num
    exact ⟨by rarith [hl], by rarith [hu]⟩
  · exact ⟨le_rfl, one_pos⟩

theorem center_eq : 1 - center 0 ^ 2 = 2 * center 0 := by
  rw [center, ite_eq_left rfl]
  rarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem center_fixed (a) : reflect a (arc (center a)) = arc (center a) := by
  fin_cases a
  · simp [reflect, arc, center_eq]
  · simp [reflect, arc, center]

theorem arc_det (a) {t} (ht : center a < t) (hu : t < 1) :
    det (arc t) (reflect a (arc t)) < 0 := by
  have hp := lt_of_le_of_lt (center_mem a).1 ht
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hx : 0 < arc t 0 := div_pos (by rarith [hu, hp * hu]) hd
  have hy : 0 < arc t 1 := div_pos (mul_pos two_pos hp) hd
  fin_cases a
  · change center 0 < t at ht
    have hm : arc t 0 < arc t 1 := (div_lt_div_iff_of_pos_right hd).mpr (by
      rarith [center_eq, ht, hp * ht, (center_mem 0).1 * ht])
    simp [det, reflect]; rarith [hx * hm, hy * hm]
  · simp [det, reflect]; rarith [hx * hy]

theorem rat_seq (x : ℝ) : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 x) ∧
    (∀ n, x < t n) ∧ ∀ n, t n ∈ rat := by
  obtain ⟨u, _, hl, hu⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono x
  exact ⟨_, hu, hl, fun n => in_rat (u n)⟩

theorem exists_dirs (a : Fin 2) :
    ∃ (p : V 2) (p' : ℕ → V 2), UnitDir p ∧ Tendsto p' atTop (𝓝 p) ∧
      Tendsto (fun n => reflect a (p' n)) atTop (𝓝 p) ∧
      ∀ n, Valid (p' n) (reflect a (p' n)) := by
  obtain ⟨t, ht, hl, hr⟩ := rat_seq (center a)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (center_mem a).2))
  have hd := arc_limit (ht.comp (tendsto_add_atTop_nat k))
  refine ⟨_, _, arc_unit _, hd, ?_, fun n => ?_⟩
  · have he := reflect_limit a hd
    rwa [center_fixed] at he
  · have hu := arc_unit (t (n+k))
    have hv := arc_rat (hr (n+k))
    have hn := arc_det a (hl (n+k)) (hk (n+k) (by omega))
    exact ⟨⟨hu, reflect_unit a hu, hn.ne⟩, hv, reflect_rat a hv⟩

end Rays

/-! ## Change of frame

For later use in this calculation we also set up the
kinematics of pulling back from the actual gate to Minkowski
by a linear change of coordinates `F`.

* The overall principal symbol scaling.
* The linear transformation of waves, intertwining Lorenz
  and TT (real algebra here).
* The smooth change of field values. This is a pullback with
  a *fixed* overall normalization (not depending on position
  or varying field value). Its derivative at the background
  is the desired transformation on amplitudes.

We normalize the target background to decode to η.
-/

open EAlg.Reduced
open scoped ContDiff

local notation "G" => Ten ℝ

def mink : G := encode η

theorem mink_good : Good mink := good_encode (sliced_eta _)

theorem mink_size : size mink = 0 := size_encode_eta

theorem mink_decode : decode mink = η :=
  decode_encode_sliced (sliced_eta _)

theorem mink_mat : mat (body mink) = η := by
  simpa [decode, mink_size] using mink_decode

theorem mink_den : Reduced.den mink = 1 := by
  rw [Reduced.den, invG, mink_mat, inv_eta, eta_zero, neg_neg]

theorem mink_psym : psym mink = η := by
  simp [psym, mink_den, invG, mink_mat, inv_eta]

theorem mink_theta : theta 0 mink = 0 := by simp [theta, mink_size]

theorem mink_phys : phys 0 mink = body mink := by simp [phys, mink_theta]

theorem mink_quad (ζ) : quadChar (body mink) ζ = bil η ζ ζ := by
  rw [quadChar, mink_mat, inv_eta]; rfl

theorem phys_deriv (σ : ℝ) (u k : G) :
    fderiv ℝ (phys σ) u k = Real.exp (theta σ u) • (lift u *ᵥ k) := by
  exact fderiv_phys σ u k

namespace FrameUse

def ratio (u : G) (b : ℝ) := b ^ 2 * Reduced.den u

def H (F : Mat 4 4) := Fᵀ.mulVecLin

variable {P : Pattern} {u : G} {b : ℝ} {F : Mat 4 4}
    {ξ : Option (Fin 4) → V 4} {e : Option (Fin 4) → Fin 2 → V 4}
    (h : FrameUse P u b F ξ e)

include h

theorem sq_ne : b ^ 2 ≠ 0 := pow_ne_zero _ h.pos.ne'

theorem ratio_ne : ratio u b ≠ 0 := mul_ne_zero h.sq_ne h.good.den_pos.ne'

theorem det : F.det ≠ 0 := by
  have hd : (pull (mat (body u)) F).det ≠ 0 := by
    rw [pull, h.gram, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ h.sq_ne) (lorentz_eta 4).det_ne
  exact (pull_det_ne_iff.mp hd).2

theorem detT : Fᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact h.det

theorem push : F * η * Fᵀ = b ^ 2 • invG u := by
  have hi : (pull (mat (body u)) F)⁻¹ = (b ^ 2)⁻¹ • η := by
    apply Matrix.inv_eq_right_inv
    rw [pull, h.gram, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ h.sq_ne,
      eta_mul_eta]
  rw [invG, ← push_inv_pull _ h.det, hi, Matrix.mul_smul, Matrix.smul_mul,
    smul_inv_smul₀ h.sq_ne]

theorem covectors (x y) :
    bil η (H F x) (H F y) = b ^ 2 * bil (invG u) x y := by
  change bil η (Fᵀ *ᵥ x) (Fᵀ *ᵥ y) = _
  rw [bil_mulVec_left, bil_mulVec_right, Matrix.transpose_transpose, h.push, smul_bil]

theorem scales : Scales (psym u) η (ratio u b) (H F) where
  ne := h.ratio_ne
  bil_eq x y := by
    rw [h.covectors, psym, smul_bil, ratio, mul_assoc,
      mul_inv_cancel_left₀ h.good.den_pos.ne']

theorem phase_map (i) : P.phase i = H F (ξ i) := by
  change P.phase i = Fᵀ *ᵥ ξ i
  rw [h.phase, Matrix.transpose_nonsing_inv, mulVec_inv_mulVec₀ h.detT]

theorem four_map (i) : P.four i = H F (signedInputs ξ i) := by
  simp [Pattern.four, signedInputs, h.phase_map]

theorem mismatch_map (r : ℝ) : r • P.phase none = H F (r • ξ none) := by
  rw [map_smul, h.phase_map]

variable {w : Bool}

theorem denom_ne (hp : P.Good w) {r : ℝ} (hr : r ≠ 0)
    (S : Finset (Fin 4)) (h₂ : 2 ≤ S.card) (h₃ : S.card ≤ 3) :
    denom (psym u) (signedInputs ξ) w (r • ξ none) S ≠ 0 := by
  have hn := hp.denom_ne hr S h₂ h₃
  rw [h.scales.denom_eq h.four_map w (h.mismatch_map r)] at hn
  exact right_ne_zero_of_mul hn

theorem null (hp : P.Good w) (i) : bil (invG u) (ξ i) (ξ i) = 0 := by
  have hn := (hp.null i).2
  rw [h.phase_map, h.covectors] at hn
  exact (mul_eq_zero.mp hn).resolve_left h.sq_ne

/-! ### Waves -/

/-- Real amplitude map to Minkowski, with body-unit normalization. -/
def wave (u : G) (b : ℝ) (F : Mat 4 4) : Mat 10 10 :=
  (lift mink)⁻¹ * ((b ^ 2)⁻¹ • (pullMat F * lift u))

omit h in
theorem wave_lift (v) : lift mink *ᵥ wave u b F *ᵥ v =
    (b ^ 2)⁻¹ • (pullMat F *ᵥ lift u *ᵥ v) := by
  rw [wave, ← Matrix.mulVec_mulVec, mulVec_inv_mulVec₀ (lift_det mink_good),
    Matrix.smul_mulVec, Matrix.mulVec_mulVec]

theorem wave_trace (v) :
    tr (body mink) (lift mink *ᵥ wave u b F *ᵥ v) =
      tr (body u) (lift u *ᵥ v) := by
  rw [wave_lift, tr_trace, tr_trace, map_smul, mat_pullMat, mink_mat, inv_eta,
    Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, h.push, Matrix.smul_mul,
    Matrix.trace_smul, inv_smul_smul₀ h.sq_ne, invG]

theorem wave_sC (ζ v) :
    sC mink (Fᵀ *ᵥ ζ) *ᵥ wave u b F *ᵥ v = Fᵀ *ᵥ sC u ζ *ᵥ v := by
  rw [sC, sC, ← Matrix.mulVec_mulVec, lorenz_formula mink_good.det_ne,
    ← Matrix.mulVec_mulVec, lorenz_formula h.good.det_ne,
    Matrix.mulVec_sub, Matrix.mulVec_smul, h.wave_trace, wave_lift, map_smul,
    mat_pullMat, Matrix.smul_mulVec, mink_mat, inv_eta]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ F η,
    Matrix.mulVec_mulVec _ (F * η), h.push, Matrix.smul_mulVec,
    Matrix.mulVec_smul, inv_smul_smul₀ h.sq_ne, ← Matrix.mulVec_mulVec, invG]

theorem wave_lorenz (i v) :
    sC mink (P.phase i) *ᵥ wave u b F *ᵥ v = 0 ↔ sC u (ξ i) *ᵥ v = 0 := by
  rw [h.phase_map]
  change sC mink (Fᵀ *ᵥ ξ i) *ᵥ _ = 0 ↔ _
  rw [h.wave_sC]
  exact (mulVec_injective_iff_det_ne.mpr h.detT).eq_iff' (Matrix.mulVec_zero _)

theorem wave_screen_bil (hp : P.Good w) (i) {v}
    (hv : sC u (ξ i) *ᵥ v = 0) (j k) :
    bil (mat (lift mink *ᵥ wave u b F *ᵥ v)) (P.scr i j) (P.scr i k) =
      bil (mat (lift u *ᵥ v)) (e i j) (e i k) := by
  have hz (x : V 4) (hx : ξ i ⬝ᵥ x = 0) :
      bil (mat (lift u *ᵥ v)) x ((mat (body u))⁻¹ *ᵥ ξ i) = 0 := by
    rw [sC, ← Matrix.mulVec_mulVec, lorenz_formula h.good.det_ne, sub_eq_zero] at hv
    rw [bil, hv, dotProduct_smul, dotProduct_comm x, hx, smul_zero]
  have hs (j) : ξ i ⬝ᵥ (F *ᵥ P.scr i j) = 0 := by
    rw [← transpose_mulVec_dot]
    change H F (ξ i) ⬝ᵥ _ = 0
    rw [← h.phase_map, (hp.scr i).dot]
  obtain ⟨s, he⟩ := h.scr i j
  obtain ⟨t, he'⟩ := h.scr i k
  rw [he, he', wave_lift, map_smul, mat_pullMat, smul_bil, ← pull, bil_pull]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    hz _ (hs j), hz _ (show ξ i ⬝ᵥ ((mat (body u))⁻¹ *ᵥ ξ i) = 0 from h.null hp i),
    mul_zero, add_zero]
  rw [bil_comm (isSymm_mat _) ((mat (body u))⁻¹ *ᵥ ξ i), hz _ (hs k)]
  ring

theorem wave_screen (hp : P.Good w) (i) {v} (hv : sC u (ξ i) *ᵥ v = 0) :
    screen (P.scr i) *ᵥ lift mink *ᵥ wave u b F *ᵥ v =
      screen (e i) *ᵥ lift u *ᵥ v := by
  simp only [screen_mulVec, ← bil.eq_def, h.wave_screen_bil hp i hv]

/-! ### Field transformation -/

def sigma (u : G) (b : ℝ) := Real.log ((b ^ 2)⁻¹) - 2 * size u

def pulled (u : G) (b : ℝ) (F : Mat 4 4) (v : G) :=
  pullMat F *ᵥ phys (sigma u b) v

def phi (u : G) (b : ℝ) (F : Mat 4 4) (v : G) :=
  encode (mat (pulled u b F v))

theorem scale_base : Real.exp (theta (sigma u b) u) = (b ^ 2)⁻¹ := by
  rw [theta, sigma, sub_add_cancel, Real.exp_log (inv_pos.mpr (pow_pos h.pos _))]

theorem pulled_base : mat (pulled u b F u) = η := by
  rw [pulled, mat_pullMat, phys, h.scale_base, map_smul,
    Matrix.mul_smul, Matrix.smul_mul, h.gram, inv_smul_smul₀ h.sq_ne]

theorem phi_base : phi u b F u = mink := by rw [phi, h.pulled_base, mink]

omit h in
theorem phys_reg (σ : ℝ) (v : G) : ContDiffAt ℝ ∞ (phys σ) v :=
  phys_cd contDiffAt_const contDiffAt_id

omit h in
theorem pulled_cd (u b F v) :
    ContDiffAt ℝ ∞ (fun y => mat (pulled u b F y)) v :=
  mat.contDiff.contDiffAt.comp v
    ((matCL _ _ (pullMat F)).contDiff.contDiffAt.comp v (phys_reg (sigma u b) v))

theorem pulled_sliced : ∀ᶠ v in 𝓝 u, Sliced (mat (pulled u b F v)) := by
  have ht : Tendsto (fun v => mat (pulled u b F v)) (𝓝 u) (𝓝 η) := by
    rw [← h.pulled_base]
    exact (pulled_cd _ _ _ _).continuousAt
  filter_upwards [ht (isOpen_sliced.mem_nhds (fun _ => sliced_eta _))] with v hv
  exact hv (isSymm_mat _)

theorem phi_even : ∀ᶠ v in 𝓝 u,
    ContDiffAt ℝ ∞ (phi u b F) v ∧ Good (phi u b F v) := by
  filter_upwards [h.pulled_sliced] with v hv
  exact ⟨encode_cd (pulled_cd _ _ _ _) hv, good_encode hv⟩

theorem phi_cd : ContDiffAt ℝ ∞ (phi u b F) u :=
  h.phi_even.self_of_nhds.1

theorem phi_phys : (phys 0 ∘ phi u b F) =ᶠ[𝓝 u] pulled u b F := by
  filter_upwards [h.pulled_sliced] with v hv
  apply mat_injective
  rw [Function.comp_apply, mat_phys, Real.exp_zero, one_smul, phi,
    decode_encode_sliced hv]

theorem phi_deriv (v) : fderiv ℝ (phi u b F) u v = wave u b F *ᵥ v := by
  let L := matCL _ _ (pullMat F)
  have he := h.phi_phys.fderiv_eq (𝕜 := ℝ)
  change _ = fderiv ℝ (L ∘ phys (sigma u b)) u at he
  rw [fderiv_comp _ ((phys_reg _ _).differentiableAt (by simp))
    (h.phi_cd.differentiableAt (by simp)),
    fderiv_comp _ L.differentiableAt ((phys_reg _ _).differentiableAt (by simp)),
    h.phi_base, L.fderiv] at he
  have ek := DFunLike.congr_fun he v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    phys_deriv, phys_deriv, mink_theta, Real.exp_zero, one_smul, h.scale_base, map_smul] at ek
  apply mulVec_injective_iff_det_ne.mpr (lift_det mink_good)
  rw [wave_lift, ek]
  rfl

end FrameUse

open SmoothBranching.WJ

def R (u : V 4 → Ten ℝ) (x : V 4) :=
  Reduced.form.resid (0, j2 u x)

def multR (v : G) : G →L[ℝ] G :=
  Reduced.den v • matCL _ _ (lift v)

theorem multR_apply (v k) :
    multR v k = Reduced.den v • (lift v *ᵥ k) := rfl

theorem multR_mink (k) : multR mink k = lift mink *ᵥ k := by
  rw [multR_apply, mink_den, one_smul]

theorem multR_cd {v : G} (hv : Good v) : ContDiffAt ℝ ∞ multR v :=
  (den_cd contDiffAt_id hv).smul ((matCL _ _).contDiff.contDiffAt.comp v
    (lift_cd contDiffAt_id))

/-- Naturality required of the pure equation (zero settings
and parameters). -/
def PureNatural : Prop :=
  ∀ (F : Mat 4 4), F.det ≠ 0 → ∀ (σ : ℝ) (u u' : V 4 → G),
    Good (u 0) → Good (u' 0) → ContDiffAt ℝ 3 u 0 → ContDiffAt ℝ 3 u' 0 →
    ((fun x => phys 0 (u' x)) =ᶠ[𝓝 0] (fun x => pullMat F *ᵥ phys σ (u (F *ᵥ x)))) →
    multR (u' 0) (R u' 0) = pullMat F *ᵥ multR (u 0) (R u 0)

/-- Taylor table for the pure equation at a background,
with flat derivative data. -/
def tab (u : G) : JetTable SymIx :=
  topTable Reduced.form u

namespace FrameUse

theorem intertwines {P : Pattern} {u : G} {b : ℝ} {F : Mat 4 4} {ξ e}
    (h : FrameUse P u b F ξ e)
    (hnat : PureNatural) (hsh : ∀ v : G, Good v → Shape Reduced.form v)
    (M : Ten ℂ →ₗ[ℂ] Ten ℂ)
    (hM : ∀ v, M (cc v) = cc (wave u b F *ᵥ v)) :
    Intertwines (tab u) (psym u) (tab mink) η (ratio u b) (H F) M := by
  rw [← mink_psym]
  let J := matCL _ _ F
  let K := matCL _ _ (pullMat F)
  refine intertwines_of_natural (d := 3)
    (L := fun v => K.comp (multR v)) (L' := fun v => multR (phi u b F v))
    (hsh _ h.good) (hsh _ mink_good)
    ?_ (F := J) (map_zero J) (fun ζ x => (transpose_mulVec_dot F ζ x).symm)
    h.phi_cd h.phi_base (fun y => (hM y).trans (by rw [h.phi_deriv]))
    ?_ ?_ ?_ ?_ ?_
  · rw [form_a, form_a, mink_psym]
    exact h.scales
  · exact contDiffAt_const.clm_comp (multR_cd h.good)
  · exact ContDiffAt.comp u (multR_cd h.phi_even.self_of_nhds.2) h.phi_cd
  · rw [h.phi_base]
    intro y z he
    rw [multR_mink, multR_mink] at he
    exact (mulVec_injective_iff_det_ne.mpr (lift_det mink_good)) he
  · intro y
    rw [h.phi_base, h.phi_deriv, multR_mink, Matrix.mulVec_smul, wave_lift, ratio,
      mul_comm, mul_smul, smul_inv_smul₀ h.sq_ne]
    rw [ContinuousLinearMap.comp_apply, multR_apply, map_smul]
    rfl
  · filter_upwards [h.phi_even, isOpen_good.mem_nhds h.good, h.phi_phys.eventuallyEq_nhds]
      with y he hg heq
    rintro v rfl hv
    let v' := phi u b F ∘ v ∘ J
    have h₁ : ContDiffAt ℝ 3 (v ∘ J) 0 :=
      ContDiffAt.comp _ (by rw [map_zero]; exact hv) J.contDiff.contDiffAt
    have h₂ : ContDiffAt ℝ 3 v' 0 :=
      ContDiffAt.comp _ (by
        rw [Function.comp_apply, map_zero]
        exact he.1.of_le (by decide)) h₁
    have ht : Tendsto (v ∘ J) (𝓝 0) (𝓝 (v 0)) := by
      simpa only [ContinuousAt, Function.comp_apply, map_zero] using h₁.continuousAt
    have h₀ : v' 0 = phi u b F (v 0) := by simp [v']
    rw [← h₀]
    exact hnat F h.det (sigma u b) v v' hg (h₀.symm ▸ he.2) hv h₂ (heq.comp_tendsto ht)

end FrameUse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc
