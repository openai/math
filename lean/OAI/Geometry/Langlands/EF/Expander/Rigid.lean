module

public import OAI.Geometry.Langlands.EF.Expander.Base
public import OAI.Geometry.Langlands.EF.GeoAPI
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

@[expose] public section
namespace OAI.Geometry.Langlands.EF.Expander

open NumberTheory.Langlands

noncomputable section

open Finset
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Consequences of equality at the trivial constant. -/
structure Perfect (d : M I → M I → ℝ) : Prop where
  subadd (a b) : L d (a + b) ≤ L d a + L d b
  cube (b : Bases I) (s : Finset I) : L d (∑ i ∈ s, atom b i) = ∑ i ∈ s, L d (atom b i)
  period (a b) : L d (a + b) = L d a + L d b → Function.Periodic (fun x => d x (x + a)) b

omit [Fintype I] [DecidableEq I] in
lemma double (x : M I) : x + x = 0 := by
  ext; exact CharTwo.add_self_eq_zero _

omit [Fintype I] [DecidableEq I] in
lemma cancel (x y : M I) : x + (x + y) = y := by
  rw [← add_assoc, double, zero_add]

lemma E_mul (i j k : I) : E i j * E j k = E i k := by
  simp [E]

lemma E_mul_ne {i j k l : I} (h : j ≠ k) : E i j * E k l = 0 :=
  Matrix.single_mul_single_of_ne _ _ _ _ h _

lemma shear_sq {i j : I} (h : i ≠ j) : (1 + E i j) * (1 + E i j) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, E_mul_ne h.symm, add_zero, add_assoc, double, add_zero]

def shear {i j : I} (h : i ≠ j) : BasisUnit I :=
  ⟨1 + E i j, _, shear_sq h, shear_sq h⟩

lemma shear_val {i j : I} (h : i ≠ j) : (shear h).val = 1 + E i j := rfl

lemma matrix_ind [Nonempty I] (P : M I → Prop) (add : ∀ a b, P a → P b → P (a + b))
    (single : ∀ i j, P (E i j)) (x : M I) : P x := by
  refine Matrix.induction_on x add ?_
  intro i j b
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases bits b with rfl | rfl
  · rw [Matrix.single_zero, ← double (E i j)]
    exact add _ _ (single ..) (single ..)
  · exact single ..

/-- Two decompositions after elementary transvections. -/
lemma equal_after_shear (f : M I → ℝ) {i j : I} (h : i ≠ j)
    (pair : ∀ b : Bases I, f (atom b i + atom b j) = f (atom b i) + f (atom b j)) :
    f (E i i) = f (E i i + E i j) ∧ f (E j j) = f (E j j + E i j) := by
  have a := pair (1, 1)
  have b := pair (1, shear h)
  have c := pair (shear h, 1)
  have d := pair (shear h, shear h)
  simp only [atom, shear_val, Units.val_one, add_mul, mul_add, one_mul, mul_one, E_mul,
    E_mul_ne h.symm, add_zero] at a b c d
  rw [add_right_comm _ (E i j), add_assoc] at b
  rw [add_add_add_comm, double, add_zero] at d
  constructor <;> linarith only [a, b, c, d]

namespace Perfect

variable {d : M I → M I → ℝ} (hd : Perfect d)
include hd

set_option backward.isDefEq.respectTransparency.types false in
lemma pair (u v : BasisUnit I) {i j : I} (h : i ≠ j) (b : Bases I) :
    let f := fun x => L d (u.val * x * v.val)
    f (atom b i + atom b j) = f (atom b i) + f (atom b j) := by
  dsimp
  have hh := hd.cube (u * b.1, b.2 * v) {i, j}
  rw [mul_add, add_mul]
  simpa [h, atom, mul_assoc] using hh

lemma same_pair (i j : I) :
    L d (E i i) = L d (E i j) ∧ L d (E j j) = L d (E i j) := by
  rcases eq_or_ne i j with rfl | h
  · exact ⟨rfl, rfl⟩
  have hh := fun u v : BasisUnit I => equal_after_shear (fun x => L d (u.val * x * v.val)) h
    (hd.pair u v h)
  have a := (hh 1 (shear h.symm)).1
  have b := (hh (shear h.symm) 1).2
  simp only [shear_val, Units.val_one, one_mul, mul_one] at a b
  constructor
  · rw [add_mul, mul_add, mul_add, E_mul_ne h, E_mul, mul_one, mul_one, add_zero,
      add_comm (E i j), cancel] at a
    exact a
  · rw [mul_add, add_mul, add_mul, E_mul_ne h, E_mul, one_mul, one_mul, add_zero,
      add_comm (E i j), cancel] at b
    exact b

lemma same (p i j : I) : L d (E i j) = L d (E p p) :=
  (hd.same_pair i j).1.symm.trans ((hd.same_pair i p).1.trans (hd.same_pair i p).2.symm)

lemma positive (p : I) (hne : d ≠ 0) : 0 < L d (E p p) := by
  by_contra! h
  have : Nonempty I := ⟨p⟩
  have all : ∀ a, L d a ≤ 0 :=
    matrix_ind _ (fun a b ha hb => (hd.subadd a b).trans (add_nonpos ha hb))
      (fun i j => (hd.same p i j).trans_le h)
  apply hne
  ext x y
  have hh : (𝔼 z, d z (z + (x + y)) ^ 2) ≤ 𝔼 _ : M I, (0 : ℝ) := by
    rw [Fintype.expect_const]
    exact all _
  have hx := (av_rigid (fun _ => sq_nonneg _) hh x).symm
  simpa [cancel] using hx

end Perfect

def mask (s : Finset I) : M I := ∑ i ∈ s, E i i

/-- Directions at p fitting beside this mask span the matrix space. -/
lemma fits_span {s : Finset I} {p : I} (hp : p ∉ s)
    (P : M I → Prop) (add : ∀ a b, P a → P b → P (a + b))
    (fits : ∀ u v : BasisUnit I, u.val * mask s = mask s → mask s * v.val = mask s →
      P (u.val * E p p * v.val)) :
    ∀ a, P a := by
  have : Nonempty I := ⟨p⟩
  refine matrix_ind P add ?_
  intro i j
  have ne {a} (ha : a ∈ s) : p ≠ a := ne_of_mem_of_not_mem ha hp |>.symm
  have col (u : BasisUnit I) (hu : u.val * mask s = mask s) : P (u.val * E p j) := by
    have a := fits u 1 hu (by simp)
    rw [Units.val_one, mul_one] at a
    rcases eq_or_ne p j with rfl | h
    · exact a
    have hv : mask s * (shear h).val = mask s := by
      rw [shear_val, mul_add, mul_one]
      suffices mask s * E p j = 0 by rw [this, add_zero]
      rw [mask, sum_mul]
      exact sum_eq_zero fun x hx => E_mul_ne (ne hx).symm
    have b := fits u (shear h) hu hv
    rw [shear_val, mul_add, mul_one, mul_assoc, E_mul] at b
    simpa only [cancel] using add _ _ a b
  have a : P (E p j) := by simpa using col 1 (by simp)
  rcases eq_or_ne i p with rfl | h
  · exact a
  have hu : (shear h).val * mask s = mask s := by
    rw [shear_val, add_mul, one_mul]
    suffices E i p * mask s = 0 by rw [this, add_zero]
    rw [mask, mul_sum]
    exact sum_eq_zero fun x hx => E_mul_ne (ne hx)
  have b := col (shear h) hu
  rw [shear_val, add_mul, one_mul, E_mul] at b
  simpa only [cancel] using add _ _ a b

set_option backward.isDefEq.respectTransparency.types false in
lemma Perfect.mask_eq {d : M I → M I → ℝ} (hd : Perfect d) {s : Finset I} {p : I} (hp : p ∉ s)
    (x : M I) : d x (x + mask s) ^ 2 = s.card * L d (E p p) := by
  have const : ∀ a, Function.Periodic (fun y => d y (y + mask s)) a := by
    refine fits_span hp _ (fun _ _ => Function.Periodic.add_period) ?_
    intro u v hu hv
    have m : ∑ i ∈ s, atom (u, v) i = mask s := by
      simp only [atom, ← sum_mul, ← mul_sum]
      rw [← mask, hu, hv]
    apply hd.period
    rw [← m, add_comm, hd.cube (u, v) s, add_comm (∑ i ∈ s, L d (atom (u, v) i))]
    simpa only [sum_insert hp, atom] using hd.cube (u, v) (insert p s)
  calc
    _ = 𝔼 _ : M I, d x (x + mask s) ^ 2 := by rw [Fintype.expect_const]
    _ = L d (mask s) := by
      refine av_eq fun y => ?_
      have hh := const (x + y) x
      rw [cancel] at hh
      exact congrArg (·^2) hh.symm
    _ = ∑ i ∈ s, L d (E i i) := by simpa [mask, atom] using hd.cube (1, 1) s
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i _ => hd.same p i i

/-! A Hamming cube contains a Euclidean frame, by Walsh code. -/

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Coord (k : ℕ) := Bool × Word k

variable {k : ℕ}

def bit (a : Axis k) (w : Word k) : Bool := w a.1 ^^ a.2

def code (a : Axis k) : M (Coord k) :=
  ∑ w : Word k, if bit a w then E (true, w) (true, w) else 0

def outside (k : ℕ) : Coord k := (false, fun _ => false)

def mismatch (a b : Axis k) (w : Word k) : ℝ :=
  if bit a w = bit b w then 0 else 1

set_option backward.isDefEq.respectTransparency.types false in
lemma Perfect.hamming {d : M (Coord k) → M (Coord k) → ℝ} (hd : Perfect d) (a b : Axis k) :
    d (code a) (code b) ^ 2 = (∑ w, mismatch a b w) * L d (E (outside k) (outside k)) := by
  let t := univ.filter fun w => bit a w ≠ bit b w
  let e : Word k ↪ Coord k := ⟨fun w => (true, w), fun _ _ => (Prod.mk.inj · |>.2)⟩
  let s := t.map e
  have hp : outside k ∉ s := by simp [s, e, outside]
  have eq : code a + code b = mask s := by
    simp only [code, mask, s, t, sum_map, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    cases bit a w <;> cases bit b w <;> simp [double, e]
  have hs : (s.card : ℝ) = ∑ w, mismatch a b w := by
    rw [card_map, show (t.card : ℝ) = ∑ _ ∈ t, (1 : ℝ) by simp]
    rw [sum_filter]
    simp [mismatch]
  have hh := hd.mask_eq hp (code a)
  rwa [← eq, cancel, hs] at hh

set_option backward.isDefEq.respectTransparency.types false in
lemma mismatch_axisOpp (a : Axis k) :
    (∑ w, mismatch a (axisOpp a) w) = Fintype.card (Word k) := by
  simp [mismatch, bit, axisOpp]

set_option backward.isDefEq.respectTransparency.types false in
lemma mismatch_pair (a b : Axis k) (h : a.1 ≠ b.1) :
    2 * (∑ w, mismatch a b w) = Fintype.card (Word k) := by
  let f (w : Word k) (i : Fin k) := if i = a.1 then !(w i) else w i
  have inv : Function.Involutive f := by
    intro w; ext i; by_cases hi : i = a.1 <;> simp [f, hi]
  have eq (w : Word k) : mismatch a b w + mismatch a b (f w) = 1 := by
    have ta : bit a (f w) = !(bit a w) := by simp [bit, f]
    have tb : bit b (f w) = bit b w := by simp [bit, f, h.symm]
    unfold mismatch
    rw [ta, tb]
    cases bit a w <;> cases bit b w <;> simp
  calc
    _ = (∑ w, mismatch a b w) + (∑ w, mismatch a b (f w)) := by
      rw [two_mul]
      congr 1
      exact (Equiv.sum_comp inv.toPerm (mismatch a b)).symm
    _ = _ := by rw [← sum_add_distrib]; simp [eq]

lemma Perfect.rigid [FrameAPI] {W : World} (h : W.RankLE k)
    {d : M (Coord (k + 1)) → M (Coord (k + 1)) → ℝ} (hw : W.Has d) (hd : Perfect d) :
    d = 0 := by
  by_contra hne
  let p := outside (k + 1)
  let D := Fintype.card (Word (k + 1)) * L d (E p p)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (hd.positive p hne)
  refine h.no_frame hw code (r := √D / 2) (by positivity) ?_ ?_
  · intro a
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show D = d (code a) (code (axisOpp a)) ^ 2 by rw [hd.hamming, mismatch_axisOpp],
      Real.sqrt_sq (hw.nonneg ..)]
  · intro a b hab
    rw [hd.hamming, div_pow, Real.sq_sqrt hD.le]
    unfold D
    rw [← mismatch_pair a b hab]
    exact le_of_eq (by ring)

end

/-! ## Strict inequality -/
noncomputable section

open Finset
open scoped BigOperators
open _root_.Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {W : World} {d : M I → M I → ℝ}

omit [Fintype I] [DecidableEq I] in
lemma quad (hd : W.Has d) (x y z w : M I) :
    d x w ^ 2 + d y z ^ 2 - d x z ^ 2 - d y w ^ 2 ≤ 2 * d x y * d z w := by
  obtain ⟨_, _, _, _, _, hf⟩ := W.realize hd
  simp only [hf]
  exact CAT0.quadrilateral ..

lemma deficit (hd : W.Has d) (a b : M I) :
    2 * L d (a + b) + (𝔼 x, (d (x + b) (x + b + a) - d x (x + a)) ^ 2) ≤
      2 * L d a + 2 * L d b := by
  have pt (x : M I) :
      d x (x + (a + b)) ^ 2 + d (x + a) (x + a + (a + b)) ^ 2 +
          (d (x + b) (x + b + a) - d x (x + a)) ^ 2 ≤
        d x (x + a) ^ 2 + d (x + b) (x + b + a) ^ 2 +
        d x (x + b) ^ 2 + d (x + a) (x + a + b) ^ 2 := by
    rw [add_assoc x, cancel, ← add_assoc x, add_right_comm x b]
    linarith only [quad hd x (x + a) (x + b) (x + a + b)]
  have ha := av_mono pt
  have tr (c r : M I) : (𝔼 x, d (x + c) (x + c + r) ^ 2) = L d r :=
    av_shift c (fun x => d x (x + r) ^ 2)
  simp only [expect_add_distrib, tr] at ha
  unfold L at *
  linarith only [ha]

lemma L_add (hd : W.Has d) (a b : M I) : L d (a + b) ≤ L d a + L d b := by
  have h : 0 ≤ 𝔼 x, (d (x + b) (x + b + a) - d x (x + a)) ^ 2 := av_pos fun _ => sq_nonneg _
  linarith [deficit hd a b]

lemma period (hd : W.Has d) (a b : M I) (h : L d (a + b) = L d a + L d b) :
    Function.Periodic (fun x => d x (x + a)) b := by
  have h' : (𝔼 x, (d (x + b) (x + b + a) - d x (x + a)) ^ 2) ≤ 𝔼 _ : M I, (0 : ℝ) := by
    rw [Fintype.expect_const]
    linarith [deficit hd a b]
  intro x
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (av_rigid (fun _ => sq_nonneg _) h' x).symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma cube_le (hd : W.Has d) (b : Bases I) (s : Finset I) :
    L d (∑ i ∈ s, atom b i) ≤ ∑ i ∈ s, L d (atom b i) := by
  induction s using Finset.induction with
  | empty => simp [L, hd.self]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (L_add hd ..).trans (add_le_add le_rfl ih)

set_option backward.isDefEq.respectTransparency.types false in
lemma atom_sum (b : Bases I) : ∑ i, atom b i = (diagonal b).val := by
  simp [atom, ← sum_mul, ← mul_sum, E, Matrix.sum_single_one, diagonal]

variable {s : ℕ}

def lhs (ν : F s → Bases I) (d : M I → M I → ℝ) : ℝ := 𝔼 j, L d (diagonal (ν j))
def rhs (ν : F s → Bases I) (d : M I → M I → ℝ) : ℝ := 𝔼 j, 𝔼 i, L d (atom (ν j) i)

variable {ν : F s → Bases I}

lemma perfect_of_ge (hd : W.Has d) (hν : Function.Surjective ν)
    (h : Fintype.card I * rhs ν d ≤ lhs ν d) : Perfect d := by
  unfold rhs lhs at h
  rw [mul_expect] at h
  simp only [Fintype.card_mul_expect, ← atom_sum] at h
  refine ⟨L_add hd, fun b t => ?_, period hd⟩
  obtain ⟨j, hj⟩ := hν b
  have eq := av_rigid (fun j => cube_le hd (ν j) univ) h j
  rw [hj, ← sum_add_sum_compl t, ← sum_add_sum_compl t] at eq
  apply (cube_le hd b t).antisymm
  exact le_of_add_le_add_right ((eq.symm.trans_le (L_add hd ..)).trans
    (add_le_add le_rfl (cube_le hd b tᶜ)))

lemma L_smul (r : ℝ) (d : M I → M I → ℝ) (a : M I) : L (r • d) a = r ^ 2 * L d a := by
  simp only [L, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect]

set_option backward.isDefEq.respectTransparency.types false in
lemma strict (hν : Function.Surjective ν) (hr : 1 < (Fintype.card I : ℝ))
    (rigid : ∀ d : M I → M I → ℝ, W.Has d → Perfect d → d = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ c < Fintype.card I ∧ MatrixBound W ν c := by
  let r : ℝ := Fintype.card I
  let K := Metric.sphere 0 1 ∩ {d : M I → M I → ℝ | W.Has d}
  have hK : IsCompact K := (isCompact_sphere ..).inter_right (W.closed _)
  let n : Set ((M I → M I → ℝ) × ℝ) := {p | lhs ν p.1 < p.2 * rhs ν p.1}
  have hn : IsOpen n := by
    apply isOpen_lt <;> simp only [lhs, rhs, L, Fintype.expect_eq_sum_div_card] <;> fun_prop
  have sub : K ×ˢ {r} ⊆ n := by
    rintro ⟨d, c⟩ ⟨⟨hd, hw⟩, hc⟩
    change c = r at hc
    subst c
    change lhs ν d < r * rhs ν d
    by_contra! hh
    have := rigid d hw (perfect_of_ge hw hν hh)
    simp [this] at hd
  obtain ⟨u, v, _, hv, hKu, hrv, hsub⟩ := generalized_tube_lemma hK isCompact_singleton hn sub
  have : v ∩ Set.Ioo 1 r ∈ 𝓝[<] r :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hrv rfl))) (Ioo_mem_nhdsLT hr)
  obtain ⟨c, hcv, hc, hcr⟩ := Filter.nonempty_of_mem this
  refine ⟨c, hc.le, hcr, fun d hd => ?_⟩
  by_cases hzero : d = 0
  · simp [hzero, L]
  have hp := norm_pos_iff.mpr hzero
  let a := ‖d‖⁻¹
  have ha : 0 < a := inv_pos.mpr hp
  have hmem : a • d ∈ K := by
    refine ⟨?_, W.smul hd ha.le⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le,
      inv_mul_cancel₀ hp.ne']
  have hl : lhs ν (a • d) < c * rhs ν (a • d) :=
    @hsub (a • d, c) ⟨hKu hmem, hcv⟩
  simp only [lhs, rhs, L_smul, ← mul_expect] at hl
  rw [mul_left_comm c] at hl
  exact le_of_mul_le_mul_left hl.le (by positivity)

lemma sample (I : Type) [Fintype I] [DecidableEq I] :
    ∃ s, ∃ ν : F s → Bases I, Function.Surjective ν := by
  let s := Fintype.card (Bases I)
  have : Fintype.card (Bases I) ≤ Fintype.card (F s) := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
  exact ⟨s, _, (Function.leftInverse_invFun e.injective).surjective⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma rank_expand [FrameAPI] {k : ℕ} (h : W.RankLE k) : Expanders W := by
  obtain ⟨m, ν, hν⟩ := sample (Coord (k + 1))
  have size : Fintype.card (Coord (k + 1)) = 2 ^ (k + 1 + 1) := by
    simp [Coord, Word, pow_succ]
    ring
  have hr : 1 < (Fintype.card (Coord (k + 1)) : ℝ) := by
    rw [size, Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨c, hc, cr, hbound⟩ := strict hν hr (fun _ => Perfect.rigid h)
  exact (hbound.growth hc cr _ size).expanders

end
end OAI.Geometry.Langlands.EF.Expander
