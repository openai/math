module
public import Mathlib.Algebra.Module.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Filtered
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Finite differences and break calculations on horizontal operator rings

Suppose `σ` has order `p` and translates an element `Y` of
a ring of characteristic `p` by 1. Get a triangular decomposition
over invariants by finite differences. Use falling (normalized)
powers, i.e., Newton basis.
Also the tame calculation.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

variable {R : Type*} [Ring R]

namespace Difference

def D (σ : R →+* R) : AddMonoid.End R :=
  σ.toAddMonoidHom - AddMonoidHom.id R

lemma D_apply (σ : R →+* R) (x : R) : D σ x = σ x - x := rfl

lemma D_succ (σ : R →+* R) (n : ℕ) (x : R) :
    (D σ ^ (n+1)) x = D σ ((D σ ^ n) x) := by rw [pow_succ']; rfl

lemma D_zero_iff (σ : R →+* R) (x : R) :
    D σ x = 0 ↔ σ x = x := sub_eq_zero

lemma D_mul (σ : R →+* R) (x y : R) :
    D σ (x*y) = D σ x * σ y + x * D σ y := by
  simp only [D_apply, map_mul]; noncomm_ring

lemma D_pow_mul (σ : R →+* R) {x : R} (e : σ x = x) (y : R) (n : ℕ) :
    (D σ ^ n) (x*y) = x * (D σ ^ n) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D_succ, D_succ, ih, D_mul, (D_zero_iff ..).2 e, zero_mul, zero_add]

lemma D_pow_char (σ : R →+* R) (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) :
    (D σ ^ p) x = (σ : R → R)^[p] x - x := by
  have : CharP (AddMonoid.End R) p := by
    have t (n : ℕ) (x : R) : (n : AddMonoid.End R) x = (n : R) * x := by
      rw [AddMonoid.End.natCast_apply, nsmul_eq_mul]
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff R p]
    constructor
    · intro h
      simpa [t] using congrArg (fun f : AddMonoid.End R => f 1) h
    · intro h
      ext y
      rw [t, h]; simp
  let f : AddMonoid.End R := σ.toAddMonoidHom
  change ((f-1)^p) x = _
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow]
  change (f^p) x - x = _
  rw [AddMonoid.End.coe_pow]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP R p]

def zmap (p : ℕ) [CharP R p] : ZMod p →+* R := ZMod.castHom dvd_rfl R

def newton (Y : R) : ℕ → R
  | 0 => 1
  | j+1 => newton Y j * (Y - j) * zmap p ((↑j+1)⁻¹)

variable {p}

private lemma cast_ne {j : ℕ} (h : j+1 < p) : (↑j+1 : ZMod p) ≠ 0 := by
  intro e
  rw [← Nat.cast_add_one] at e
  have := ZMod.val_natCast_of_lt h
  rw [e, ZMod.val_zero] at this
  omega

lemma newton_mul (Y : R) (j : ℕ) (h : j+1 < p) :
    newton p Y (j+1) * (↑j+1) = newton p Y j * (Y-j) := by
  rw [newton, mul_assoc]
  have q := congrArg (zmap p (R := R)) (inv_mul_cancel₀ (cast_ne h))
  simpa using congrArg (newton p Y j * (Y-j) * ·) q

lemma D_newton (σ : R →+* R) (Y : R) (ey : σ Y = Y+1) (j : ℕ) (h : j+1 < p) :
    D σ (newton p Y (j+1)) = newton p Y j := by
  induction j with
  | zero => simp [newton, D_apply, ey]
  | succ j ih =>
    have hj : j+1 < p := by omega
    have hu : IsUnit (↑(j+1:ℕ)+1 : R) := by
      simpa using (isUnit_iff_ne_zero.mpr (cast_ne h)).map (zmap p (R := R))
    apply hu.mul_left_inj.mp
    have eq := congrArg (D σ) (newton_mul Y _ h)
    rw [D_mul, D_mul, ih hj] at eq
    have e : σ (Y-↑(j+1:ℕ)) = Y-↑j := by
      rw [map_sub, map_natCast, ey, Nat.cast_add_one]
      noncomm_ring
    rw [e, ← newton_mul Y _ hj,
      show D σ (Y-↑(j+1:ℕ)) = 1 by rw [D_apply, e, Nat.cast_add_one]; noncomm_ring] at eq
    simpa [D_apply, mul_add] using eq

lemma D_top (σ : R →+* R) (Y : R) (ey : σ Y = Y+1) (j : ℕ) (h : j < p) :
    (D σ ^ j) (newton p Y j) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]; change (D σ ^ j) (D σ _) = _
    rw [D_newton σ Y ey j h, ih (by omega)]

open Finset

lemma span (p : ℕ) [Fact p.Prime] [CharP R p]
    (σ : R →+* R) (period : ∀ x, (σ : R → R)^[p] x = x)
    (Y : R) (ey : σ Y = Y+1) (x : R) :
    ∃ c : ℕ → R, (∀ i, σ (c i) = c i) ∧
      x = ∑ i ∈ range p, c i * newton p Y i := by
  suffices ∀ n ≤ p, ∀ x : R, (D σ ^ n) x = 0 →
      ∃ c : ℕ → R, (∀ i, σ (c i) = c i) ∧
        x = ∑ i ∈ range n, c i * newton p Y i from
    this p le_rfl x (by rw [D_pow_char, period, sub_self])
  intro n
  induction n with
  | zero =>
    intro _ x hx
    exact ⟨0, fun _ => map_zero _, by rw [range_zero, sum_empty]; exact hx⟩
  | succ n ih =>
    intro h x hx
    let t := (D σ ^ n) x
    have ht : σ t = t := (D_zero_iff ..).1 (by rwa [D_succ] at hx)
    obtain ⟨c, hc, e⟩ := ih (by omega) (x - t * newton p Y n)
      (by rw [map_sub, D_pow_mul σ ht, D_top σ Y ey n h, mul_one]; exact sub_self _)
    refine ⟨fun i => if i = n then t else c i, fun _ => by dsimp only; split; exact ht; exact hc _, ?_⟩
    dsimp only
    rw [sum_range_succ, _root_.ite_eq_left rfl, ← sub_eq_iff_eq_add, e]
    exact sum_congr rfl fun i hi => by rw [_root_.ite_eq_right (mem_range.mp hi).ne]

end Difference

variable [Filtered R]

lemma Fil.natCast (n : ℕ) : Fil 0 (n : R) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact Fil.zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add Fil.one

namespace Difference

lemma fil_zmap (p : ℕ) [Fact p.Prime] [CharP R p]
    (a : ZMod p) : Fil 0 (zmap p (R := R) a) := by
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact Fil.natCast _

lemma strong_zmap (p : ℕ) [Fact p.Prime] [CharP R p]
    {a : ZMod p} (e : a ≠ 0) : Strong 0 (zmap p (R := R) a) :=
  ⟨fil_zmap .., zmap p a⁻¹, by rw [← map_mul, mul_inv_cancel₀ e, map_one],
    by rw [← map_mul, inv_mul_cancel₀ e, map_one], by rw [neg_zero]; exact fil_zmap ..⟩

lemma strong_newton (p : ℕ) [Fact p.Prime] [CharP R p]
    [Filtered.Complete R] {Y : R} {a : ℝ} (ha : a < 0) (h : Strong a Y)
    (j : ℕ) (hj : j < p) : Strong (j*a) (newton p Y j) := by
  induction j with
  | zero => simpa [newton] using (Strong.one (R := R))
  | succ j ih =>
    have t := ((ih (by omega)).mul (h.sub (Fil.natCast j) ha)).mul
      (strong_zmap p (inv_ne_zero (cast_ne hj)))
    simpa [add_mul, newton] using t

open Finset
open scoped Ring

/-- One cyclic step; `h` is the unit upstairs. The horizontal
invariants downstairs can only jump at multiples of `p`. -/
structure Jump (p : ℕ) (h : ℝ) (B : ℤ) (σ : R →+* R) where
  hpos : 0 < h
  pos : 0 < B
  ne : (B : ZMod p) ≠ 0
  period (x) : (σ : R → R)^[p] x = x
  Y : R
  translate : σ Y = Y+1
  sharp : Strong (-B*h) Y
  gap {x} (n : ℤ) : σ x = x → (n : ZMod p) ≠ 0 → Fil (n*h) x → Fil ((n+1)*h) x

namespace Jump

variable [Filtered.Complete R]
variable {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℝ} {B : ℤ} {σ : R →+* R}
variable (J : Jump p h B σ)

lemma strong (j : ℕ) (hj : j < p) :
    Strong (-(j*B)*h) (newton p J.Y j) := by
  have q : (-(j*B)*h) = j * (-B*h) := by ring
  rw [q]
  exact strong_newton p (by have : (0:ℝ) < B := by exact_mod_cast J.pos
                            exact mul_neg_of_neg_of_pos (by linarith) J.hpos)
    J.sharp j hj

lemma gapTerm {n : ℤ} {j : ℕ} (hj : j < p)
    (ne : (n:ZMod p) ≠ -(j*B)) {x} (ex : σ x = x)
    (hx : Fil (n*h) (x * newton p J.Y j)) :
    Fil ((n+1)*h) (x * newton p J.Y j) := by
  have q := hx.mul (J.strong j hj).inverse.fil
  rw [mul_assoc, (J.strong j hj).mul_inverse, mul_one] at q
  have k := J.gap (n+j*B) ex (by push_cast; exact fun e => ne (eq_neg_of_add_eq_zero_left e))
    (q.mono (by push_cast; exact le_of_eq (by ring)))
  exact (k.mul (J.strong j hj).fil).mono (by push_cast; exact le_of_eq (by ring))

include J in
omit [Filtered.Complete R] [CharP R p] in
private lemma winner (n : ℤ) :
    ∃ j : ℕ, j < p ∧ (n:ZMod p) = -(j*B) ∧
      ∀ i : ℕ, i < p → i ≠ j → (n:ZMod p) ≠ -(i*B) := by
  let a : ZMod p := -n / B
  refine ⟨a.val, a.val_lt, ?_, fun i hi e f => ?_⟩
  · rw [ZMod.natCast_zmod_val, show a = _ from rfl, div_mul_cancel₀ _ J.ne, neg_neg]
  · have g : a = i := by rwa [show a = _ from rfl, div_eq_iff J.ne, neg_eq_iff_eq_neg]
    exact e ((ZMod.val_natCast_of_lt hi).symm.trans (congrArg ZMod.val g.symm))

lemma orthogonal {n : ℤ} {c : ℕ → R} (hc : ∀ i, σ (c i) = c i)
    (hx : Fil (n*h) (∑ i ∈ range p, c i * newton p J.Y i)) :
    ∀ i < p, Fil (n*h) (c i * newton p J.Y i) := by
  let f := fun i => c i * newton p J.Y i
  obtain ⟨k, e, t⟩ : ∃ k ≤ n, ∀ i < p, Fil (k*h) (f i) := by
    choose a ha using fun i => Fil.exhaustive (f i)
    obtain ⟨j, _, hj⟩ := exists_min_image (range p) a ⟨0, mem_range.mpr (NeZero.pos _)⟩
    obtain ⟨k, hk⟩ := exists_int_lt (a j / h)
    exact ⟨min k n, min_le_right .., fun i hi => (ha i).mono <| le_trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left k n) J.hpos.le)
      (((lt_div_iff₀ J.hpos).1 hk).le.trans (hj i (mem_range.mpr hi)))⟩
  induction n, e using Int.leInduction with
  | base => exact t
  | succ n e ih =>
    push_cast at *
    obtain ⟨j, jp, _, hj⟩ := J.winner n
    have t' (i) (ip : i < p) (d : i ≠ j) : Fil ((n+1)*h) (f i) :=
      J.gapTerm ip (hj i ip d) (hc i) (ih (hx.mono (by linarith [J.hpos])) i ip)
    intro i ip
    by_cases d : i = j
    · subst i
      rw [← add_sum_erase _ _ (mem_range.mpr jp)] at hx
      have q : Fil ((n+1)*h) (∑ i ∈ (range p).erase j, f i) := Fil.sum fun i hi => by
        obtain ⟨d, ip⟩ := mem_erase.mp hi
        exact t' i (mem_range.mp ip) d
      simpa [f] using hx.sub q
    · exact t' i ip d

private lemma d_term {j : ℕ} (jp : j+1 < p) {x} (ex : σ x = x) :
    D σ (x * newton p J.Y (j+1)) =
      x * newton p J.Y (j+1) *
        ((newton p J.Y (j+1))⁻¹ʳ * newton p J.Y j) := by
  rw [D_mul, (D_zero_iff ..).2 ex, zero_mul, zero_add, D_newton σ _ J.translate j jp,
    mul_assoc x, ← mul_assoc (newton p J.Y _), (J.strong _ jp).mul_inverse, one_mul]

private lemma slope {j : ℕ} (jp : j+1 < p) :
    Strong (B*h) ((newton p J.Y (j+1))⁻¹ʳ * newton p J.Y j) := by
  convert! (J.strong _ jp).inverse.mul (J.strong j (by omega)) using 1
  push_cast; ring

include J

lemma gain (n : ℤ) {x} (hx : Fil (n*h) x) : Fil ((n+B)*h) (D σ x) := by
  obtain ⟨c, hc, rfl⟩ := span p σ J.period J.Y J.translate x
  rw [map_sum, add_mul]
  apply Fil.sum
  rintro (_|i) hi
  · rw [newton, mul_one, (D_zero_iff ..).2 (hc _)]
    exact Fil.zero
  · have ip := mem_range.mp hi
    rw [J.d_term ip (hc _)]
    exact (J.orthogonal hc hx _ ip).mul (J.slope ip).fil

lemma gainStrong (n : ℤ) (ne : (n:ZMod p) ≠ 0) {x} (hx : Strong (n*h) x) :
    Strong ((n+B)*h) (D σ x) := by
  obtain ⟨(_|j), jp, e, hj⟩ := J.winner n
  · simp [ne] at e
  obtain ⟨c, hc, f⟩ := span p σ J.period J.Y J.translate x
  let y := c (j+1) * newton p J.Y (j+1)
  have hy : Fil ((n+1)*h) (x-y) := by
    have hx' := hx.fil
    rw [f] at hx'
    rw [f, ← add_sum_erase _ _ (mem_range.mpr jp), add_sub_cancel_left]
    apply Fil.sum
    intro i hi
    obtain ⟨d, hi⟩ := mem_erase.mp hi
    have ip := mem_range.mp hi
    exact J.gapTerm ip (hj i ip d) (hc _) (J.orthogonal hc hx' _ ip)
  have g : Strong ((n+B)*h) (D σ y) := by
    rw [J.d_term jp (hc _), add_mul]
    exact (hx.perturb hy (by linarith [J.hpos])).mul (J.slope jp)
  have q := J.gain (n+1) (x := x-y) (by simpa using hy)
  rw [map_sub, Int.cast_add, Int.cast_one] at q
  exact g.perturb q.symm (by linarith [J.hpos])

lemma iterate (n : ℤ) (k : ℕ) {x} (hx : Fil (n*h) x) :
    Fil ((n+k*B)*h) ((D σ ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [D_succ]
    exact (J.gain (n+k*B) (by push_cast; exact ih)).mono (by push_cast; exact le_of_eq (by ring))

lemma iterateStrong (n : ℤ) (hn : (n:ZMod p) = B) (k : ℕ) (kp : k < p)
    {x} (hx : Strong (n*h) x) :
    Strong ((n+k*B)*h) ((D σ ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have ne : ((n+k*B : ℤ):ZMod p) ≠ 0 := by
      push_cast
      rw [hn, ← one_add_mul, add_comm 1]
      exact mul_ne_zero (cast_ne kp) J.ne
    have t := J.gainStrong (n+k*B) ne (by push_cast; exact ih (by omega))
    rw [D_succ]
    convert! t using 1
    push_cast; ring

end Jump
end Difference

end BSDSpec.Timepiece.Comb
namespace BSDSpec.Timepiece.Comb

variable {R : Type*} [Ring R] [Filtered R]

/-- Gap in the filtration. -/
def Gap (R : Type*) [Ring R] [Filtered R] (h : ℝ) : Prop :=
  ∀ ⦃a x⦄, -h < a → Fil a x → Fil 0 (x : R)

variable {h : ℝ}

lemma Gap.round (g : Gap R h) {t : R} (ht : Strong h t)
    {a} {x : R} (n : ℤ) (e : (n-1)*h < a) (hx : Fil a x) : Fil (n*h) x := by
  obtain ⟨u, rfl⟩ := ht.isUnit
  have s := Strong.zpow ht n
  have y := g (by linarith) (hx.mul s.inverse.fil)
  have z := y.mul s.fil
  rwa [zero_add, mul_assoc, s.inverse_mul, mul_one] at z

/-- Representatives modulo positive filtration steps. -/
def Residues {A : Type*} [Ring A] (c : A →+* R) (h : ℝ) : Prop :=
  (∀ r, Fil 0 (c r)) ∧
    ∀ x : R, Fil 0 x → ∃! r, Fil h (x - c r)

namespace Residues

variable {A : Type*} [Ring A] {c : A →+* R}

lemma strong (d : Residues c h) {a} (u : IsUnit a) : Strong 0 (c a) := by
  obtain ⟨u, rfl⟩ := u
  exact ⟨d.1 _, c (u⁻¹ : Aˣ), by rw [← map_mul]; simp, by rw [← map_mul]; simp,
    by rw [neg_zero]; exact d.1 _⟩

lemma zero (d : Residues c h) {a} (e : Fil h (c a)) : a = 0 :=
  (d.2 0 Fil.zero).unique (by rw [zero_sub]; exact e.neg) (by rw [map_zero, sub_zero]; exact Fil.zero)

end Residues

open Finset

private lemma unitSub {A : Type*} [CommRing A] {a : A} {n : ℕ} (un : IsUnit (n:A))
    (e : ∑ i ∈ range n, a^i = 0) : IsUnit (a - 1) := by
  refine isUnit_of_dvd_unit ?_ un
  refine ⟨-(∑ i ∈ range n, ∑ j ∈ range i, a^j), ?_⟩
  rw [mul_neg, mul_sum]
  simp [mul_geom_sum, sum_sub_distrib, e]

open scoped Ring

/-- Tame calculation: coefficient of the linear term. -/
lemma tame_difference [Filtered.Complete R] {A : Type*} [CommRing A] {c : A →+* R}
    (hp : 0 < h) (d : Residues c h)
    (σ : R →+* R) (fix : ∀ a, σ (c a) = c a)
    (sf : ∀ ⦃b x⦄, Fil b x → Fil b (σ x))
    (gap : ∀ ⦃x⦄, σ x = x → Fil h x → Fil (h+h) x)
    (n : ℕ) (un : IsUnit (n:A)) (period : ∀ x, (σ : R → R)^[n] x = x)
    {t} (ht : Strong h t) : Strong h (σ t - t) := by
  obtain ⟨a, ha, _⟩ := d.2 _ ((sf ht.fil).mul ht.inverse.fil |>.mono (by linarith))
  have lead : Fil (h+h) (σ t - c a * t) := by
    have y := ha.mul ht.fil
    rwa [sub_mul, mul_assoc, ht.inverse_mul, mul_one] at y
  let t' (i : ℕ) := (σ : R → R)^[i] t
  have step (i) : t' (i+1) = σ (t' i) := Function.iterate_succ_apply' ..
  have all (i) : Fil h (t' i) ∧ Fil (h+h) (t' i - c (a^i)*t) := by
    induction i with
    | zero => exact ⟨ht.fil, by simpa [t'] using (Fil.zero (a := h+h) (R := R))⟩
    | succ i ih =>
      have r := sf ih.2
      rw [map_sub, map_mul, fix] at r
      rw [step, pow_succ, map_mul, mul_assoc]
      refine ⟨sf ih.1, r.trans ?_⟩
      rw [← mul_sub]
      simpa using (d.1 (a^i)).mul lead
  have tr : Fil (h+h) (∑ i ∈ range n, t' i) := by
    refine gap ?_ (Fil.sum fun i _ => (all i).1)
    rw [map_sum]
    simp only [← step]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub]
    exact sub_eq_zero.mpr (period _)
  have zero : ∑ i ∈ range n, a^i = 0 := by
    have f : Fil (h+h) (c (∑ i ∈ range n, a^i) * t - ∑ i ∈ range n, t' i) := by
      rw [map_sum, sum_mul, ← sum_sub_distrib]
      exact Fil.sum fun i _ => (all i).2.symm
    have r := (f.of_sub tr).mul ht.inverse.fil
    rw [mul_assoc, ht.mul_inverse, mul_one] at r
    exact d.zero (r.mono (by linarith))
  have k := (d.strong (unitSub un zero)).mul ht
  rw [zero_add, map_sub, map_one, sub_mul, one_mul] at k
  refine k.perturb (b := h+h) ?_ (by linarith)
  simpa using lead.symm

/-- If downstairs can only jump at multiples of p (in upstairs units). -/
lemma Gap.between {p : ℕ} (pp : 0 < p) (hp : 0 < h) (g : Gap R (p*h))
    {t : R} (ht : Strong (p*h) t) (n : ℤ) (ne : ¬ (p:ℤ) ∣ n)
    {x : R} (hx : Fil (n*h) x) : Fil ((n+1)*h) x := by
  let k := n/(p:ℤ)
  have lo : k*(p:ℤ) < n :=
    lt_of_le_of_ne (Int.ediv_mul_le _ (by positivity))
      (fun e => ne (dvd_of_mul_left_eq _ e))
  have hi : n+1 ≤ (k+1)*(p:ℤ) := by
    have q := Int.emod_add_mul_ediv n p
    have r := Int.emod_lt_of_pos n (show (0:ℤ) < p by positivity)
    dsimp [k]
    nlinarith
  have lo' : k*(p:ℝ) < n := by exact_mod_cast lo
  have hi' : (n:ℝ)+1 ≤ (k+1)*p := by exact_mod_cast hi
  have e : (↑(k+1 : ℤ)-1)*(p*h) < n*h := by
    push_cast
    rw [add_sub_cancel_right, ← mul_assoc]
    exact mul_lt_mul_of_pos_right lo' hp
  exact (g.round ht (k+1) e hx).mono
    (by push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi' hp.le)

end BSDSpec.Timepiece.Comb

namespace BSDSpec.Timepiece.Comb.Difference

variable {R S : Type*} [Ring R] [Ring S]
variable {σ : R →+* R}

lemma D_pow_map (f : R →+* S) {τ : S →+* S} (e : ∀ x, f (σ x) = τ (f x))
    (n : ℕ) (x : R) : f ((D σ ^ n) x) = (D τ ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D_succ, D_succ, D_apply, map_sub, e, ih]; rfl

lemma D_pow_eq_zero {n : ℕ} (hn : 0 < n) {x : R} (hx : σ x = x) :
    (D σ ^ n) x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    change (D σ ^ n) (D σ x) = 0
    rw [(D_zero_iff ..).2 hx, map_zero]

lemma invariant_trace (p : ℕ) [Fact p.Prime] [CharP R p] {x : R}
    (e : (σ : R → R)^[p] x = x) :
    σ ((D σ ^ (p-1)) x) = (D σ ^ (p-1)) x := by
  have : 0 < p := NeZero.pos _
  rw [← D_zero_iff, ← D_succ, Nat.sub_add_cancel this, D_pow_char, e, sub_self]

variable [Filtered R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma normalize_shift {x : R} {a : ZMod p} (ne : a ≠ 0)
    (e : σ x = x - a.val) {q : ℝ} (hx : Strong q x) :
    ∃ y, Strong q y ∧ σ y = y + 1 := by
  let c : R := zmap p a⁻¹
  have sc : Strong 0 c := strong_zmap p (inv_ne_zero ne)
  have fix : σ c = c := by
    unfold c
    rw [← ZMod.natCast_zmod_val a⁻¹, map_natCast, map_natCast]
  have eq : c * (a.val:R) = 1 := by
    unfold c
    rw [← map_natCast (zmap p (R := R)), ZMod.natCast_zmod_val,
      ← map_mul, inv_mul_cancel₀ ne, map_one]
  refine ⟨-(c*x), by simpa using (sc.mul hx).neg, ?_⟩
  rw [map_neg, map_mul, fix, e, mul_sub, eq, neg_sub, sub_eq_add_neg, add_comm]

lemma Jump.iterate_real [Filtered.Complete R]
    {h : ℝ} {B : ℤ} (J : Jump p h B σ)
    (g : Gap R h) {t : R} (ht : Strong h t)
    (k : ℕ) (r : ℝ) {x} (hx : Fil (r*h) x) :
    Fil ((r+k*B)*h) ((D σ ^ k) x) := by
  have q := g.round ht ⌈r⌉
    (mul_lt_mul_of_pos_right (by linarith [Int.ceil_lt_add_one r]) J.hpos) hx
  exact (J.iterate _ _ q).mono <|
    mul_le_mul_of_nonneg_right (by linarith [Int.le_ceil r]) J.hpos.le

end BSDSpec.Timepiece.Comb.Difference

end OAI.NumberTheory.BirchSwinnertonDyer
