module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Chirp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorDEPlaceChirpEval

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false

noncomputable section

/-!
# Chirp: transport

Normalized homogeneous coefficients in two variables. The order k>0
eikonal equation for a phase jet is a transport in these variables, with
source determined by earlier orders.

This suffices also for uniqueness (`unique`): the residual freedom after
transport is in the data at s=0; specifying these modulo the range of the
moment right inverse, and imposing payments, removes it.
-/

section
namespace Song.Composition

open Glass MvPolynomial
open scoped Matrix

variable {R : Type} [CommRing R]

variable {n j k : ℕ} {p q : XS R} {t : Multi}

theorem coeff_high (hp : p.totalDegree ≤ k) (ht : k < t.degree) : p.coeff t = 0 := by
  by_contra h
  exact ht.not_ge ((le_totalDegree (mem_support_iff.mpr h)).trans hp)

theorem degree_le (hp : ∀ t : Multi, k < t.degree → p.coeff t = 0) :
    p.totalDegree ≤ k :=
  Finset.sup_le fun t ht => le_of_not_gt fun h => mem_support_iff.mp ht (hp t h)

theorem degree_pderiv (hp : p.totalDegree ≤ k+1) (i : Fin 2) :
    (pderiv i p).totalDegree ≤ k := by
  apply degree_le
  intro t ht
  rw [coeff_pderiv, coeff_high hp, zero_mul]
  simpa using ht

def fromCoeffs (k : ℕ) (f : Multi → R) : XS R :=
  ∑ t ∈ (Finsupp.finite_of_degree_le k).toFinset, monomial t (f t)

theorem coeff_fromCoeffs (f : Multi → R) :
    (fromCoeffs k f).coeff t = if t.degree ≤ k then f t else 0 := by
  simp [fromCoeffs, coeff_monomial]

theorem degree_fromCoeffs (k : ℕ) (f : Multi → R) :
    (fromCoeffs k f).totalDegree ≤ k :=
  degree_le fun _ h => by rw [coeff_fromCoeffs, ite_eq_right h.not_ge]

/-! ## Normalized homogeneous coefficients -/

def index (n j : ℕ) : Multi :=
  Finsupp.single 0 (n-j) + Finsupp.single 1 j

theorem degree_index (hj : j ≤ n) : (index n j).degree = n := by
  rw [index, map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hj]

theorem index_zero (n j : ℕ) : index n j 0 = n-j := by simp [index]
theorem index_one (n j : ℕ) : index n j 1 = j := by simp [index]

theorem index_self (t : Multi) : index t.degree (t 1) = t := by
  ext i
  fin_cases i
  · change index _ _ 0 = t 0
    rw [index_zero, Finsupp.degree_eq_sum, Fin.sum_univ_two, Nat.add_sub_cancel]
  · exact index_one ..

def weight (k n j : ℕ) : ℝ :=
  (n-j).factorial * j.factorial / (k.factorial : ℝ)

theorem weight_ne (k n j : ℕ) : weight k n j ≠ 0 := by
  simp [weight, div_eq_mul_inv, Nat.factorial_ne_zero]

variable [Algebra ℝ R]

/-- Mixed derivative at 0 divided by k!, for total order n and second
component j ≤ n. -/
def mixed (k n j : ℕ) : XS R →ₗ[R] R :=
  (algebraMap ℝ R (weight k n j)) • lcoeff R (index n j)

theorem mixed_eq :
    mixed k n j p = algebraMap ℝ R (weight k n j) * p.coeff (index n j) :=
  rfl

theorem mixed_ext {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (a : ℕ → ℕ)
    (h : ∀ n ≤ d, ∀ j ≤ n, mixed (a n) n j p = mixed (a n) n j q) :
    p = q := by
  ext t
  rcases lt_or_ge d t.degree with h'|h'
  · rw [coeff_high hp h', coeff_high hq h']
  · have e := h _ h' (t 1) (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega)
    rw [mixed_eq, mixed_eq, index_self] at e
    exact (((weight_ne _ _ _).isUnit).map _).mul_left_cancel e

theorem mixed_dx (hj : j ≤ n) :
    mixed k n j (pderiv 0 p) = mixed k (n+1) j p := by
  have h : index n j + Finsupp.single 0 1 = index (n+1) j := by
    rw [index, index, show n+1-j = n-j+1 by omega, Finsupp.single_add, add_right_comm]
  have w : weight k (n+1) j = weight k n j * (((n-j : ℕ) : ℝ) + 1) := by
    simp only [weight, show n+1-j = n-j+1 by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [mixed_eq, mixed_eq, coeff_pderiv, index_zero, h, w, map_mul, map_add, map_natCast, map_one]
  ring

theorem mixed_ds :
    mixed k n j (pderiv 1 p) = mixed k (n+1) (j+1) p := by
  have h : index n j + Finsupp.single 1 1 = index (n+1) (j+1) := by
    rw [index, index, Nat.add_sub_add_right, Finsupp.single_add, add_assoc]
  have w : weight k (n+1) (j+1) = weight k n j * (j+1 : ℝ) := by
    simp only [weight, Nat.add_sub_add_right, Nat.factorial_succ]
    push_cast
    ring
  rw [mixed_eq, mixed_eq, coeff_pderiv, index_one, h, w, map_mul, map_add, map_natCast, map_one]
  ring

/-- Coefficient in homogeneous part, with binomial divided out. -/
abbrev note (n j : ℕ) : XS R →ₗ[R] R := mixed n n j

theorem note_zero : note n 0 p = p.coeff (Finsupp.single 0 n) := by
  simp [note, mixed_eq, weight, index, Nat.factorial_ne_zero]

theorem note_ext {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ n ≤ d, ∀ j ≤ n, note n j p = note n j q) : p = q :=
  mixed_ext hp hq id h

def fromNotes (d : ℕ) (f : ℕ → ℕ → R) : XS R :=
  fromCoeffs d fun a =>
    let n := a.degree
    let j := a 1
    algebraMap ℝ R (weight n n j)⁻¹ * f n j

theorem degree_fromNotes (d : ℕ) (f : ℕ → ℕ → R) :
    (fromNotes d f).totalDegree ≤ d :=
  degree_fromCoeffs ..

theorem note_fromNotes {d : ℕ} (f : ℕ → ℕ → R) (hn : n ≤ d) (hj : j ≤ n) :
    note n j (fromNotes d f) = f n j := by
  rw [note, mixed_eq, fromNotes, coeff_fromCoeffs, degree_index hj, index_one, ite_eq_left hn]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (weight_ne _ _ _), map_one, one_mul]

/-! ## Order reduction -/

def transport (x : R) (p : XS R) : XS R :=
  pderiv 1 p + x • pderiv 0 p

theorem mixed_transport (x : R) (hj : j ≤ n) :
    mixed (n+1) n j (transport x p) = note (n+1) (j+1) p + x * note (n+1) j p := by
  rw [transport, map_add, map_smul, mixed_ds, mixed_dx hj]
  rfl

variable {g : Form R} {x z : R} {P Q : Line R}

def minor (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples k).filter fun r => r.2.1 < k ∧ r.2.2 < k

def pairAt (g : Form R) (x z : R) (P : Line R) (r : ℕ × ℕ × ℕ) : XS R :=
  pitch x z P r.2.1 ⬝ᵥ (g r.1 *ᵥ pitch x z P r.2.2)

def half (R : Type) [CommRing R] [Algebra ℝ R] : R :=
  algebraMap ℝ R (1/2)

theorem two_half : (2 : R) * half R = 1 := by
  rw [half, ← map_ofNat (algebraMap ℝ R), ← map_mul]
  norm_num

/-- Transport source determined at order k by lower orders. -/
def source (g : Form R) (x z : R) (P : Line R) (k : ℕ) : XS R :=
  C (half R) * ∑ r ∈ minor k, pairAt g x z P r

theorem triples_mem {r : ℕ × ℕ × ℕ} :
    r ∈ triples k ↔ r.1 + r.2.1 + r.2.2 = k := by
  simp only [triples, cube, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem two_half_C : (2 : XS R) * C (half R) = 1 := by
  simpa [map_ofNat] using congrArg (C (σ := Fin 2)) (two_half (R := R))

theorem eik_zero (hg : g 0 = plane) :
    eik g x z P 0 = 0 := by
  have tt : triples 0 = {(0,0,0)} := by
    ext ⟨i,a,b⟩
    simp [triples_mem, and_assoc]
  rw [eik, tt, Finset.sum_singleton]
  simp [hg, pitch, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mom, plane]
  have h := two_half_C (R := R)
  simp only [half, one_div] at h
  linear_combination -(C x ^ 2 + C z ^ 2) * h

private theorem pair_top (hg : g 0 = plane) (hk : 1 ≤ k) :
    pairAt g x z P (0,k,0) = -transport x (P k) ∧
    pairAt g x z P (0,0,k) = -transport x (P k) := by
  simp [pairAt, hg, pitch, show k ≠ 0 by omega, grad, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, mom, plane, transport, smul_eq_C_mul]
  constructor <;> ring

theorem eik_iff (hg : g 0 = plane) (hk : 1 ≤ k) :
    eik g x z P k = 0 ↔ transport x (P k) = source g x z P k := by
  have tt : triples k = insert (0,k,0) (insert (0,0,k) (minor k)) := by
    ext ⟨i,a,b⟩
    simp [triples_mem, minor]
    omega
  have h1 : (0,k,0) ∉ insert (0,0,k) (minor k) := by
    simp [minor, show k ≠ 0 by omega]
  have h2 : (0,0,k) ∉ minor k := by simp [minor]
  change (∑ r ∈ triples k, pairAt g x z P r) = 0 ↔ _
  rw [tt, Finset.sum_insert h1, Finset.sum_insert h2, (pair_top hg hk).1, (pair_top hg hk).2,
    source]
  generalize transport x _ = a
  generalize ∑ r ∈ minor k, pairAt g x z P r = b
  constructor <;> intro h
  · linear_combination - C (half R) * h - a * two_half_C (R := R)
  · linear_combination -2*h - b * two_half_C (R := R)

theorem source_congr (h : ∀ r, 1 ≤ r → r < k → P r = Q r) :
    source g x z P k = source g x z Q k := by
  have a (r : ℕ) (hr : r < k) : pitch x z P r = pitch x z Q r := by
    by_cases e : r = 0
    · simp [pitch, e]
    rw [pitch, pitch, h r (Nat.pos_of_ne_zero e) hr]
  unfold source
  apply congrArg (C (half R) * ·)
  refine Finset.sum_congr rfl fun r hr => ?_
  have d := (Finset.mem_filter.mp hr).2
  rw [pairAt, pairAt, a _ d.1, a _ d.2]

/-! ## Uniqueness -/

/-- Dependence of homogeneous coefficients on the pure X coefficient
when solving transport with given source. -/
theorem transport_diff (h : transport x p = transport x q) (hj : j ≤ n) :
    note n j p - note n j q = (-x)^j * (note n 0 p - note n 0 q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := congrArg (mixed (n+1) n j) h
      have h₁ : j ≤ n := by omega
      rw [mixed_transport _ h₁, mixed_transport _ h₁] at e
      rw [pow_succ', mul_assoc, ← ih (by omega)]
      linear_combination e

variable {I A : Type} [Fintype I] [Fintype A]

theorem unique {s : Setup I A R} {p q : I → Line R} {m : ℕ}
    (hs : s.Good m) (hp : s.Solved m p) (hq : s.Solved m q)
    (hk : 1 ≤ k) (hle : k ≤ m) (i : I) : p i k = q i k := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have eq (i : I) : transport (s.x i) (p i k) = transport (s.x i) (q i k) := by
      rw [(eik_iff hs.flat hk).mp (hp.null i hle), (eik_iff hs.flat hk).mp (hq.null i hle)]
      exact source_congr fun r hr h => ih r h hr (h.le.trans hle) i

    apply note_ext (hp.degree i hk hle) (hq.degree i hk hle)
    intro n hn j hj
    obtain ⟨v,hv⟩ := hp.data hk hle hn
    obtain ⟨w,hw⟩ := hq.data hk hle hn
    have diff (i : I) (j : ℕ) (hj : j ≤ n) :
        note n j (p i k) - note n j (q i k) =
          (-s.x i)^j * (s.rig n *ᵥ (v-w)) i := by
      rw [transport_diff (eq i) hj, note_zero, note_zero, hv, hw, add_sub_add_left_eq_sub,
        Matrix.mulVec_sub]
      rfl

    have hz : v - w = 0 := by
      have hnm : n ≤ cap m := hn.trans (by unfold cap; omega)
      rw [← hs.right hnm (v-w)]
      ext ⟨a,j⟩
      change ∑ i, (s.B a i * (-s.x i)^j.val) * (s.rig n *ᵥ (v-w)) i = 0
      have pay := congrArg (note n j) ((hp.payment hk hle a).trans (hq.payment hk hle a).symm)
      simp only [map_sum, map_smul, smul_eq_mul] at pay
      simp_rw [mul_assoc, ← diff _ j (by omega), mul_sub]
      rw [Finset.sum_sub_distrib, pay, sub_self]
    apply sub_eq_zero.mp
    simpa [hz] using diff i j hj

end Song.Composition
end

/-!
# Chirp: construction

Given inputs in any real algebra we construct the phase coefficients
(`melody`) recursively in order k. This is an algebraic operation,
defined regardless of whether the right inverse equation holds.

At each order, we solve for homogeneous parts separately:

1. First `draft` using the transport recurrence with unmodified free data.
2. Compute the discrepancy (`due`) in all the normalized coefficients
   of the payments for this degree.
3. `revise` using the right inverse on the discrepancy. The change solves
   transport with zero source and supplies exactly what was due.
-/

section
namespace Song.Composition

open Glass MvPolynomial
open scoped Matrix

variable {I A R : Type} [CommRing R]

/-! ## Degree control -/

variable {k n j : ℕ}

theorem degree_transport (x : R) {p : XS R} (hp : p.totalDegree ≤ k+1) :
    (transport x p).totalDegree ≤ k :=
  (totalDegree_add ..).trans <| max_le (degree_pderiv hp 1)
    ((totalDegree_smul_le ..).trans (degree_pderiv hp 0))

variable [Algebra ℝ R] {g : Form R} {P : Line R}

theorem pairAt_sum (x z : R) (r : ℕ × ℕ × ℕ) :
    pairAt g x z P r = ∑ a, ∑ b,
      pitch x z P r.2.1 a * (g r.1 a b * pitch x z P r.2.2 b) := by
  simp [pairAt, dotProduct, Matrix.mulVec, Finset.mul_sum]

theorem degree_pitch (x z : R) (hp : 1 ≤ k → (P k).totalDegree ≤ cap k) (a : Fin 4) :
    (pitch x z P k a).totalDegree ≤ 100*k := by
  unfold pitch
  split
  · simp
  next h =>
    have hd := hp (Nat.pos_of_ne_zero h)
    fin_cases a
    · simp [grad]
    · simp [grad]
    · exact degree_pderiv hd 0
    · exact degree_pderiv hd 1

theorem degree_source (x z : R)
    (hg : ∀ l ≤ k, ∀ a b, (g l a b).totalDegree ≤ 100*l)
    (hp : ∀ l < k, 1 ≤ l → (P l).totalDegree ≤ cap l) :
    (source g x z P k).totalDegree ≤ 100*k := by
  rw [source, ← smul_eq_C_mul]
  refine (totalDegree_smul_le ..).trans <| totalDegree_finsetSum_le fun r hr => ?_
  rw [pairAt_sum]
  obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp hr
  have e := triples_mem.mp hm
  rw [show 100*k = 100*r.2.1 + (100*r.1 + 100*r.2.2) by omega]
  refine totalDegree_finsetSum_le fun a _ => totalDegree_finsetSum_le fun b _ =>
    (totalDegree_mul ..).trans (add_le_add (degree_pitch _ _ (hp _ h1) _) ?_)
  exact (totalDegree_mul ..).trans (add_le_add (hg _ (by omega) _ _)
    (degree_pitch _ _ (hp _ h2) _))

/-! ## Building one order k -/

section
variable (s : Setup I A R) (k : ℕ) (rhs : I → XS R)

/-- Draft of normalized coefficients using unmodified free data and
transport source `rhs`. Used at j ≤ n. -/
def draft (n : ℕ) : ℕ → I → R
  | 0, i => s.free k n i
  | j+1, i => mixed n (n-1) j (rhs i) - s.x i * draft n j i

variable [Fintype I]

def due (n : ℕ) : (A × Fin (n+1)) → R :=
  fun r => note n r.2 (s.q k r.1) - ∑ i, s.B r.1 i * draft s k rhs n r.2 i

variable [Fintype A]

def revise (n j : ℕ) (i : I) : R :=
  draft s k rhs n j i + (-s.x i)^j * (s.rig n *ᵥ due s k rhs n) i

def verse (i : I) : XS R :=
  fromNotes (cap k) fun n j => revise s k rhs n j i

theorem note_verse (hn : n ≤ cap k) (hj : j ≤ n) (i : I) :
    note n j (verse s k rhs i) = revise s k rhs n j i :=
  note_fromNotes _ hn hj

theorem degree_verse (i : I) : (verse s k rhs i).totalDegree ≤ cap k :=
  degree_fromNotes ..

theorem data_verse (hn : n ≤ cap k) :
    ∃ v, ∀ i, (verse s k rhs i).coeff (Finsupp.single 0 n) =
      s.free k n i + (s.rig n *ᵥ v) i :=
  ⟨due s k rhs n, fun i => by
    rw [← note_zero, note_verse _ _ _ hn (Nat.zero_le _), revise, pow_zero, one_mul, draft]⟩

theorem transport_verse (i : I) (hd : (rhs i).totalDegree ≤ 100*k) :
    transport (s.x i) (verse s k rhs i) = rhs i := by
  apply mixed_ext (degree_transport _ (degree_verse ..)) hd (· + 1)
  intro n hn j hj
  have hk : n+1 ≤ cap k := Nat.succ_le_succ hn
  rw [mixed_transport _ hj, note_verse _ _ _ hk (by omega), note_verse _ _ _ hk (by omega),
    revise, revise, draft, pow_succ, Nat.add_sub_cancel]
  ring

theorem payment_verse {m : ℕ} (hs : s.Good m) (hk : 1 ≤ k) (hle : k ≤ m) (a : A) :
    ∑ i, s.B a i • verse s k rhs i = s.q k a := by
  apply note_ext (totalDegree_finsetSum_le fun i _ =>
    (totalDegree_smul_le ..).trans (degree_verse ..)) (hs.deg_q hk hle a)
  intro n hn j hj
  have hm : n ≤ cap m := hn.trans (by unfold cap; omega)
  have h := congrFun (hs.right hm (due s k rhs n)) (a, ⟨j, by omega⟩)
  change (∑ i, s.B a i * (-s.x i)^j * (s.rig n *ᵥ due s k rhs n) i) =
    note n j (s.q k a) - ∑ i, s.B a i * draft s k rhs n j i at h
  simp_rw [mul_assoc] at h
  simp only [map_sum, map_smul, smul_eq_mul, note_verse _ _ _ hn hj, revise,
    mul_add, Finset.sum_add_distrib, h]
  abel
end

/-! ## Recursion -/

variable [Fintype I] [Fintype A] (s : Setup I A R)

def loop (k : ℕ) : I → XS R :=
  if k = 0 then 0 else
    verse s k fun i => source s.g (s.x i) (s.z i)
      (fun l => if _h : l < k then loop l i else 0) k
termination_by k

def melody (i : I) : Line R := fun k => loop s k i

def rhs (k : ℕ) (i : I) : XS R :=
  source s.g (s.x i) (s.z i) (melody s i) k

theorem melody_zero (i : I) : melody s i 0 = 0 := by
  rw [melody, loop, ite_eq_left rfl]; rfl

theorem melody_step (hk : 1 ≤ k) (i : I) :
    melody s i k = verse s k (rhs s k) i := by
  have h : (fun i => source s.g (s.x i) (s.z i)
      (fun l => if _h : l < k then loop s l i else 0) k) = rhs s k :=
    funext fun _ => source_congr fun _ _ h => dite_eq_left h
  rw [melody, loop, ite_eq_right (by omega), h]

theorem melody_degree (i : I) (k : ℕ) :
    (melody s i k).totalDegree ≤ cap k := by
  cases k with
  | zero => simp [melody_zero]
  | succ k =>
    rw [melody_step _ (by omega)]
    exact degree_verse ..

theorem solve_of_steps {m : ℕ} (hs : s.Good m) {P : I → Line R}
    (step : ∀ k, 1 ≤ k → k ≤ m → ∀ i, P i k =
      verse s k (fun j => source s.g (s.x j) (s.z j) (P j) k) i) :
    s.Solved m P := by
  have hd (i : I) (k : ℕ) (h : 1 ≤ k) (hle : k ≤ m) : (P i k).totalDegree ≤ cap k := by
    rw [step _ h hle]
    exact degree_verse ..
  refine ⟨fun i => hd i _, ?_, ?_, ?_⟩
  · intro i k hk
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact eik_zero hs.flat
    rw [eik_iff hs.flat h, step _ h hk]
    apply transport_verse
    exact degree_source _ _ (fun _ h => hs.deg_g (h.trans hk))
      (fun _ h' h => hd i _ h (h'.le.trans hk))
  · intro k hk hle a
    simp_rw [step _ hk hle]
    exact payment_verse _ _ _ hs hk hle a
  · intro k hk hle n hn
    simp_rw [step _ hk hle]
    exact data_verse _ _ _ hn

/-! ## Specializing the construction -/

variable {S : Type} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)

local notation "Φ" => map (σ := Fin 2) φ.toRingHom

theorem map_mixed (p : XS R) :
    φ (mixed k n j p) = mixed k n j (Φ p) := by
  simp [mixed_eq, coeff_map]

theorem map_pitch (x z : R) (P : Line R) (a : Fin 4) :
    Φ (pitch x z P k a) = pitch (φ x) (φ z) (fun l => Φ (P l)) k a := by
  unfold pitch
  split
  · rw [Function.comp_apply, Function.comp_apply, map_C]
    apply congrArg C
    change φ _ = _
    fin_cases a <;> simp [mom]
  fin_cases a
  · exact map_zero _
  · exact map_zero _
  · exact (pderiv_map ..).symm
  · exact (pderiv_map ..).symm

theorem map_source (x z : R) (P : Line R) {g' : Form S}
    (hg : ∀ l ≤ k, ∀ a b, Φ (g l a b) = g' l a b) :
    Φ (source g x z P k) =
      source g' (φ x) (φ z) (fun l => Φ (P l)) k := by
  rw [source, source, map_mul, map_C, show φ.toRingHom (half R) = half S
    from φ.commutes _, map_sum]
  refine congrArg (_ * ·) <| Finset.sum_congr rfl fun r hr => ?_
  have e := triples_mem.mp (Finset.mem_filter.mp hr).1
  simp only [pairAt_sum, map_sum, map_mul, map_pitch, hg r.1 (by omega)]

/-- Specialize through order m; only active inputs need match. -/
theorem mapped_solves (t : Setup I A S) {m : ℕ} (ht : t.Good m)
    (hx : ∀ i, φ (s.x i) = t.x i)
    (hz : ∀ i, φ (s.z i) = t.z i)
    (hg : ∀ k ≤ m, ∀ a b, Φ (s.g k a b) = t.g k a b)
    (hb : ∀ a i, φ (s.B a i) = t.B a i)
    (hq : ∀ k, 1 ≤ k → k ≤ m → ∀ a, Φ (s.q k a) = t.q k a)
    (hr : ∀ n ≤ cap m, ∀ i r, φ (s.rig n i r) = t.rig n i r)
    (hf : ∀ k, 1 ≤ k → k ≤ m →
      ∀ n ≤ cap k, ∀ i, φ (s.free k n i) = t.free k n i) :
    t.Solved m (fun i k => Φ (melody s i k)) := by
  apply solve_of_steps t ht
  intro k hk hle i
  let target i := source t.g (t.x i) (t.z i) (fun l => Φ (melody s i l)) k
  change Φ (melody s i k) = verse t k target i
  have hm (i : I) : Φ (rhs s k i) = target i := by
    rw [rhs, map_source φ _ _ _ (fun _ h => hg _ (h.trans hle)), hx, hz]
  rw [melody_step _ hk]
  refine note_ext ?_ (degree_verse ..) ?_
  · exact degree_le fun d h => by rw [coeff_map, coeff_high (degree_verse ..) h, map_zero]
  intro n hn j hj
  rw [note, ← map_mixed]
  rw [← note, note_verse _ _ _ hn hj, note_verse _ _ _ hn hj]
  have hd (j : ℕ) (i : I) :
      φ (draft s k (rhs s k) n j i) = draft t k target n j i := by
    induction j with
    | zero => simp [draft, hf k hk hle n hn]
    | succ j ih => rw [draft, draft, map_sub, map_mul, hx, ih, map_mixed, hm]

  have hdue (r) : φ (due s k (rhs s k) n r) = due t k target n r := by
    simp only [due, map_sub, map_sum, map_mul, note, map_mixed, hq k hk hle, hd, hb]

  have hnm : n ≤ cap m := hn.trans (by unfold cap; omega)
  simp only [revise, Matrix.mulVec, dotProduct, map_add, map_mul, map_pow, map_neg, map_sum,
    hd, hx, hr n hnm, hdue]

/-! ## The recipe -/

def instrument (I A : Type) : Setup I A (Notes I A) where
  x i := X (.x i)
  z i := X (.z i)
  g k := Matrix.of fun a b => fromCoeffs (100*k) fun t => X (.g k a b t)
  B := Matrix.of fun a i => X (.B a i)
  q k a := fromCoeffs (cap k) fun t => X (.q k a t)
  rig n := Matrix.of fun i r => X (.rig n i r)
  free k n i := X (.free k n i)

theorem instrument_solves {m : ℕ} (hs : s.Good m) :
    s.Solved m (fun i k => map (aeval (s.reads m)).toRingHom (melody (instrument I A) i k)) := by
  apply mapped_solves (instrument I A) (aeval (s.reads m)) s hs
  · simp [instrument, Setup.reads]
  · simp [instrument, Setup.reads]
  · intro k hk a b
    ext t
    rcases le_or_gt t.degree (100*k) with h|h
    · simp [instrument, coeff_map, coeff_fromCoeffs, h, Setup.reads, hk]
    rw [coeff_high (hs.deg_g hk a b) h]
    simp [instrument, coeff_map, coeff_fromCoeffs, h.not_ge]
  · simp [instrument, Setup.reads]
  · intro k hk hle a
    ext t
    rcases le_or_gt t.degree (cap k) with h|h
    · simp [instrument, coeff_map, coeff_fromCoeffs, h, Setup.reads, hk, hle]
    rw [coeff_high (hs.deg_q hk hle a) h]
    simp [instrument, coeff_map, coeff_fromCoeffs, h.not_ge]
  · intro n hn
    simp [instrument, Setup.reads, hn]
  · intro k hk hle n hn
    simp [instrument, Setup.reads, hk, hle, hn]

end Song.Composition
end

/-!
# Degree of the recipe

Underlying the polynomial small-divisor and steering tests, the
phase recursion itself has low degree. The usual expansion property
(coefficients at order k built from products over indices adding to k)
combines with an overhead of order k per step for the constrained
transport solver, giving a quadratic bound.

Throughout this file we're bounding degree in the **inputs**, not in X,s.
-/

section
namespace Song.Composition

open Glass MvPolynomial
open scoped Matrix

variable {I A : Type}

local notation "R" => Notes I A
local notation "instS" => instrument I A

private def Small (p : XS R) (a : ℕ) : Prop :=
  ∀ d, (p.coeff d).totalDegree ≤ a

variable {p q : XS (Notes I A)} {a b k : ℕ}

private theorem Small.weaken (hp : Small p a) (h : a ≤ b) :
    Small p b := fun d => (hp d).trans h

private theorem Small.zero : Small (0 : XS R) a := fun d => by simp

private theorem Small.sum {ι : Type} {s : Finset ι} {p : ι → XS R}
    (hp : ∀ i ∈ s, Small (p i) a) : Small (∑ i ∈ s, p i) a := by
  intro d
  rw [coeff_sum]
  exact totalDegree_finsetSum_le (fun i h => hp i h d)

private theorem Small.mul (hp : Small p a) (hq : Small q b) :
    Small (p*q) (a+b) := by
  intro d
  rw [coeff_mul]
  exact totalDegree_finsetSum_le (fun _ _ =>
    (totalDegree_mul ..).trans (add_le_add (hp _) (hq _)))

private theorem Small.const {p : R} (hp : p.totalDegree ≤ a) :
    Small (C p) a := by
  intro d
  rw [coeff_C]
  split
  · exact hp
  · simp

private theorem deg_real_mul (c : ℝ) {r : R} (hr : r.totalDegree ≤ a) :
    (algebraMap ℝ R c * r).totalDegree ≤ a := by
  refine (totalDegree_mul ..).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  exact hr

private theorem Small.deriv (hp : Small p a) (i : Fin 2) :
    Small (pderiv i p) a := by
  intro d
  have h : (d i : R) + 1 = algebraMap ℝ R (d i + 1) := by simp
  rw [coeff_pderiv, mul_comm, h]
  exact deg_real_mul _ (hp _)

private theorem Small.mixed_bound (hp : Small p a) (k n j : ℕ) :
    (mixed k n j p).totalDegree ≤ a :=
  deg_real_mul _ (hp _)

private theorem Small.mk (k : ℕ) (f : Multi → R)
    (h : ∀ t, t.degree ≤ k → (f t).totalDegree ≤ a) :
    Small (fromCoeffs k f) a := by
  intro d
  rw [coeff_fromCoeffs]
  split
  · exact h _ ‹_›
  · simp

private theorem Small.from_notes (k : ℕ) (f : ℕ → ℕ → R)
    (h : ∀ n ≤ k, ∀ j ≤ n, (f n j).totalDegree ≤ a) :
    Small (fromNotes k f) a := by
  apply Small.mk
  intro t ht
  exact deg_real_mul _ (h _ ht _ (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega))

/-! ## Degree through transport and payments -/

private theorem sx (i : I) : ((instS).x i).totalDegree ≤ 1 :=
  (totalDegree_X _).le

section
variable (k : ℕ) (u : I → XS (Notes I A)) {d : ℕ} (hd : 1 ≤ d) (hu : ∀ i, Small (u i) d)
include hd hu

private theorem draft_bound (n j : ℕ) (i : I) :
    (draft instS k u n j i).totalDegree ≤ d + j := by
  induction j with
  | zero =>
    rw [draft, add_zero]
    exact (totalDegree_X _).le.trans hd
  | succ j ih =>
    rw [draft]
    apply (totalDegree_sub ..).trans
    refine max_le (((hu i).mixed_bound ..).trans (by omega))
      ((totalDegree_mul ..).trans ?_)
    exact (add_le_add (sx i) ih).trans (by omega)

private theorem due_bound [Fintype I] (n : ℕ) (r) :
    (due instS k u n r).totalDegree ≤ d + n + 1 := by
  rw [due]
  apply (totalDegree_sub ..).trans
  apply max_le
  · have h : Small ((instS).q k r.1) 1 := Small.mk _ _ (fun _ _ => (totalDegree_X _).le)
    exact (h.mixed_bound ..).trans (by omega)
  · apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul ..).trans ?_
    have db := draft_bound k u hd hu n r.2 i
    exact (add_le_add ((totalDegree_X _).le) db).trans (by omega)

variable [Fintype I] [Fintype A]

private theorem verse_bound (i : I) :
    Small (verse instS k u i) (d + 2 * cap k + 2) := by
  apply Small.from_notes
  intro n hn j hj
  rw [revise]
  have hvec :
      (((instS).rig n *ᵥ due instS k u n) i).totalDegree ≤ 1 + (d+n+1) := by
    unfold Matrix.mulVec dotProduct
    exact totalDegree_finsetSum_le fun r _ =>
      (totalDegree_mul ..).trans (add_le_add (totalDegree_X _).le (due_bound k u hd hu n r))
  apply (totalDegree_add ..).trans
  refine max_le ((draft_bound k u hd hu n j i).trans (by omega))
    ((totalDegree_mul ..).trans ?_)
  have hx : ((-((instS).x i))^j).totalDegree ≤ j * 1 := by
    apply (totalDegree_pow ..).trans
    rw [totalDegree_neg]
    exact Nat.mul_le_mul_left _ (sx _)
  exact (add_le_add hx hvec).trans (by omega)
end

/-! ## Quadratic bound -/

private theorem mom_bound (i : I) (a : Fin 4) :
    (mom ((instS).x i) ((instS).z i) a).totalDegree ≤ 2 := by
  have hx : ((instS).x i).totalDegree ≤ 1 := sx i
  have hz : ((instS).z i).totalDegree ≤ 1 := (totalDegree_X _).le
  fin_cases a
  · simp [mom]
  · exact (totalDegree_neg _).trans_le (hz.trans (by decide))
  · exact (totalDegree_neg _).trans_le (hx.trans (by decide))
  · apply deg_real_mul
    apply (totalDegree_add ..).trans
    exact max_le ((totalDegree_pow ..).trans (by omega))
      ((totalDegree_pow ..).trans (by omega))

private theorem pitch_bound (i : I) {P : Line R}
    (hp : Small (P k) (500*k^2+2)) (a : Fin 4) :
    Small (pitch ((instS).x i) ((instS).z i) P k a) (500*k^2+2) := by
  unfold pitch
  split
  · subst k
    exact Small.const (mom_bound _ _)
  fin_cases a
  · exact Small.zero
  · exact Small.zero
  · exact hp.deriv 0
  · exact hp.deriv 1

variable [Fintype I] [Fintype A]

private theorem rhs_bound (i : I)
    (ih : ∀ j < k+1, Small (melody instS i j) (500*j^2+2)) :
    Small (rhs instS (k+1) i) (500*k*(k+1)+5) := by
  rw [rhs, source, ← zero_add (500*k*(k+1)+5)]
  apply Small.mul
  · exact Small.const (by rw [half, MvPolynomial.algebraMap_eq, totalDegree_C])
  refine Small.sum fun r hr => ?_
  rw [pairAt_sum]
  obtain ⟨hr,h1,h2⟩ := Finset.mem_filter.mp hr
  refine Small.sum fun a _ => Small.sum fun b _ => ?_
  have hg : Small ((instS).g r.1 a b) 1 :=
    Small.mk _ _ (fun _ _ => (totalDegree_X _).le)
  refine ((pitch_bound _ (ih _ h1) _).mul
    (hg.mul (pitch_bound _ (ih _ h2) _))).weaken ?_
  have e := triples_mem.mp hr
  have d : r.2.1^2 + r.2.2^2 ≤ k*(k+1) := by
    calc
      _ ≤ k * r.2.1 + k * r.2.2 := by rw [sq, sq]; gcongr <;> omega
      _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  rw [mul_assoc]
  omega

private theorem quadratic (i : I) (k : ℕ) :
    Small (melody instS i k) (500*k^2+2) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    cases k with
    | zero => rw [melody_zero]; exact Small.zero
    | succ k =>
      rw [melody_step _ (by omega)]
      refine (verse_bound _ _ (d := 500*k*(k+1)+5) (by omega)
        (fun i => rhs_bound i fun j h => ih j h i) _).weaken ?_
      unfold cap
      linarith

private theorem sound_exists : ∃ f : Score I A, f.Sound := by
  let f : Score I A :=
    { term := melody instS
      degree := melody_degree _
      bound := fun i k t => (quadratic i k t).trans (by unfold cost; rw [add_sq]; omega) }
  refine ⟨f, ?_, ?_⟩
  · intro S _ _ s m hs
    exact instrument_solves s hs
  · intro S _ _ s m p hs hp i k hk hle
    exact unique hs (instrument_solves s hs) hp hk hle i

end Song.Composition
end

/-!
# Chirp: evaluation and provider
-/

open Song Glass ZoomCalc MvPolynomial
open scoped Matrix

namespace Song.Audible

variable [Zoom]
variable {m : ℕ} {g : Form K} {x z : K} {P : Line K}
variable {d : ℝ} {τ : K} {y : Fin 2 → K} {G : KMat 4 4}
variable (h : Audible m g x z P d τ y G)

private def voice (x z τ : K) (y : Fin 2 → K) (P : Line K) (k : ℕ) : Fin 4 → K :=
  τ^k • (fun i => eval y (pitch x z P k i))

private def form (g : Form K) (τ : K) (y : Fin 2 → K) (k : ℕ) : KMat 4 4 :=
  τ^k • Matrix.of fun i j => eval y (g k i j)

private theorem grad_sum :
    grad (total m τ P) = ∑ k ∈ Finset.Icc 1 m, τ^k • grad (P k) := by
  ext i : 1
  obtain ⟨d,hd⟩ : ∃ d : XS K →ₗ[K] XS K, ∀ p, grad p i = d p := by
    fin_cases i
    · exact ⟨0, fun _ => rfl⟩
    · exact ⟨0, fun _ => rfl⟩
    · exact ⟨(pderiv 0).toLinearMap, fun _ => rfl⟩
    · exact ⟨(pderiv 1).toLinearMap, fun _ => rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply, total, hd, map_sum, map_smul]

private theorem cov_sum :
    cov m τ x z P y = ∑ k ∈ Finset.range (m+1), voice x z τ y P k := by
  have e : Finset.range (m+1) = insert 0 (Finset.Icc 1 m) := by ext; simp; omega
  rw [e, Finset.sum_insert (by simp), cov, grad_sum]
  funext i
  simp [voice, pitch]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_right (Nat.ne_zero_of_lt (Finset.mem_Icc.mp hk).1)]

private theorem grad_bound {a : ℝ} {q : XS K}
    (hq : ∀ t, Price a (q.coeff t)) (i t) : Price a ((grad q i).coeff t) := by
  fin_cases i
  · simp [grad]
  · simp [grad]
  · exact price_coeff_pderiv hq 0 t
  · exact price_coeff_pderiv hq 1 t

include h

private theorem total_bound (t) : Price (0.19*d) ((total m τ P).coeff t) := by
  rw [total, coeff_sum]
  refine .sum fun k hk => ?_
  rw [coeff_smul]
  obtain ⟨hk, hi⟩ := Finset.mem_Icc.mp hk
  refine ((h.scale.pow k).smul (h.bound hk hi t)).mono ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [h.nonneg]

private theorem near_bound :
    Price (0.19*d) (cov m τ x z P y - mom x z) := by
  rw [cov, add_sub_cancel_left]
  exact fun i => h.at_point.mv_eval0 (grad_bound h.total_bound i)

private theorem mom_bound : Price (-d/100) (mom x z) := by
  intro i
  fin_cases i
  · exact Price.one.mono (by linarith [h.nonneg])
  · exact h.z_bound.neg.mono (by linarith [h.nonneg])
  · exact h.x_bound.neg.mono (by linarith [h.nonneg])
  · exact ((Price.real (1/2)).mul ((h.x_bound.pow 2).add (h.z_bound.pow 2))).mono (by linarith)

private theorem voice_bound {k} (hk : k ≤ m) :
    Price (k*(0.19*d) - d/100) (voice x z τ y P k) := by
  have hp : Price (-d/100) (fun i => eval y (pitch x z P k i)) := by
    intro i
    unfold pitch
    split
    · simp only [Function.comp_apply, eval_C]
      exact h.mom_bound.apply i
    · exact h.at_point.mv_eval0 (grad_bound (h.bound (by omega) hk) i)
  refine ((h.scale.pow k).smul hp).mono ?_
  nlinarith [h.nonneg]

private theorem form_bound {k} (hk : k ≤ m) :
    Price (k*(0.19*d) - d/100) (form g τ y k) :=
  fun a b => ((h.scale.pow k).mul (h.at_point.mv_eval0 (h.coeff_g hk a b))).mono (by linarith)

omit h

private def weight (r : ℕ × ℕ × ℕ) := r.1 + r.2.1 + r.2.2

include h in
private theorem cancel (k : ℕ) (hk : k ≤ m) :
    ∑ r ∈ cube m with weight r = k,
      voice x z τ y P r.2.1 ⬝ᵥ (form g τ y r.1 *ᵥ voice x z τ y P r.2.2) = 0 := by
  have e : ((cube m).filter (weight · = k)) = triples k := by
    ext
    simp [cube, weight, triples]; grind
  rw [e]
  convert! congrArg (fun p => τ^k * eval y p) (h.null hk) using 1
  · rw [eik, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← (Finset.mem_filter.mp hr).2]
    rw [voice, form, voice, Matrix.mulVec_smul, Matrix.smul_mulVec,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, pow_add, pow_add]
    simp only [smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_mul]
    rw [mul_left_comm (τ^r.2.2), mul_left_comm (τ^r.2.1), mul_assoc, mul_assoc]
  · simp

private theorem pair {a b c : ℝ} {u v : Fin 4 → K} {M : KMat 4 4}
    (hu : Price a u) (hM : Price b M) (hv : Price c v) :
    Price (a + (b + c)) (u ⬝ᵥ (M *ᵥ v)) :=
  .sum fun i _ => (hu.apply i).mul ((hM.mulVec hv).apply i)

include h

private theorem tail {i j k : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (hijk : m < i+j+k) : Price ((m+1 : ℝ) * (0.16*d))
      (voice x z τ y P j ⬝ᵥ (form g τ y i *ᵥ voice x z τ y P k)) := by
  refine (pair (h.voice_bound hj) (h.form_bound hi) (h.voice_bound hk)).mono ?_
  have htot : (m:ℝ)+1 ≤ i+j+k := by exact_mod_cast hijk
  linarith only [mul_le_mul_of_nonneg_right htot h.nonneg,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h.nonneg]

private theorem principal :
    Price ((m+1 : ℝ) * (0.16*d))
      (cov m τ x z P y ⬝ᵥ ((∑ k ∈ Finset.range (m+1), form g τ y k) *ᵥ cov m τ x z P y)) := by
  rw [cov_sum, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [sum_dotProduct, Matrix.mulVec_sum, dotProduct_sum, ← Finset.sum_product']
  change Price ((m+1 : ℝ) * (0.16*d))
      (∑ r ∈ cube m, voice x z τ y P r.2.1 ⬝ᵥ (form g τ y r.1 *ᵥ voice x z τ y P r.2.2))
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hr => Finset.mem_image_of_mem weight hr)]
  refine .sum fun k _ => ?_
  by_cases hk : k ≤ m
  · rw [h.cancel k hk]
    exact .zero
  refine .sum fun r hr => ?_
  simp [cube, weight] at hr
  apply h.tail <;> grind

private theorem accurate : Accurate m x z P d τ y G := by
  refine ⟨h.total_bound, h.near_bound, ?_⟩
  have hv : Price (-d/100) (cov m τ x z P y) := by
    rw [← sub_add_cancel (cov m τ x z P y) (mom x z)]
    exact (h.near_bound.mono (by linarith [h.nonneg])).add h.mom_bound
  let A := ∑ k ∈ Finset.range (m+1), form g τ y k
  have he : Price ((m+1 : ℝ) * (0.19*d)) (G-A) := by
    intro i j
    dsimp [A]
    rw [Matrix.sum_apply]
    exact h.error i j
  rw [← sub_add_cancel G A, Matrix.add_mulVec, dotProduct_add]
  exact ((pair hv he hv).mono (by nlinarith [h.nonneg])).add h.principal

end Song.Audible

public theorem chirp_exists : Nonempty Chirp :=
  ⟨{ score := fun _ _ => Composition.sound_exists.choose
     sound := fun _ _ => Composition.sound_exists.choose_spec
     price := by
       intro _ _ _ f s m a ha hr i k t
       rw [Score.tune, coeff_map]
       exact Price.mv_aeval hr ha (f.bound i k t)
     lifts := by
       intro _ _ _ _ _ _ f s m U hr i k t
       simp only [Score.tune, coeff_map]
       exact LiftsOn.mv_aeval _ hr
     evaluate := Audible.accurate }⟩

public section

@[expose, instance_reducible] def chirp : Chirp := Classical.choice chirp_exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.chirp

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
