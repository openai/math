module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.SVD
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Existence of a balanced representative

We minimize log-square energy on a closed conjugation-invariant locus
of matrix tuples. To differentiate at a minimizer, use an explicit upper
support instead of taking any derivatives of singular-value parameters.
Along every conjugation direction the upper bound on the change
in energy has derivative zero at the minimizer. Testing all directions
forces the sum of the imbalance matrices to vanish.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

namespace SVD

def energy (s : SVD n) := ∑ i, s.y i ^ 2

-- a(y) ≥ 1, a(y) − a(−y) = y, and band(y) × exp(y)^2 = a(y).
def a (y : ℝ) := max y 0 + 1
def band (y : ℝ) := a y * Real.exp (-(2*y))

def weight (s : SVD n) := pad s.r (band ∘ s.y)

def pulse (s : SVD n) (X : Mat n) := tr (Xᴴ * X * s.weight)

/-- Upper support up to a constant depending on `s`. -/
def charge (s : SVD n) (x : GL n ℂ) :=
  s.pulse x.val + s.flip.pulse (star x⁻¹).val

lemma a_diff (y) : a y - a (-y) = y := by
  unfold a
  rcases le_total y 0 with h|h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

lemma band_mul (y) : Real.exp (y+y) * band y = a y := by
  rw [band, mul_left_comm, ← Real.exp_add, two_mul, add_neg_cancel, Real.exp_zero, mul_one]

lemma boost (x y) : 2 * (a y - 1) * (x-y) + Real.exp (2*(x-y)) - 1 + a y ≤
    Real.exp (x+x) * band y := by
  have hy : 0 ≤ a y - 1 := by simp [a]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(x-y))) hy
  rw [band, mul_left_comm _ (a y), ← Real.exp_add,
    show x + x + -(2*y) = 2*(x-y) by ring]
  linarith only [h]

lemma exp_pair (d : ℝ) : d ^ 2 ≤ Real.exp (2*d) + Real.exp (2*(-d)) - 2 := by
  rw [two_mul, two_mul, Real.exp_add, Real.exp_add]
  have h (z : ℝ) (hz : 0 ≤ z) : z ^ 2 ≤ (Real.exp z - Real.exp (-z)) ^ 2 := by
    have e : Real.exp (-z) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hz)
    exact pow_le_pow_left₀ hz (by linarith [Real.add_one_le_exp z]) 2
  have e : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  rcases le_total 0 d with hd|hd
  · linarith only [h d hd, e]
  · have hh := h (-d) (neg_nonneg.mpr hd)
    rw [neg_neg] at hh
    linarith only [hh, e]

lemma support_one (x y) :
    x ^ 2 + (a y + a (-y) - y ^ 2) ≤
      Real.exp (x+x) * band y + Real.exp (-x + -x) * band (-y) := by
  have h := boost (-x) (-y)
  rw [show -x - -y = -(x-y) by ring] at h
  linarith only [boost x y, h, exp_pair (x-y), congrArg (· * (x-y)) (a_diff y)]

lemma gram (s : SVD n) :
    s.mat.valᴴ * s.mat.val = pad s.r (fun i => Real.exp (s.y i + s.y i)) := by
  simp only [svd, conjTranspose_mul, conjTranspose_conjTranspose, ex_adj, Matrix.mul_assoc,
    uleft]
  rw [← Matrix.mul_assoc (ex _), ex_mul, ← Matrix.mul_assoc]
  rfl

lemma gram_w (s : SVD n) :
    s.mat.valᴴ * s.mat.val * s.weight = pad s.r (a ∘ s.y) := by
  simp only [gram, weight, pad, Matrix.mul_assoc, uleft]
  rw [← Matrix.mul_assoc (D _), D_mul]
  simp only [Function.comp_def, band_mul]

lemma pulse_self (s : SVD n) : s.pulse s.mat.val = ∑ i, a (s.y i) := by
  rw [pulse, gram_w, pad, tr_comm, uleft, tr_D]
  rfl

lemma gram_left (s : SVD n) :
    s.mat.val * s.weight * s.mat.valᴴ = pad s.l (a ∘ s.y) := by
  simp only [svd, weight, pad, conjTranspose_mul, conjTranspose_conjTranspose, ex_adj,
    Matrix.mul_assoc, uleft]
  rw [← Matrix.mul_assoc (D _), ← Matrix.mul_assoc (ex _)]
  have aux (y) : Real.exp y * (band y * Real.exp y) = a y := by
    rw [mul_comm (band _), ← mul_assoc, ← Real.exp_add, band_mul]
  simp only [ex, D_mul, Function.comp_def, aux]

def cross (s t : SVD n) : Uni n := star t.r * s.r

lemma pulse_eq (s t : SVD n) :
    s.pulse t.mat.val =
      ∑ i, ∑ j, Real.exp (t.y i + t.y i) * band (s.y j) * ‖(s.cross t).val i j‖ ^ 2 := by
  rw [pulse, gram]
  refine Eq.trans ?_ (tr_weight (s.cross t).val (fun i => Real.exp (t.y i + t.y i)) (band ∘ s.y))
  rw [← tr_turn s.r (_ * s.weight)]
  have e : (s.cross t).val = t.r.valᴴ * s.r.val := rfl
  simp only [e, pad, weight, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ulinv, Matrix.mul_one]

lemma support (s t : SVD n) :
    t.energy - s.energy ≤ s.charge t.mat - s.charge s.mat := by
  suffices t.energy + (s.charge s.mat - s.energy) ≤ s.charge t.mat by linarith only [this]
  simp only [energy, charge, ← flip_mat, pulse_self]
  rw [pulse_eq, pulse_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← mass_row _ (urinv (s.cross t)), ← mass_col _ (ulinv (s.cross t)) (fun i =>
    a (s.y i) + a (s.flip.y i) - s.y i ^ 2)]
  have e : s.flip.cross t.flip = s.cross t := rfl
  simp only [← Finset.sum_add_distrib, e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (support_one (t.y i) (s.y j)) (sq_nonneg _)

/-! ## First variation -/

lemma sym_term (s : SVD n) (X Y : Mat n) :
    tr (Xᴴ * Y * s.weight) = tr (Yᴴ * X * s.weight) := by
  rw [← tr_adj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, weight,
    pad_adj, tr_comm]

lemma gram_w' (s : SVD n) :
    s.weight * (s.mat.valᴴ * s.mat.val) = pad s.r (a ∘ s.y) := by
  have e := congrArg Matrix.conjTranspose s.gram_w
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, weight, pad_adj] using e

def force (s : SVD n) := pad s.l (a ∘ s.y) - pad s.r (a ∘ s.y)

lemma vary (s : SVD n) (Y : Mat n) :
    tr (s.mat.valᴴ * (Y * s.mat.val - s.mat.val * Y) * s.weight) =
    tr (Y * s.force) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, force, Matrix.mul_sub, map_sub,
    ← s.gram_left, ← s.gram_w']
  congr 1
  · rw [Matrix.mul_assoc, tr_comm]
    simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc _ _ Y, Matrix.mul_assoc, tr_comm]
    simp only [Matrix.mul_assoc]

def Starts (c : ℝ → GL n ℂ) (Y : Mat n) :=
  c 0 = 1 ∧ HasDerivAt (fun t => (c t).val) Y 0 ∧ HasDerivAt (fun t => (c t)⁻¹.val) (-Y) 0

lemma curve (Y : Mat n) : ∃ c, Starts c Y := by
  refine ⟨fun t => ⟨NormedSpace.exp (t • Y), NormedSpace.exp (t • -Y), ?_, ?_⟩, ?_⟩
  · rw [smul_neg]
    refine Eq.trans (NormedSpace.exp_add_of_commute (Commute.refl (t • Y)).neg_right).symm ?_
    rw [add_neg_cancel, NormedSpace.exp_zero]
  · rw [smul_neg]
    refine Eq.trans (NormedSpace.exp_add_of_commute (Commute.refl (t • Y)).neg_left).symm ?_
    rw [neg_add_cancel, NormedSpace.exp_zero]
  · have dx (X : Mat n) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)
    exact ⟨Units.ext (show NormedSpace.exp ((0 : ℝ) • Y) = 1 by simp), dx Y, dx (-Y)⟩

lemma Starts.dual {c} {Y : Mat n} (h : Starts c Y) :
    Starts (fun t => star (c t)⁻¹) (star (-Y)) := by
  refine ⟨by simp [h.1], h.2.2.star, ?_⟩
  simpa only [← star_inv, inv_inv, Units.coe_star, star_neg, neg_neg] using! h.2.1.star

omit [DecidableEq n] in
lemma dtr {z : ℝ → Mat n} {X} (h : HasDerivAt z X 0) :
    HasDerivAt (fun t => tr (z t)) (tr X) 0 :=
  (LinearMap.toContinuousLinearMap (tr (n := n))).hasFDerivAt.comp_hasDerivAt 0 h

lemma dpulse (s : SVD n) {z : ℝ → Mat n} {X} (h : HasDerivAt z X 0) :
    HasDerivAt (fun t => s.pulse (z t)) (2 * tr ((z 0)ᴴ * X * s.weight)) 0 := by
  have e : 2 * tr ((z 0)ᴴ * X * s.weight) =
      tr ((Xᴴ * z 0 + (z 0)ᴴ * X) * s.weight) := by
    rw [add_mul, map_add, two_mul, s.sym_term X]
  rw [e]
  exact dtr ((h.star.fun_mul h).mul_const s.weight)

lemma pulse_along (s : SVD n) {c} {Y} (h : Starts c Y) :
    HasDerivAt (fun t => s.pulse (c t * s.mat * (c t)⁻¹).val)
      (2 * tr (Y * s.force)) 0 := by
  let z t := (c t * s.mat * (c t)⁻¹).val
  have dz : HasDerivAt z (Y * s.mat.val - s.mat.val * Y) 0 := by
    simpa only [h.1, inv_one, Units.val_one, one_mul, mul_one, mul_neg, sub_eq_add_neg]
      using! (h.2.1.mul_const s.mat.val).fun_mul h.2.2
  have e : z 0 = s.mat.val := by simp [z, h.1]
  have d := s.dpulse dz
  rw [e, s.vary] at d
  exact d

lemma tr_force_adj (s : SVD n) (Y : Mat n) :
    tr (star Y * s.force) = tr (Y * s.force) := by
  rw [← tr_adj, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    force, conjTranspose_sub, pad_adj, pad_adj, tr_comm]

lemma force_diff (s : SVD n) : s.B = s.force - s.flip.force := by
  have pad (u : Uni n) :
      pad u (a ∘ s.y) - pad u (a ∘ s.flip.y) = pad u s.y := by
    rw [pad_sub]
    exact congrArg _ (funext fun _ => a_diff _)
  have l : s.flip.l = s.l := rfl
  have r : s.flip.r = s.r := rfl
  rw [force, force, l, r, sub_sub_sub_comm, pad, pad, B]

lemma charge_along (s : SVD n) {c} {Y} (h : Starts c Y) :
    HasDerivAt (fun t => s.charge (c t * s.mat * (c t)⁻¹))
      (2 * tr (Y * s.B)) 0 := by
  have dual (x : GL n ℂ) : star (x * s.mat * x⁻¹)⁻¹ =
      star x⁻¹ * s.flip.mat * (star x⁻¹)⁻¹ := by
    simp [flip_mat]
  have d := s.flip.pulse_along h.dual
  rw [tr_force_adj, neg_mul, map_neg] at d
  simp only [charge, dual]
  rw [force_diff, mul_sub, map_sub, sub_eq_add_neg, mul_add]
  exact (s.pulse_along h).add d

/-! ## Minimizer -/

variable {ι : Type} [Fintype ι]

def total (s : ι → SVD n) := ∑ i, (s i).energy

lemma continuous_total : Continuous (total (n := n) (ι := ι)) := by
  unfold total energy y
  fun_prop

lemma compact_total (M : ℝ) : IsCompact {s : ι → SVD n | total s ≤ M} := by
  let : CompactSpace (Uni n) := compact_uni
  have box : IsCompact (Set.univ.pi (fun _ : ι =>
      (Set.univ ×ˢ (Set.univ ×ˢ Set.univ.pi (fun _ => Set.Icc (-(M+1)) (M+1))) :
        Set (SVD n)))) :=
    isCompact_univ_pi fun _ => isCompact_univ.prod
      (isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  refine box.of_isClosed_subset (isClosed_le continuous_total continuous_const)
    fun (s : ι → SVD n) h i _ => ⟨trivial, trivial, fun j _ => ?_⟩
  have e : ((s i).y j)^2 ≤ M := calc
    _ ≤ (s i).energy := Finset.single_le_sum (fun k _ => sq_nonneg ((s i).y k)) (Finset.mem_univ j)
    _ ≤ total s := Finset.single_le_sum (f := fun k => (s k).energy)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ M := h
  change -(M+1) ≤ (s i).y j ∧ (s i).y j ≤ M+1
  constructor <;> linarith [sq_nonneg ((s i).y j - 1/2), sq_nonneg ((s i).y j + 1/2)]

variable {S : Set (ι → GL n ℂ)}

def tuple (s : ι → SVD n) := (fun i => (s i).mat)

omit [Fintype ι] in
lemma onto : Function.Surjective (tuple (ι := ι) (n := n)) := by
  intro x
  choose s h using fun i => exists_svd (x i)
  exact ⟨s, funext h⟩

lemma minimizing (hs : S.Nonempty) (hc : IsClosed S) :
    ∃ s, tuple s ∈ S ∧ ∀ t, tuple t ∈ S → total s ≤ total t := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨u,rfl⟩ := onto x
  have htuple : Continuous (tuple (ι := ι) (n := n)) :=
    continuous_pi fun i => continuous_mat.comp (continuous_apply _)
  obtain ⟨s, ⟨h1,h2⟩, hs⟩ := ((compact_total (total u)).inter_right
    (hc.preimage htuple)).exists_isMinOn ⟨u, le_refl (total u), hx⟩ continuous_total.continuousOn
  refine ⟨s, h2, fun t h => ?_⟩
  rcases le_total (total t) (total u) with ht|ht
  · exact hs ⟨ht,h⟩
  · exact le_trans h1 ht

end SVD

open SVD in
/-- A nonempty closed conjugation-invariant locus contains a balanced tuple. -/
public lemma exists_balanced {ι : Type} [Fintype ι] {S : Set (ι → GL n ℂ)}
    (hs : S.Nonempty) (hc : IsClosed S)
    (hS : ∀ x ∈ S, ∀ g, (fun i => g * x i * g⁻¹) ∈ S) :
    ∃ x ∈ S, Balanced fun i => (x i).val := by
  obtain ⟨s, hs, low⟩ := minimizing hs hc
  refine ⟨tuple s, hs, s, fun _ => rfl, ?_⟩
  let B := ∑ i, (s i).B
  obtain ⟨c, by_c⟩ := curve Bᴴ
  let x (t : ℝ) (i : ι) := c t * (s i).mat * (c t)⁻¹
  let e t := ∑ i, (s i).charge (x t i)
  have lo : IsLocalMin e 0 := by
    apply Filter.Eventually.of_forall
    intro t
    obtain ⟨p, hp⟩ := onto (x t)
    have h := low p (hp ▸ hS _ hs (c t))
    have cmp := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => support (s i) (p i))
    simp only [Finset.sum_sub_distrib] at cmp
    have sol := sub_nonneg.mp (le_trans (sub_nonneg.mpr h) cmp)
    have h0 : x 0 = tuple s := funext fun i => by simp [x, by_c.1, tuple]
    change e 0 ≤ e t
    simpa only [e, h0, ← hp, tuple] using sol
  have d : HasDerivAt e (∑ i, 2 * tr (Bᴴ * (s i).B)) 0 :=
    HasDerivAt.fun_sum fun i _ => charge_along _ by_c
  have zero := lo.hasDerivAt_eq_zero d
  rw [← Finset.mul_sum, ← map_sum, ← Matrix.mul_sum, tr_sq B] at zero
  simpa using zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit
