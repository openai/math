module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralCasimir
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Spectral.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsTimeLap

/-!
# Wave multipliers: SpectralAPI
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Spectral

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Micro
open S3 (deg)
open Ultra Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
## The helicity polynomial on symbols

Algebra for the spectral interpolation. The symbol of the Casimir difference
is the sum, over two slots, of single cross-product actions. Thus we can test
matrix identities on a resolution of the identity indexed by the single-slot
eigenvalues. This identifies the extreme selectors with `helMat`.
-/

section
open Matrix
open scoped Kronecker

local notation "M" => Matrix (Fin 3) (Fin 3) ℂ
local notation "W" => Matrix WaveIx WaveIx ℂ

def rad (ξ : V 3) := Real.sqrt (ξ ⬝ᵥ ξ)
def dir (ξ : V 3) := (rad ξ)⁻¹ • ξ

variable {ξ : V 3}

theorem rad_pos (h : ξ ≠ 0) : 0 < rad ξ :=
  Real.sqrt_pos.mpr <| by
    obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (ξ j)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

theorem dir_unit (h : ξ ≠ 0) : dir ξ ⬝ᵥ dir ξ = 1 := by
  have hr := (rad_pos h).ne'
  have h2 : rad ξ ^ 2 = ξ ⬝ᵥ ξ :=
    Real.sq_sqrt (Real.sqrt_pos.mp (rad_pos h)).le
  rw [dir, smul_dotProduct, dotProduct_smul, ← h2, smul_eq_mul, smul_eq_mul]
  field_simp

theorem dir_smul {r : ℝ} (hr : 0 < r) : dir (r • ξ) = dir ξ := by
  rw [dir, rad, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hr.le, _root_.mul_inv_rev, mul_smul,
    inv_smul_smul₀ hr.ne']
  rfl

def P (n : V 3) : M := .of fun i j => (n i : ℂ) * n j
def C (n : V 3) : M := .of fun i j => Complex.I * cross3 n (Pi.single j 1) i

section
local notation "e" i:arg => (Pi.single i 1 : V 3)

theorem cross_entry (n : V 3) (j i) :
    cross3 n (e j) i = n ⬝ᵥ cross3 (e j) (e i) := by
  rw [← cross3_dot, dotProduct_single, mul_one]

theorem C_entry (n : V 3) (i j) : C n i j = Complex.I * ↑(n ⬝ᵥ cross3 (e j) (e i)) :=
  congrArg (fun r : ℝ => Complex.I * r) (cross_entry n j i)

theorem C_action (n v : V 3) (i) :
    ∑ j, C n i j * v j = Complex.I * cross3 n v i := by
  have cw (v) : cross3 n v i = cross3 (e i) n ⬝ᵥ v := by
    rw [cross3_dot, single_dotProduct, one_mul]
  simp only [C, of_apply, cw, dotProduct_single, mul_one]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

theorem C_P (n : V 3) : C n * P n = 0 := by
  ext i j
  simp only [mul_apply, P, of_apply, ← mul_assoc, ← Finset.sum_mul, C_action, cross3_self]
  simp

theorem C_sq {n : V 3} (h : n ⬝ᵥ n = 1) : C n * C n = 1 - P n := by
  ext i j
  conv_lhs =>
    rw [mul_apply]
    arg 2
    ext k
    rw [show C n k j = Complex.I * cross3 n (e j) k from rfl, mul_left_comm]
  rw [← Finset.mul_sum, C_action, cross3_cross3, dotProduct_single, mul_one, h, one_smul,
    ← mul_assoc, Complex.I_mul_I]
  by_cases he : i = j <;> simp [P, one_apply, he, mul_comm]

theorem C_H (n) : (C n)ᴴ = C n := by
  ext i j
  rw [conjTranspose_apply, C_entry, C_entry, cross3_swap, dotProduct_neg]
  simp

theorem C_eps (ξ) (j k) :
    C ξ j k = ∑ i, Complex.I * ξ i * eps3 i k j := by
  have h (i) : eps3 i k j = cross3 (e k) (e j) i := by
    rw [eps3, cross_entry, single_dotProduct, one_mul]
  simp only [C_entry, dotProduct, Complex.ofReal_sum, Finset.mul_sum,
    Complex.ofReal_mul, mul_assoc, h]

end

theorem vec_eq (s ξ) :
    helVecMat s ξ = (2:ℂ)⁻¹ • (1 - P (dir ξ) + (s.val : ℂ) • C (dir ξ)) := by
  ext
  simp [helVecMat, C, P, rad, dir, one_apply]
  ring

theorem C_helVec (s) (h : ξ ≠ 0) :
    C (dir ξ) * helVecMat s ξ = (s.val : ℂ) • helVecMat s ξ := by
  rw [vec_eq, mul_smul_comm, mul_add, mul_sub, mul_one, C_P,
    mul_smul_comm, C_sq (dir_unit h)]
  cases s <;> simp only [Sense.val, Complex.ofReal_one, Complex.ofReal_neg] <;> module

theorem helVec_mul (s t) (h : ξ ≠ 0) :
    helVecMat s ξ * helVecMat t ξ = if s = t then helVecMat s ξ else 0 := by
  conv_lhs => lhs; rw [vec_eq, ← C_sq (dir_unit h)]
  rw [smul_mul_assoc, add_mul, smul_mul_assoc, mul_assoc, C_helVec _ h,
    mul_smul_comm, C_helVec _ h]
  cases s <;> cases t <;> simp only [Sense.val, Complex.ofReal_one, Complex.ofReal_neg,
    ↓reduceIte, reduceCtorEq] <;> module

theorem helVec_H (s ξ) : (helVecMat s ξ)ᴴ = helVecMat s ξ := by
  have ph (n) : (P n)ᴴ = P n := by ext; simp [P, mul_comm]
  rw [vec_eq]
  simp [C_H, ph]

theorem helVec_trace (s) (h : ξ ≠ 0) : (helVecMat s ξ).trace = 1 := by
  have cp (n : V 3) : (P n).trace = ↑(n ⬝ᵥ n) := by simp [P, trace, dotProduct]
  have ct (n : V 3) : (C n).trace = 0 := by
    simp [trace, C_entry, cross3_self]
  rw [vec_eq, trace_smul, trace_add, trace_sub, trace_one, cp, dir_unit h, trace_smul, ct]
  norm_num

theorem ket_hel (s ξ) :
    helMat s ξ = 1 ⊗ₖ (helVecMat s ξ ⊗ₖ helVecMat s ξ) := by
  ext
  simp [helMat, kroneckerMap_apply, one_apply]

theorem ket_sense (f) :
    senseDiag f = diagonal f ⊗ₖ 1 := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp [senseDiag, kroneckerMap_apply, diagonal_apply, one_apply, ite_and]
  split_ifs <;> rfl

theorem hel_mul (s t) (h : ξ ≠ 0) :
    helMat s ξ * helMat t ξ = if s = t then helMat s ξ else 0 := by
  rw [ket_hel, ket_hel, ← mul_kronecker_mul, ← mul_kronecker_mul, helVec_mul _ _ h]
  split <;> simp

theorem hel_herm (s ξ) : (helMat s ξ)ᴴ = helMat s ξ := by
  simp [ket_hel, conjTranspose_kronecker, helVec_H]

theorem hel_comm (s ξ f) : helMat s ξ * senseDiag f = senseDiag f * helMat s ξ := by
  simp [ket_hel, ket_sense, ← mul_kronecker_mul]

theorem hel_trace (s t) (h : ξ ≠ 0) :
    (helMat s ξ * senseMat t).trace = 1 := by
  rw [ket_hel, senseMat, ket_sense, ← mul_kronecker_mul, mul_one, one_mul,
    trace_kronecker, trace_kronecker, helVec_trace _ h, trace_diagonal]
  simp

theorem hel_smul (s ξ) {r : ℝ} (h : 0 < r) : helMat s (r • ξ) = helMat s ξ := by
  rw [ket_hel, ket_hel, vec_eq, vec_eq, dir_smul h]

theorem cd_hel (s) (h : ξ ≠ 0) : ContDiffAt ℝ ∞ (helMat s) ξ := by
  have hd : ContDiffAt ℝ ∞ dir ξ :=
    (((by unfold dotProduct; fun_prop : ContDiffAt ℝ ∞ (fun y => y ⬝ᵥ y) ξ).sqrt
      (Real.sqrt_pos.mp (rad_pos h)).ne').inv (rad_pos h).ne').smul contDiffAt_id
  have hv (i j) : ContDiffAt ℝ ∞ (fun y => helVecMat s y i j) ξ := by
    simp only [vec_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, P, C_entry, of_apply,
      smul_eq_mul]
    have ofR {f : V 3 → ℝ} (hf : ContDiffAt ℝ ∞ f ξ) : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) ξ :=
      Complex.ofRealCLM.contDiff.comp_contDiffAt ξ hf
    refine contDiffAt_const.mul ((contDiffAt_const.sub ((ofR ?_).mul (ofR ?_))).add
      (contDiffAt_const.mul (contDiffAt_const.mul (ofR ?_))))
    · fun_prop
    · fun_prop
    · unfold dotProduct; fun_prop
  change ContDiffAt ℝ ∞ (fun ξ => (helMat s ξ : WaveIx → WaveIx → ℂ)) ξ
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [ket_hel, kroneckerMap_apply]
  exact contDiffAt_const.mul ((hv _ _).mul (hv _ _))

/-! ### Symbol of the quarter Casimir difference -/

def cas (ξ : V 3) : W := ∑ i, (Complex.I * ξ i) • waveCross i

theorem cas_K (ξ) :
    cas ξ = 1 ⊗ₖ ((C ξ ⊗ₖ 1) + (1 ⊗ₖ C ξ)) := by
  ext ⟨s, j, k⟩ ⟨t, l, m⟩
  by_cases h : s = t <;>
    simp [cas, waveCross, Matrix.sum_apply, kroneckerMap_apply, C_eps, one_apply, h,
    mul_add, Finset.sum_add_distrib]

/-- Five possible shifts from right to wave frequency. -/
abbrev ShiftIx : Type := Set.Icc (-2:ℤ) 2

def dval (d : ShiftIx) : ℝ := (d.1 : ℝ)

def tip (s : Sense) : ShiftIx :=
  match s with
  | .neg => ⟨-2, by constructor <;> decide⟩
  | .pos => ⟨2, by constructor <;> decide⟩

def weight (i : Fin 3) : ℤ := i - (1 : ℤ)

def δ (i j : Fin 3) : ShiftIx :=
  ⟨weight i + weight j, by unfold weight; constructor <;> omega⟩

def line (ξ : V 3) : Fin 3 → M := ![helVecMat .neg ξ, P (dir ξ), helVecMat .pos ξ]

def ray (ξ : V 3) (i j : Fin 3) : W := 1 ⊗ₖ (line ξ i ⊗ₖ line ξ j)

theorem sum_ray (ξ) : ∑ i, ∑ j, ray ξ i j = 1 := by
  have e : ∑ i, line ξ i = 1 := by
    simp [line, Fin.sum_univ_three, vec_eq, Sense.val]
    module
  calc
    _ = 1 ⊗ₖ ((∑ i, line ξ i) ⊗ₖ (∑ i, line ξ i)) := by
      ext; simp only [ray, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [e, one_kronecker_one, one_kronecker_one]

def scaled (ξ : V 3) : W := ((rad ξ : ℂ)⁻¹) • cas ξ

theorem scaled_ray (h : ξ ≠ 0) (i j) :
    scaled ξ * ray ξ i j = (dval (δ i j) : ℂ) • ray ξ i j := by
  have cw (k) : C (dir ξ) * line ξ k = (weight k : ℂ) • line ξ k := by
    fin_cases k <;> norm_num [line, weight, C_helVec _ h, Sense.val, C_P]
  have e : scaled ξ = cas (dir ξ) := by
    rw [scaled, cas, cas, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul]
    congr 1
    simp [dir]; ring
  rw [e, ray, cas_K, ← mul_kronecker_mul, add_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, cw, cw]
  simp [dval, δ, add_smul, smul_kronecker, kronecker_smul, kronecker_add]

theorem nz_delta {d j} (h : d ≠ j) : (dval d : ℂ) - dval j ≠ 0 := by
  rw [sub_ne_zero]
  simp only [dval, Complex.ofReal_intCast, ne_eq, Int.cast_inj]
  exact fun he => h (Subtype.ext he)

/-- Matrix polynomial used in Lagrange interpolation. Each factor is
one at the target eigenvalue d and zero at j ≠ d. -/
def factors (d : ShiftIx) (l : List ShiftIx) (ξ : V 3) : W :=
  (l.map fun j =>
    1 + ((dval d : ℂ) - dval j)⁻¹ • (scaled ξ - (dval d : ℂ) • 1)).prod

def allShifts : List ShiftIx := (Finset.univ : Finset ShiftIx).toList

def selector (d : ShiftIx) := factors d allShifts

theorem selector_ray (h : ξ ≠ 0) (d i j) :
    selector d ξ * ray ξ i j = if d = δ i j then ray ξ i j else 0 := by
  let a (k) : ℂ := 1 + ((dval d : ℂ) - dval k)⁻¹ * ((dval (δ i j) : ℂ) - dval d)
  have prod (l : List ShiftIx) :
      factors d l ξ * ray ξ i j = (l.map a).prod • ray ξ i j := by
    unfold factors
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ih, mul_smul_comm, add_mul, smul_mul_assoc, sub_mul, smul_mul_assoc,
        one_mul, scaled_ray h]
      unfold a
      module
  rw [selector, prod]
  split
  next he => simp [a, he]
  next hn =>
    have hz : a (δ i j) = 0 := by
      dsimp [a]
      rw [← neg_sub (dval d : ℂ), mul_neg, inv_mul_cancel₀ (nz_delta hn), add_neg_cancel]
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, by simp [allShifts], hz⟩), zero_smul]

theorem sum_selector (h : ξ ≠ 0) : ∑ d, selector d ξ = 1 := by
  rw [← mul_one (∑ d, _), ← sum_ray ξ]
  simp [Finset.mul_sum, Finset.sum_mul, selector_ray h]

theorem tip_selector (h : ξ ≠ 0) (s) : selector (tip s) ξ = helMat s ξ := by
  rw [← mul_one (selector _ _), ← sum_ray ξ, ket_hel]
  simp only [Finset.mul_sum, selector_ray h]
  cases s <;> simp +decide only [Fin.sum_univ_three, ↓reduceIte, zero_add, add_zero] <;> rfl

end

/-!
## Wave profile template

A template describes the wave multipliers of `SpectralAPI` in a
common form. Besides the two profile variables we allow a smooth
dependence on x; this plays the role of inverse radius on the
spectrum, zero in the symbol. Its purpose: closure properties
under radius shifts, and Lagrange coefficients for interpolation.
-/

section

abbrev Shape := ℝ → ℝ → ℝ → ℂ

def angular (C : ℝ) (g : Shape) : Prop :=
  ∀ t r x, g t r x ≠ 0 → 0 < r ∧ |t| ≤ C*r

abbrev Vars := ℝ × ℝ × ℝ

def rescale (L : ℝ) (g : Shape) (q : Vars) := g (L*q.1) (L*q.2.1) q.2.2

structure Template (b : Budget) (A : Hy ℝ) (m : ℝ) (g : Hy Shape) : Prop where
  angle : ∃ C : ℝ, 0 ≤ C ∧ Ev (angular C g)
  jet {L : Hy ℝ} (hL : Ev (1 ≤ L)) {p : Vars} (hr : 0 < p.2.1)
    {q : Hy Vars} (hq : Near (𝓝 p) q) : AllJetAt b (A*L^m) (rescale L g) q

namespace Template

variable {b : Budget} {A : Hy ℝ} {m : ℝ} {g : Hy Shape}

theorem axis (h : Template b A m g) : Ev (∀ t x, g t 0 x = 0) := by
  obtain ⟨_, _, h⟩ := h.angle
  exact h.mono fun h t x => by_contra fun hn => lt_irrefl _ (h t _ x hn).1

theorem weightBy (h : Template b A m g) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Template b A m (fun t r x => a x • g t r x) where
  angle := by
    obtain ⟨C, hC, h⟩ := h.angle
    exact ⟨C, hC, h.mono fun h t r x hn => h t r x (fun he => hn (by simp [he]))⟩
  jet {_} hL {_} hr {_} hq :=
    ((AllJetAt.of_near (ha.comp contDiff_snd.snd).contDiffAt hq).smul (h.jet hL hr hq)).mono
      (.of_ev_eq (.of_forall (one_mul _)))

theorem lower (h : Template b A m g) :
    Template b A (m - 1) (fun t r x => r⁻¹ • g t r x) where
  angle := by
    obtain ⟨C, hC, h⟩ := h.angle
    exact ⟨C, hC, h.mono fun h t r x hn => h t r x (fun he => hn (by simp [he]))⟩
  jet {L} hL {_} hr {_} hq := by
    have u := (AllJetAt.of_near (contDiffAt_snd.fst.inv hr.ne') hq).smul (h.jet hL hr hq)
    refine ((u.const_smul (c := L⁻¹) .rfl).mono (.of_ev_eq ?_)).congr ?_
    · exact hL.mono fun h => by rw [Real.rpow_sub_one (one_pos.trans_le h).ne']; ring
    · exact .of_forall (Eventually.of_forall fun y => by
        dsimp only [rescale]
        rw [mul_inv, mul_smul]; rfl)

theorem shift (h : Template b A m g) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {D : ℝ} (hp : ∀ x, 0 < a x ∧ a x ≤ D) :
    Template b A m (fun t r x => g t (r*a x) (x/a x)) where
  angle := by
    obtain ⟨C, hC, h⟩ := h.angle
    refine ⟨C*D, mul_nonneg hC ((hp 0).1.le.trans (hp 0).2), h.mono fun h t r x hn => ?_⟩
    obtain ⟨hr, ht⟩ := h _ _ _ hn
    have hr' := pos_of_mul_pos_left hr (hp x).1.le
    refine ⟨hr', ht.trans ?_⟩
    rw [mul_assoc, mul_comm D]
    gcongr
    exact (hp x).2
  jet {_} hL {p} hr {_} hq := by
    let u (p : Vars) : Vars := (p.1, p.2.1*a p.2.2, p.2.2/a p.2.2)
    have cd : ContDiffAt ℝ ∞ u p := by unfold u; fun_prop (disch := exact (hp _).1.ne')
    have hu : 0 < (u p).2.1 := mul_pos hr (hp _).1
    exact ((AllJetAt.of_near cd hq).comp_left
      (h.jet hL hu (hq.map cd.continuousAt))).congr
      (.of_forall (Eventually.of_forall fun y => by simp [u, rescale, mul_assoc]))

/-! ### To Laplacian multipliers -/

def lead (g : Shape) (t r : ℝ) := g t r 0
def total (g : Shape) (t r : ℝ) := g t r r⁻¹
def rem (g : Shape) (t r : ℝ) := total g t r - lead g t r

theorem leadCone (h : Template b A m g) : Cone b A m (lead g) := by
  intro L hL p hr q hq
  have cd : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => ((y.1, y.2, 0) : Vars)) p := by fun_prop
  exact (AllJetAt.of_near cd hq).comp_left
    (h.jet hL (p := (p.1, p.2, 0)) hr (hq.map cd.continuousAt))

theorem jet_segment (h : Template b A m g) {L : Hy ℝ} (hL : Ev (1 ≤ L))
    {q q' : Hy Vars} {p p' : Vars} (hp : 0 < p.2.1) (hp' : 0 < p'.2.1)
    (hq : Near (𝓝 p) q) (hq' : Near (𝓝 p') q')
    (z : Hy Vars) (hz : Ev (z ∈ segment ℝ q q')) :
    AllJetAt b (A*L^m) (rescale L g) z := by
  simp only [segment_eq_image_lineMap, Set.mem_image, AffineMap.lineMap_apply_module] at hz
  obtain ⟨u, hu⟩ := ev_exists.mp hz
  obtain ⟨v, hv, hn⟩ := compact_near isCompact_Icc (x := u) (hu.mono fun h => h.1)
  have hr : 0 < ((1-v) • p + v • p').2.1 := by
    change 0 < (1-v)*p.2.1 + v*p'.2.1
    rcases hv.1.eq_or_lt with h|h
    · simpa [← h] using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv.2) hp.le)
        (mul_pos h hp')
  exact (h.jet hL hr (((tendsto_const_nhds.sub hn.tendsto).smul hq.tendsto).add
    (hn.tendsto.smul hq'.tendsto))).congr_point (hu.mono fun h => h.2)

theorem remCone (h : Template b A m g) : Cone b A (m-1) (rem g) := by
  intro L hL p hr q hq
  obtain ⟨u, _, hu⟩ := compact_near isCompact_Icc (x := L⁻¹)
    (hL.mono fun h => ⟨inv_nonneg.mpr (one_pos.trans_le h).le, inv_le_one_of_one_le₀ h⟩)
  let a : Hy (ℝ × ℝ → Vars) := fun y => (y.1, y.2, L⁻¹*y.2⁻¹)
  let z : ℝ × ℝ → Vars := fun y => (y.1, y.2, 0)
  have hz : Near (𝓝 (z p)) (z q) := hq.map (show ContinuousAt z p from by unfold z; fun_prop)
  have ha : Near (𝓝 ((p.1, p.2, u*p.2⁻¹) : Vars)) (a q) :=
    let h1 := (hq.map (continuous_fst.continuousAt)).tendsto
    let h2 := (hq.map (continuous_snd.continuousAt)).tendsto
    h1.prodMk_nhds (h2.prodMk_nhds (hu.tendsto.mul (h2.inv₀ hr.ne')))
  have j := near_id (b := b) hq
  have k := AllJetAt.of_near (b := b) (contDiffAt_snd.inv hr.ne') hq
  have ja : AllJetAt b 1 a q := .prodMk j.fst (.prodMk j.snd (by
    simpa only [one_mul, Pi.inv_apply] using
      (AllJetAt.const (near_id hu).val).mul k))
  have jd : AllJetAt b L⁻¹ (fun y => a y - z y) q := by
    simp only [a, z, Prod.mk_sub_mk, sub_self, sub_zero]
    exact .prodMk .zero (.prodMk .zero ((k.const_smul .rfl).mono (.of_ev_eq (.of_forall (mul_one _)))))
  have jz : AllJetAt b 1 z q := .prodMk j.fst (.prodMk j.snd .zero)
  have seg := h.jet_segment hL (p := (p.1, p.2, u*p.2⁻¹)) (p' := z p) hr hr ha hz
  refine ((jd.comp_sub (g := z) ja jz seg).mono (.of_ev_eq ?_)).congr ?_
  · exact hL.mono fun h => by rw [Real.rpow_sub_one (one_pos.trans_le h).ne']; ring
  · exact .of_forall (Eventually.of_forall fun y => by simp only [rescale, a, z, rem, total, lead, mul_inv])

theorem valid {C} {f : Lap.Func}
    (h : ∀ t r, f t r ≠ 0 → |t| ≤ C*r) : Cone.Valid 0 (2*C^2+1) f := by
  intro t z hz high
  simp only [Cone.eval, zero_mul, zero_add]
  intro hn
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h _ _ hn) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hz] at hs
  linarith

theorem principal [BaseAPI] [RoughAPI] [BealsAPI] [SymbolAPI] [SymbolDivision]
    [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    (h : Template b A m g) :
    Principal b A m
      (MatOp.diag (fun p : CIdx × I => total g (tau p.1.1) (slam p.1.2)))
      (fun _ p => lead g (-p 0) (Real.sqrt (space p ⬝ᵥ space p)) • 1) := by
  obtain ⟨C, _, hg⟩ := h.angle
  have hp : 0 < 2*C^2+1 := by positivity
  have pv := h.leadCone.principal (I := I) 0 hp (hg.mono fun hg =>
    valid fun t r hn => (hg t r 0 hn).2)
  have re : Ev (Cone.Valid 0 (2*C^2+1) (rem g)) := by
    filter_upwards [hg] with _ h
    refine valid fun t r hn => ?_
    by_contra hc
    have hu (x) : g t r x = 0 := by_contra fun he => hc (h t r x he).2
    exact hn (by rw [rem, total, lead, hu, hu, sub_self])
  have pr := h.remCone.principal (I := I) 0 hp re
  refine (pv.add (pr.smooth.principal_zero (m := m))).congr ?_ ?_
  · refine .of_forall ?_
    intro
    unfold lapOp
    rw [← map_add]
    congr 1
    funext p
    simp [Cone.eval, Real.sqrt_sq (slam_pos _).le, rem]
  · exact .of_forall fun q p _ => by simp [Lap.expected, Cone.eval, Lap.t, Lap.z]

/-! ### Examples -/

def hom (m : ℝ) (u : ℝ × ℝ → ℂ) (t r x : ℝ) :=
  if 0 < r then r^m • u (t/r, x) else 0

theorem of_hom (m : ℝ) {u : Hy (ℝ × ℝ → ℂ)}
    (hu : ∀ p q, Near (𝓝 p) q → AllJetAt b A u q)
    (h : ∃ C : ℝ, Ev (∀ s x, C < |s| → u (s, x) = 0)) :
    Template b A m (hom m u) where
  angle := by
    obtain ⟨C, h⟩ := h
    refine ⟨max C 0, le_max_right .., h.mono fun h t r x hn => ?_⟩
    unfold hom at hn
    split at hn
    next hr =>
      refine ⟨hr, (div_le_iff₀ hr).mp ?_⟩
      rw [← abs_of_pos hr, ← abs_div]
      exact le_sup_of_le_left (le_of_not_gt fun hc => hn (by rw [h _ _ hc, smul_zero]))
    next => contradiction
  jet {L} hL {p} hr {q} hq := by
    let d (y : Vars) := (y.1 / y.2.1, y.2.2)
    have cd : ContDiffAt ℝ ∞ d p := by unfold d; fun_prop (disch := exact hr.ne')
    have hj := (AllJetAt.of_near cd hq).comp_left (hu _ _ (hq.map cd.continuousAt))
    have hj' := (AllJetAt.of_near (contDiffAt_snd.fst.rpow_const_of_ne (p := m) hr.ne') hq).smul hj
    refine ((hj'.const_smul (c := L^m) .rfl).mono
      (.of_ev_eq (.of_forall (by intro; rw [one_mul, mul_comm])))).congr ?_
    filter_upwards [hL, nearby hq (continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hr))]
      with _ h he
    have hl := one_pos.trans_le h
    filter_upwards [he] with y hy
    rw [rescale, hom, ite_eq_left (mul_pos hl hy), mul_div_mul_left _ _ hl.ne',
      Real.mul_rpow hl.le hy.le, mul_smul]

theorem bounded_near {x : Hy ℝ} {p : ℝ} (h : Near (𝓝 p) x) : x ≲[b] 1 :=
  b.of_bound ⟨|p|+1, by positivity, h.ev (p := fun x => |x| ≤ (|p|+1)*|1|) (by
    simp only [abs_one, mul_one]
    exact continuous_abs.continuousAt.eventually (ge_mem_nhds (lt_add_one _)))⟩

theorem of_wave {f : Hy Lap.Func} (hf : WaveSymbol b A m f) :
    Template b A m (fun t r _ => f t r) where
  angle := by
    obtain ⟨c, hc, h⟩ := hf.supp
    refine ⟨c⁻¹, by positivity, h.mono fun h t r _ hn => ?_⟩
    have he : c * waveSize t r ≤ r := le_of_not_gt fun hl => hn (h t r hl)
    have hw : 0 < waveSize t r := by unfold waveSize; positivity
    refine ⟨(mul_pos hc hw).trans_le he, le_trans (b := waveSize t r) ?_
      ((le_inv_mul_iff₀ hc).mpr he)⟩
    unfold waveSize
    rw [Real.le_sqrt (by positivity) (by positivity), sq_abs]
    linarith [sq_nonneg r]
  jet {L} hL {p} hr {q} hq := by
    obtain ⟨u, _, hu⟩ := compact_near isCompact_Icc (x := L⁻¹)
      (hL.mono fun h => ⟨inv_nonneg.mpr (one_pos.trans_le h).le, inv_le_one_of_one_le₀ h⟩)
    let w (s : ℝ × Vars) := Real.sqrt (s.1^2 + s.2.1^2 + s.2.2.1^2)
    let W : Hy ℝ := w (L⁻¹, q)
    have hpos : 0 < w (u, p) := by dsimp [w]; positivity
    have hn : Near (𝓝 (w (u, p))) W :=
      (show Continuous w from by unfold w; fun_prop).continuousAt.tendsto.comp
        (hu.tendsto.prodMk_nhds hq.tendsto)
    have hw : Ev (waveSize (L*q.1) (L*q.2.1) = L*W) := by
      filter_upwards [hL] with _ h
      dsimp [waveSize, W, w]
      have hl := one_pos.trans_le h
      nth_rw 3 [← Real.sqrt_sq hl.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp
    let a : Hy (Vars → ℝ × ℝ) :=
      fun y => W⁻¹ • (y.1 - q.1, y.2.1 - q.2.1)
    have j := near_id (b := b) hq
    have ja : AllJetAt b 1 a q :=
      (((j.fst.sub (.const j.fst.val)).prodMk (j.snd.fst.sub (.const j.snd.fst.val))).const_smul
        (bounded_near (x := W⁻¹) (hn.tendsto.inv₀ hpos.ne'))).mono
        (.of_ev_eq (.of_forall (one_mul _)))
    have v := hf.jet (L*q.1) (L*q.2.1)
    have jv := ja.comp_left (v.congr_point (.of_forall (by intro; simp [a]; rfl)))
    have hp : W^m ≲[b] 1 := bounded_near
      (hn.tendsto.rpow_const (Or.inl hpos.ne'))
    have hwpos := hn.ev (lt_mem_nhds hpos)
    have g : waveSize (L*q.1) (L*q.2.1)^m ≲[b] L^m := by
      suffices hh : waveSize (L*q.1) (L*q.2.1)^m ≲[b] L^m * 1 by simpa using hh
      refine .trans (.of_ev_eq ?_) (.mul .rfl hp)
      filter_upwards [hw, hwpos, hL] with _ hw hp h
      rw [hw, Real.mul_rpow (zero_le_one.trans h) hp.le]
    refine (jv.mono (.mul .rfl g)).congr ?_
    · filter_upwards [hw, hwpos] with _ hw hp
      refine Eventually.of_forall fun y => ?_
      dsimp [rescale, a]
      rw [hw]
      congr 1 <;> field_simp <;> ring

end Template

end

/-!
## Spectral interpolation

The first-order Casimir difference separates the possible helicities at
fixed right degree. We construct selectors via Lagrange factors **inside
the principal calculus**. Each selection carries along the scalar profile
itself; crucially that profile is supported away from the temporal axis in
phase space, so a factor of inverse spatial frequency really does save
order one.
-/

section

/-! ### Smooth choice of interpolation nodes -/

def clip (x : ℝ) :=
  let a := Real.smoothTransition (4*x) * Real.smoothTransition (5-x)
  a*x + (1-a)

theorem clip_bound (x) : 0 < clip x ∧ clip x ≤ 5 := by
  rcases le_or_gt x 0 with h|h
  · norm_num [clip, Real.smoothTransition.zero_of_nonpos (show 4*x ≤ 0 by linarith)]
  rcases le_or_gt 5 x with h'|h'
  · norm_num [clip, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h')]
  suffices ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 0 < a*x + (1-a) ∧ a*x + (1-a) ≤ 5 from
    this _ (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      ((mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _))
  intro a ha hb
  rcases hb.eq_or_lt with rfl|hlt
  · simp [h, h'.le]
  constructor
  · exact add_pos_of_nonneg_of_pos (by positivity) (by linarith)
  · nlinarith

theorem clip_id {x} (ha : 1/4 ≤ x) (hb : x ≤ 4) : clip x = x := by
  simp [clip, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*x by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 5-x by linarith)]

theorem cd_clip : ContDiff ℝ ∞ clip := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h' := (h.comp (show ContDiff ℝ ∞ (fun x : ℝ => 4*x) from by fun_prop)).mul
    (h.comp (show ContDiff ℝ ∞ (fun x : ℝ => 5-x) from by fun_prop))
  exact (h'.mul contDiff_id).add (contDiff_const.sub h')

/-- At an allowed shift, wave frequency divided by spatial frequency,
expressed in terms of inverse spatial frequency. The extension ensures
all five Casimir nodes are always distinct (including for fictitious shifts):
adjacent gaps are clipped positive. -/
def ratio (d : ShiftIx) (x : ℝ) :=
  if |d.1| = 2 then
    (clip (1 + dval d*x/2) + clip (1+3*(dval d*x)/2)) / 2
  else clip (1+dval d*x)

theorem ratio_bound (d x) : 0 < ratio d x ∧ ratio d x ≤ 5 := by
  unfold ratio
  split
  · have h := clip_bound (1+dval d*x/2)
    have h' := clip_bound (1+3*(dval d*x)/2)
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · exact clip_bound _

theorem cd_ratio (d) : ContDiff ℝ ∞ (ratio d) := by
  by_cases h : |d.1| = 2
  · unfold ratio
    simp only [h, ↓reduceIte]
    exact ((cd_clip.comp (by fun_prop)).add (cd_clip.comp (by fun_prop))).div_const 2
  · unfold ratio
    simp only [ite_eq_right h]
    exact cd_clip.comp (by fun_prop)

theorem ratio_eq (d) {x} (ha : -(1/2) ≤ dval d*x) (hb : dval d*x ≤ 2) :
    ratio d x = 1+dval d*x := by
  unfold ratio
  split
  · rw [clip_id, clip_id] <;> linarith
  · exact clip_id (by linarith) (by linarith)

theorem ratio_zero (d) : ratio d 0 = 1 := by rw [ratio_eq] <;> norm_num

def node (d : ShiftIx) (x : ℝ) := dval d * ratio d x

theorem node_lt {d j : ShiftIx} (h : d.1 < j.1) (x : ℝ) : node d x < node j x := by
  let f (k : ℤ) := if hk : k ∈ Set.Icc (-2 : ℤ) 2 then node ⟨k, hk⟩ x else 0
  suffices StrictMonoOn f (Set.Icc (-2 : ℤ) 2) by
    simpa only [f, dite_eq_left d.2, dite_eq_left j.2] using this d.2 j.2 h
  apply strictMonoOn_of_lt_succ (by exact Set.ordConnected_Icc)
  intro k _ hk hl
  have eq : f (Order.succ k) - f k = clip (1 + (2*k+1:ℝ)*x) := by
    simp only [f, dite_eq_left hk, dite_eq_left hl]
    have hlo := hk.1
    have hup : k ≤ 1 := by have : k+1 ≤ 2 := hl.2; omega
    interval_cases k <;> norm_num [node, ratio, dval] <;> ring_nf
  exact sub_pos.mp (eq.symm ▸ (clip_bound _).1)

def sep (d j : ShiftIx) (x : ℝ) := (node d x - node j x)⁻¹

theorem node_ne {d j} (h : d ≠ j) (x) : node d x - node j x ≠ 0 :=
  sub_ne_zero.mpr ((lt_or_gt_of_ne (fun e => h (Subtype.ext e))).elim
    (fun h => (node_lt h x).ne) fun h => (node_lt h x).ne')

theorem cd_node (d) : ContDiff ℝ ∞ (node d) := contDiff_const.mul (cd_ratio d)

theorem cd_sep (d j) : ContDiff ℝ ∞ (sep d j) := by
  by_cases h : d = j
  · subst j
    unfold sep
    simp only [sub_self]
    exact contDiff_const
  · exact ((cd_node d).sub (cd_node j)).inv (node_ne h)

def radius (m : ℕ) : ℝ := m+1

def chargeVal (m k : ℕ) : ℂ := (((k : ℂ) + 1) ^ 2 - ((m : ℂ) + 1) ^ 2) / 4

def labelEq (d : ShiftIx) (m k : ℕ) : Prop := k = (m : ℤ) + 2*d.1

instance (d m k) : Decidable (labelEq d m k) := by unfold labelEq; infer_instance

variable {d j : ShiftIx} {m k : ℕ}

theorem radius_one (m) : 1 ≤ radius m := by unfold radius; simp

theorem radius_pos (m) : 0 < radius m := one_pos.trans_le (radius_one m)

theorem exists_shift (h : degreeOK m k) : ∃ d, labelEq d m k := by
  unfold degreeOK at h
  exact ⟨⟨((k:ℤ)-m)/2, by constructor <;> omega⟩, by unfold labelEq; dsimp; omega⟩

theorem labelEq.uniq (h : labelEq d m k) (h' : labelEq j m k) : d = j := by
  apply Subtype.ext
  unfold labelEq at *
  omega

theorem labelEq.radius_add (h : labelEq d m k) :
    (waveFreq m k : ℝ) = radius m + dval d := by
  unfold radius dval
  exact_mod_cast (show (waveFreq m k : ℤ) = m+1+d.1 by
    unfold waveFreq
    unfold labelEq at h
    omega)

theorem labelEq.wave (h : labelEq d m k) :
    radius m * ratio d (radius m)⁻¹ = waveFreq m k := by
  have hr := radius_pos m
  have he : (k : ℝ) = m + 2*dval d := by unfold dval; unfold labelEq at h; exact_mod_cast h
  rw [h.radius_add, ratio_eq]
  · field_simp
  · rw [← div_eq_mul_inv, le_div_iff₀ hr, radius]
    linarith [show (0:ℝ) ≤ k by positivity]
  · rw [← div_eq_mul_inv, div_le_iff₀ hr]
    have hd : dval d ≤ 2 := by unfold dval; exact_mod_cast d.2.2
    linarith [radius_one m]

def poly (d : ShiftIx) (l : List ShiftIx) (m k : ℕ) : ℂ :=
  (l.map fun j =>
    1 + sep d j (radius m)⁻¹ *
      (chargeVal m k * ((radius m)⁻¹:ℝ) - node d (radius m)⁻¹)).prod

theorem labelEq.val (h : labelEq d m k) :
    chargeVal m k * ((radius m)⁻¹:ℝ) = node d (radius m)⁻¹ := by
  have he : (k : ℂ) = m + 2*dval d := by unfold dval; unfold labelEq at h; exact_mod_cast h
  rw [Complex.ofReal_inv, ← div_eq_mul_inv, div_eq_iff
    (Complex.ofReal_ne_zero.mpr (radius_pos _).ne')]
  rw [← Complex.ofReal_mul, node, mul_right_comm, mul_assoc, h.wave, h.radius_add,
    radius, chargeVal, he]
  push_cast
  ring

theorem selects (d) (h : degreeOK m k) :
    poly d allShifts m k = if labelEq d m k then 1 else 0 := by
  unfold poly
  split
  next hd => simp only [hd.val, sub_self, mul_zero, add_zero]; simp
  next hn =>
    obtain ⟨j, hj⟩ := exists_shift h
    have ne : d ≠ j := by rintro rfl; contradiction
    refine List.prod_eq_zero (List.mem_map.mpr ⟨j, by simp [allShifts], ?_⟩)
    rw [hj.val, sep, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    rw [← neg_sub (node d _) (node j _), mul_neg, inv_mul_cancel₀ (node_ne ne _)]
    simp

/-! ### Lagrange factors in the symbol calculus -/

local notation "X" => COp WaveIx WaveIx
local notation "M" => Matrix WaveIx WaveIx ℂ

def polSpec (d : ShiftIx) (l : List ShiftIx) (g : Shape) (t : ℝ) (m k : ℕ) : ℂ :=
  Template.total g t (radius m) * poly d l m k

def polSym (d : ShiftIx) (l : List ShiftIx) (g : Shape) (p : V 4) : M :=
  Template.lead g (-p 0) (rad (space p)) • factors d l (space p)

def low (d j : ShiftIx) (g : Shape) : Shape := fun t r x =>
  (1-sep d j x * node d x) • g t r x

def high (d j : ShiftIx) (g : Shape) : Shape := fun t r x =>
  sep d j x • r⁻¹ • g t r x

theorem spec_rec (d j l g t m k) :
    polSpec d (j::l) g t m k =
    polSpec d l (low d j g) t m k + chargeVal m k * polSpec d l (high d j g) t m k := by
  simp only [polSpec, poly, Template.total, List.map_cons, List.prod_cons, low, high, Complex.real_smul]
  push_cast
  ring

theorem sym_rec (d j l g p) :
    polSym d (j::l) g p =
    polSym d l (low d j g) p + cas (space p) * polSym d l (high d j g) p := by
  simp only [polSym, factors, List.map_cons, List.prod_cons, scaled,
    add_mul, smul_mul_assoc, one_mul, sub_mul, mul_smul_comm]
  simp only [Template.lead, low, high, sep, node, ratio_zero, mul_one, Complex.real_smul]
  push_cast
  module

variable [HPeriod] [BaseAPI] [RoughAPI] [SymbolAPI] {b : Budget}

theorem principal_matrix (a : M) :
    Principal b 1 0 (MatOp.mmul (fun _ => a)) (fun _ _ => a) := by
  simp only [← matrixOp_const]
  exact (Coeff.const (.const _)).principal_matrixOp

variable [CasimirAPI]

theorem principal_charge :
    Principal b 1 1 (cjoint (fun _ _ => chargeVal)) (fun _ p => cas (space p)) := by
  let T (i : Fin 3) : X := MatOp.mmul fun _ => waveCross i
  have hi (i : Fin 3) :
      Principal b 1 1 (T i ⊚ (frameOp i.succ - T i))
        (fun _ p => (Complex.I * space p i) • waveCross i) := by
    have hi := principal_matrix (b := b) (waveCross i)
    have hj : Principal b 1 1 (T i) 0 := Smooth.principal_zero (by simpa using hi.smooth)
    simpa only [mul_one, zero_add, Pi.sub_apply, Pi.zero_apply, sub_zero, mul_smul_comm]
      using! hi.mul ((principal_frameOp _ i.succ).sub hj)
  have hs := Principal.sum
    (T := fun i => T i ⊚ (frameOp i.succ - T i))
    (a := fun i _ p => (Complex.I * space p i) • waveCross i)
    (s := Finset.univ) (fun i _ => hi i)
  refine hs.congr (.of_forall cjoint_casimir.symm) (.of_forall fun q p _ => ?_)
  simp only [Finset.sum_apply, cas]

variable [BealsAPI] [SymbolDivision] [JointAPI]
variable {A : Hy ℝ} {n : ℝ} {g : Hy Shape}

theorem interpolation (d l) (h : Template b A n g) :
    Principal b A n (cjoint (fun _ i => polSpec d l g (tau i)))
      (fun _ p => polSym d l g p) := by
  induction l generalizing g n with
  | nil =>
    unfold polSpec
    simp only [poly, List.map_nil, List.prod_nil, mul_one,
      polSym, factors]
    -- Reduced operator is right-degree diagonal.
    refine h.principal.congr ?_ (.of_forall fun _ _ _ => rfl)
    exact .of_forall (cjoint_right (fun _ i m => Template.total g (tau i) (radius m))).symm
  | cons j l ih =>
    have hl : Template b A n (low d j g) :=
      h.weightBy (contDiff_const.sub ((cd_sep d j).mul (cd_node d)))
    have hu : Template b A (n-1) (high d j g) := h.lower.weightBy (cd_sep d j)
    have hv := principal_charge.mul (ih hu)
    simp only [one_mul, add_sub_cancel] at hv
    refine ((ih hl).add hv).congr ?_ ?_
    · refine .of_forall ?_
      intro
      rw [cjoint_mul, cjoint_add]
      exact cjoint_congr fun s i m k _ => (spec_rec ..).symm
    · exact .of_forall fun q p _ => (sym_rec ..).symm

/-- A single helicity label, now with spectral evaluation at the
**wave** frequency instead of spatial frequency. -/
theorem selected (d) (h : Template b A n g) :
    Principal b A n
      (cjoint (fun _ i m k => if labelEq d m k
        then Template.total g (tau i) (waveFreq m k) else 0))
      (fun _ p => Template.lead g (-p 0) (rad (space p)) • selector d (space p)) := by
  have hd := h.shift (cd_ratio d) (ratio_bound d)
  apply (interpolation d allShifts hd).congr
  · refine .of_forall (cjoint_congr fun _ i m k h => ?_)
    rw [polSpec, selects d h]
    split
    next hl =>
      simp only [Template.total, mul_one]
      rw [← hl.wave, mul_inv, div_eq_mul_inv]
    next => rw [mul_zero]
  · exact .of_forall fun q p _ => by simp [polSym, Template.lead, selector, ratio_zero]

end

/-!
## Wave multipliers and SpectralAPI

Assemble the signed multipliers from individual label selectors.
Also spectral switches of lanes on the temporal cone.
-/

section

variable {b : Budget} {A : Hy ℝ} {n : ℝ}
  {f : Hy (Sense → ℝ → ℕ → ℂ)} {g : Hy (Sense → ℝ → ℝ → ℂ)}

theorem mat_sum (g p) :
    (∑ s, g s (-p 0) (rad (space p)) • senseMat s) = waveMat g p := by
  ext i j
  by_cases h : i = j <;>
    simp [senseMat, senseDiag, Matrix.sum_apply, waveMat, h, rad]

/-- Instantiate a wave multiplier problem with templates. -/
def Recipe (b : Budget) (A : Hy ℝ) (n : ℝ) (f : Hy (Sense → ℝ → ℕ → ℂ))
    (g : Hy (Sense → ℝ → ℝ → ℂ)) : Prop :=
  ∀ s, ∃ u : Hy Shape, Template b A n u ∧
    Ev ((∀ t (k : ℕ), 1 ≤ k → Template.total u t k = f s t k) ∧ Template.lead u = g s)

theorem Recipe.axis (h : Recipe b A n f g) : Ev (∀ p, space p = 0 → waveMat g p = 0) := by
  have hz : Ev (∀ s t, g s t 0 = 0) := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨u, hu, he⟩ := h s
    filter_upwards [hu.axis, he] with _ h he
    intro t
    rw [← he.2]
    exact h t 0
  exact hz.mono fun hz p hp => by rw [← mat_sum, hp]; simp [rad, hz]

section

variable [HPeriod] [BaseAPI] [RoughAPI] [SymbolAPI] [JointAPI]

theorem principal_sense (s : Sense) :
    Principal b 1 0 (cjoint (fun w _ _ _ => if w = s then 1 else 0)) (fun _ _ => senseMat s) := by
  refine (principal_matrix _).congr (.of_forall ?_) (.of_forall fun _ _ _ => rfl)
  intro
  rw [cjoint_right (fun w _ _ => if w = s then 1 else 0)]
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [MatOp.mmul_get, MatOp.diag_get]
  classical
  by_cases he : i = j <;> simp [senseMat, senseDiag, unit_apply, he]

variable [CasimirAPI] [BealsAPI] [SymbolDivision]

theorem Recipe.one (h : Recipe b A n f g) (d) :
    Principal b A n
      (cjoint (fun s i m k => if labelEq d m k then f s (tau i) (waveFreq m k) else 0))
      (fun _ p => selector d (space p) * waveMat g p) := by
  let T : Hy (Sense → COp WaveIx WaveIx) := fun s =>
    cjoint (fun w i m k => if w = s then
      if labelEq d m k then f s (tau i) (waveFreq m k) else 0
      else 0)
  let a : Hy (Sense → FSym WaveIx WaveIx) := fun s _ p =>
    selector d (space p) * (g s (-p 0) (rad (space p)) • senseMat s)
  have perSense (s : Sense) : Principal b A n (T s) (a s) := by
    obtain ⟨u, hu, he⟩ := h s
    have v := (selected d hu).mul (principal_sense s)
    simp only [mul_one, add_zero, cjoint_mul] at v
    refine v.congr (he.mono fun he => cjoint_congr fun w i m k _ => ?_)
      (he.mono fun he q p _ => by simp only [a, he.2, smul_mul_assoc, mul_smul_comm])
    by_cases h : w = s <;> simp [h, he.1 _ _ (one_le_waveFreq m k)]
  apply (Principal.sum (s := Finset.univ) (T := T) (a := a) (fun s _ => perSense s)).congr
  · exact .of_forall (by intro; unfold T; rw [cjoint_sum]; simp)
  · exact .of_forall fun q p _ => by simp [a, Finset.sum_apply, ← mat_sum, Finset.mul_sum]

theorem Recipe.hel (h : Recipe b A n f g) (s : Sense) :
    Principal b A n (helOp s ⊚ csp (fun w i => f w (tau i)))
      (fun _ p => helMat s (space p) * waveMat g p) := by
  apply (h.one (tip s)).congr
  · refine .of_forall ?_
    intro
    rw [helOp_eq, csp_eq, cjoint_mul]
    refine cjoint_congr fun w i m k _ => ?_
    have e : labelEq (tip s) m k ↔ _ :=
      show labelEq (tip s) m k ↔
          ((s = .pos ∧ m+4 = k) ∨ (s = .neg ∧ k+4 = m)) by
        cases s <;> simp [labelEq, tip] <;> omega
    simp [e]
  · filter_upwards [h.axis] with _ he
    intro q p _
    by_cases hx : space p = 0
    · simp only [he p hx, mul_zero]
    · rw [tip_selector hx]

theorem Recipe.waveCal (h : Recipe b A n f g) : WaveCal b A n f g where
  hel := h.hel
  tt := by
    apply ((h.hel .pos).add (h.hel .neg)).congr
    · refine .of_forall ?_
      intro
      rw [← MatOp.add_mul]
      congr 1
      rw [helOp_eq, helOp_eq, cjoint_add, projectTT_eq]
      refine cjoint_congr fun _ _ m k _ => ?_
      simp
      split_ifs <;> first | omega | simp
    · exact .of_forall fun q p _ => by simp [ttMat, add_mul]
  main := by
    apply (Principal.sum (s := Finset.univ)
      (T := fun d => cjoint (fun s i m k =>
        if labelEq d m k then f s (tau i) (waveFreq m k) else 0))
      (a := fun d _ p => selector d (space p) * waveMat g p)
      (fun d _ => h.one d)).congr
    · refine .of_forall ?_
      intro
      rw [csp_eq, cjoint_sum]
      refine cjoint_congr fun s i m k h => ?_
      obtain ⟨d, hd⟩ := exists_shift h
      have e (j) : labelEq j m k ↔ j = d := ⟨fun hj => hj.uniq hd, fun h => h.symm ▸ hd⟩
      simp [e]
    · filter_upwards [h.axis] with _ he
      intro q p _
      simp only [Finset.sum_apply, ← Finset.sum_mul]
      by_cases hx : space p = 0
      · rw [he p hx, mul_zero]
      · rw [sum_selector hx, one_mul]

end

/-! ### Lane switches -/

section

variable [HPeriod] {I J : Type}

theorem cutShift (C : ℝ) : Shift b 1 0 .T .F (lapOp (I := I) (timeLap C)) := by
  obtain ⟨R, hR⟩ := timeLap_supp C
  constructor
  intro s
  refine RMB.diag fun p => ?_
  rw [add_zero]
  by_cases h : Ev (timeLap C (tau p.1.1) (slam p.1.2 ^ 2) = 0)
  · exact .trans (.of_ev_eq (h.mono fun h => by simp [h])) .zero
  have hs : lam p.1 ≐[b] tlam p.1.1 := by
    refine ⟨b.of_bound ⟨max R 1, by positivity, ?_⟩,
      .of_le (.of_forall (tlam_pos _).le) (.of_forall (tlam_le_lam _))⟩
    filter_upwards [ev_not.mpr h] with _ h
    rw [abs_of_pos (lam_pos _), abs_of_pos (tlam_pos _)]
    exact (hR p.1 h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (tlam_pos _).le)
  have hu := (hs.rpow (powers _) (.const s) (.of_forall (lam_pos _))
    (.of_forall (tlam_pos _))).1
  have hv := (Lap.val (timeLap_symbol C) (tau p.1.1) (slam p.1.2 ^ 2)).mono (Budget.base_le b)
  simp only [Real.rpow_zero, mul_one] at hv
  simp only [Lane.wt, full_apply, temp_apply]
  exact (hu.mul hv).trans (.of_ev_eq (.of_forall (mul_comm _ _)))

variable [Fintype I] [Fintype J] [RoughAPI] [RadialAPI]

theorem source {X : Hy (COp I J)} {j} (h : Rough b A n .F j X)
    (hs : ∃ C : ℝ, Ev (∀ q p, X.get q p ≠ 0 → lam p.1 ≤ C * tlam p.1.1)) :
    Rough b A n .T j X := by
  classical
  obtain ⟨C, hC⟩ := hs
  have op := RadialAPI.principal_lapOp (I := I) (timeLap_symbol C)
  refine h.of_full_source_cut (op.smooth.rough.mono_budget (Budget.base_le b)) (cutShift C) ?_
  filter_upwards [hC] with _ hC
  ext q p
  rw [lapOp, MatOp.mul_diag_get]
  by_cases hz : X.get q p = 0
  · simp [hz]
  · rw [timeLap_eq_one (hC _ _ hz), mul_one]

theorem target {X : Hy (COp I J)} {i} (h : Rough b A n i .F X)
    (hs : ∃ C : ℝ, Ev (∀ q p, X.get q p ≠ 0 → lam q.1 ≤ C * tlam q.1.1)) :
    Rough b A n i .T X := by
  obtain ⟨C, hC⟩ := hs
  have g := source h.dag ⟨C, hC.mono fun h q p hn => h p q (fun he => hn (by simp [MatOp.dag_get, he]))⟩
  simpa only [MatOp.dag_dag] using g.dag

end

theorem recipeHom (n : ℝ) (u : Hy (Sense → ℝ × ℝ → ℂ))
    (hu : ∀ s p q, Near (𝓝 p) q → AllJetAt b A (u s) q)
    (hs : ∃ C : ℝ, Ev (∀ s y x, C < |y| → u s (y, x) = 0)) :
    Recipe b A n (fun s t k => (k : ℝ)^n • u s (t/k, (k:ℝ)⁻¹))
      (waveHom n (fun s y => u s (y, 0))) := by
  obtain ⟨C, h⟩ := hs
  intro s
  refine ⟨_, Template.of_hom n (hu s) ⟨C, h.mono fun h => h s⟩, .of_forall ?_⟩
  intro
  refine ⟨fun t k hk => ?_, rfl⟩
  rw [Template.total, Template.hom, ite_eq_left (show (0 : ℝ) < k by exact_mod_cast hk)]

theorem spectral_api [BaseAPI] [RoughAPI] [SymbolAPI] [BealsAPI] [SymbolDivision]
    [RadialAPI] [JointAPI] [CasimirAPI] : SpectralAPI where
  principal_lapOp := RadialAPI.principal_lapOp
  coherent_lapOp := RadialAPI.coherent_lapOp
  principal_lam := by
    intro _ I _ _ f hf hconst m d hd
    obtain ⟨y, R, h⟩ := hconst
    have g := principal_lam_profile (I := I) (f := fun v => f v.1)
      m 0 (hf.comp contDiff_fst)
      ⟨R, fun v w hv hw _ => (h v hv).trans (h w hw).symm⟩
      (by simp) (by simp) hd
    simpa only [neg_zero, Real.rpow_zero, add_zero, lamProfile] using g
  waveCal_of_symbol hf := Recipe.waveCal fun s => ⟨_, Template.of_wave (hf s),
    .of_forall ⟨fun _ _ _ => rfl, rfl⟩⟩
  waveCal_of_hom := by
    intro _ _ _ m g h hs
    obtain ⟨C, hs⟩ := hs
    exact (recipeHom m (fun s p => g s p.1)
      (fun s _ q hq => (near_id hq).fst.comp_left (h s q.1))
      ⟨C, hs.mono fun hs s y _ => hs s y⟩).waveCal
  waveCal_fixed := by
    intro _ m g h hs
    obtain ⟨C, hs⟩ := hs
    exact (recipeHom (b := .base) m (fun s p => g s p.1 p.2)
      (fun s _ _ hq => .of_near (h s).contDiffAt hq) ⟨C, .of_forall hs⟩).waveCal
  coherent_cjoint f h :=
    ⟨fun t => jointDegree (fun s => f s t),
      continuous_jointDegree _ (fun s m k _ => h s m k), cjoint_def _⟩
  of_full_source := source
  of_full_target := target
  helMat_mul s t := fun h => hel_mul s t h
  helMat_herm := hel_herm
  helMat_comm := hel_comm
  helMat_trace s t := fun h => hel_trace s t h
  helMat_smul := hel_smul
  contDiffAt_helMat s := fun h => cd_hel s h
  ttMat_mul h := by simp [ttMat, add_mul, mul_add, hel_mul _ _ h]
  ttMat_herm ξ := by simp [ttMat, hel_herm]
  ttMat_comm ξ f := by simp [ttMat, add_mul, mul_add, hel_comm]
  ttMat_trace s {_} h := by simp [ttMat, add_mul, hel_trace _ _ h]; norm_num
  ttMat_smul ξ {_} h := by simp [ttMat, hel_smul _ _ h]
  contDiffAt_ttMat h := (cd_hel _ h).add (cd_hel _ h)

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Spectral.spectral_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Spectral
