module

public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
import OAI.Analysis.AsymptoticField.ElemReg


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Keel

variable {r s : 𝓡 → AsymptoticVector3} {z : 𝓒} {t d : 𝓡} {A : ℝ}

/-- Continuation of the regularized quadratic form. -/
def q (r : 𝓡 → AsymptoticVector3) (d : 𝓡) (z : 𝓒) : 𝓒 :=
  rarc (fun t => r t ⬝ᵥ r t) z + (d : 𝓒) ^ 2

theorem hol_q (h : Fare r A) (d) : Hol (q r d) disk :=
  (h.dot h).hol.add (.const _ _) isOpen_disk

theorem q_real (h : Fare r A) (d : 𝓡) (ht : t ∈ slit) :
    q r d t = ((r t ⬝ᵥ r t + d ^ 2 : 𝓡) : 𝓒) := by
  rw [q, (h.dot h).rarc_real ht, map_add, map_pow]

private theorem q_eq (h : Fare r A) (d : 𝓡) (hz : z ∈ disk) :
    q r d z = (∑ i, (rarc (fun t => r t i) z) ^ 2) + (d : 𝓒) ^ 2 := by
  unfold q
  congr 1
  have e := Hol.sum isOpen_disk
    (fun i => (h.apply i).hol.pow isOpen_disk 2) Finset.univ
  refine e.rarc_eq ?_ hz
  intro t ht
  rw [dotProduct, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [(h.apply i).rarc_real ht, map_mul, sq])

theorem norm_q (h : Keel r) (d) (hz : z ∈ disk) :
    ‖q r d z‖ = max ‖r 0‖ ‖d‖ ^ 2 := by
  rw [q_eq h.fare d hz, h.clear _ hz]

private theorem of_q (hf : Fare r ‖r 0‖)
    (h : ∀ d, ∀ z ∈ disk, ‖q r d z‖ = max ‖r 0‖ ‖d‖ ^ 2) :
    Keel r :=
  ⟨hf, fun z hz d => by rw [← q_eq hf d hz, h d z hz]⟩

theorem norm_eq (h : Keel r) (ht : t ∈ slit) : ‖r t‖ = ‖r 0‖ := by
  have w := h.norm_q 0 (ofReal_mem_disk.mpr ht)
  rw [q_real h.fare 0 ht, norm_algebraMap, Plummer.quad_norm] at w
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [norm_nonneg] using w

theorem const (v : AsymptoticVector3) : Keel (fun _ => v) := by
  apply of_q (.const _ _)
  intro d z hz
  have e := (Hol.const ((v ⬝ᵥ v : 𝓡) : 𝓒) disk).rarc_eq
    (f := fun _ => v ⬝ᵥ v) (fun _ _ => rfl) hz
  rw [q, e, ← map_pow, ← map_add, norm_algebraMap, norm_one, mul_one, Plummer.quad_norm]

theorem congr (h : Keel r) (he : EqOn s r slit) : Keel s := by
  have e := he zero_mem_slit
  have k := h.fare.congr he
  refine of_q (by rwa [e]) ?_
  intro d z hz
  have w : q s d z = q r d z :=
    (hol_q k d).unique_disk (hol_q h.fare d)
      (fun t ht => by rw [q_real k d ht, q_real h.fare d ht, he ht]) hz
  rw [w, h.norm_q d hz, e]

/-- Stable under a perturbation priced strictly below the separation. -/
theorem perturb (h : Keel r) (hs : Fare (fun t => s t - r t) A) (hlt : A < ‖r 0‖) :
    Keel s := by
  have e := um_eq_of_near ((hs.bound zero_mem_slit).trans_lt hlt)
  have fs : Fare s ‖r 0‖ := ((hs.mono hlt.le).add_same h.fare).congr
    (fun t _ => (sub_add_cancel (s t) (r t)).symm)
  refine of_q (by rwa [e]) ?_
  intro d z hz
  rw [e]
  have a := hs.dot (fs.add_same h.fare)
  have b := ((hol_q fs d).sub (hol_q h.fare d) isOpen_disk).rarc_eq
    (f := fun t => (s t - r t) ⬝ᵥ (s t + r t))
    (fun t ht => by
      rw [q_real fs d ht, q_real h.fare d ht, ← map_sub, sub_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_comm (s t) (r t)]
      congr 1
      abel) hz
  have w := a.norm_rarc hz
  rw [b] at w
  apply um_eq (h.norm_q d hz)
  exact (w.trans_lt (mul_lt_mul_of_pos_right hlt (hs.nonneg.trans_lt hlt))).trans_le
    (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _)

/-- Relative form, allowing the degenerate case of no separation. -/
theorem perturb_rel (h : Keel r) {ρ : ℝ} (hs : Fare (fun t => s t - r t) (ρ * ‖r 0‖))
    (hlt : ρ < 1) : Keel s := by
  rcases (norm_nonneg (r 0)).eq_or_lt with e | e
  · rw [← e, mul_zero] at hs
    exact h.congr (fun t ht => sub_eq_zero.mp (norm_le_zero_iff.mp (hs.bound ht)))
  · exact h.perturb hs ((mul_lt_mul_of_pos_right hlt e).trans_eq (one_mul _))

/-! ## Sector criterion

On an affine path `p + t • v`, factor `q` as
`(a + z w) (a + z w*)` where `a = sqrt(p ⋅ p + d²)`.
Use the hypothesis on `v` (see `affine`) to show
that both factors have the full norm on the disk.
-/

private theorem sector_factor {a : 𝓡} (ha : 0 ≤ a)
    {w : 𝓒} (h : ∀ c : ℝ, 1 < c → cabs w ≤ fixed c * a) (hz : z ∈ disk) :
    ‖(a : 𝓒) + z * w‖ = ‖a‖ := by
  obtain ⟨q, qz⟩ := mem_slit_rat.mp hz
  let r : ℝ := q
  obtain ⟨rp, r1⟩ : 0 < r ∧ r < 1 := q.property
  obtain ⟨c, c1, ch⟩ := exists_between (show 1 < 1 / r from (lt_div_iff₀ rp).mpr (by simpa))
  have q1 : r * c < 1 := (mul_comm _ _).trans_lt ((lt_div_iff₀ rp).mp ch)
  have m : cabs (z * w) ≤ fixed (r * c) * a := by
    rw [fixed_mul, mul_assoc, cabs_mul]
    exact mul_le_mul ((le_abs_self _).trans qz.le) (h _ c1) (cabs_nonneg _)
      (fixed_pos_iff.mpr rp).le
  have q0 : 0 < r * c := mul_pos rp (zero_lt_one.trans c1)
  apply le_antisymm
  · refine um_add (by simp) ?_
    simpa [norm_mul, norm_fixed q0.ne'] using norm_mono_cmag m
  · have g := cabs_sub_le ((a : 𝓒) + z * w) (z * w)
    rw [add_sub_cancel_right, cabs_of_nonneg ha] at g
    have lo : fixed (1 - r * c) * a ≤ cabs ((a : 𝓒) + z * w) := by
      rw [fixed_sub, fixed_one, sub_mul, one_mul]
      exact sub_le_iff_le_add.mpr (g.trans (add_le_add le_rfl m))
    have q := sub_pos.mpr q1
    have qp := fixed_pos_iff.mpr q
    simpa [norm_mul, norm_fixed q.ne'] using norm_mono (mul_nonneg qp.le ha) lo

private theorem factor_aux {a b c : 𝓡} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |c| ≤ a * b) :
    ∃ w : 𝓒, cabs w = b ∧ cre w * a = c := by
  rcases ha.eq_or_lt with e | ea
  · rw [← e, zero_mul, abs_nonpos_iff] at h
    exact ⟨b, cabs_of_nonneg hb, by rw [← e, mul_zero, h]⟩
  have t : (c / a) ^ 2 ≤ b ^ 2 := by
    rw [sq_le_sq, abs_div, abs_of_pos ea, abs_of_nonneg hb, div_le_iff₀ ea]
    exact h.trans_eq (mul_comm ..)
  let s := csqrt (b ^ 2 - (c / a) ^ 2)
  let w : 𝓒 := ((c / a : 𝓡) : 𝓒) + s * cI
  have r : cre w = c / a := by simp only [w, map_add, cre_mul, cre_ofReal]; simp
  have i : cim w = s := by simp only [w, map_add, cim_mul, cim_ofReal]; simp
  refine ⟨w, (sq_eq_sq₀ (cabs_nonneg _) hb).mp ?_, ?_⟩
  · rw [cabs_sq, r, i, sq_csqrt (sub_nonneg.mpr t), add_sub_cancel]
  · rw [r, div_mul_cancel₀ _ ea.ne']

private theorem factor_id (p v : AsymptoticVector3) (d a : 𝓡) (w : 𝓒)
    (hf : Fare (fun t => p + t • v) A)
    (ha : a ^ 2 = p ⬝ᵥ p + d ^ 2) (hw : cabs w = clen v) (hc : cre w * a = p ⬝ᵥ v)
    (hz : z ∈ disk) :
    q (fun t => p + t • v) d z = ((a : 𝓒) + z * w) * ((a : 𝓒) + z * star w) := by
  refine (hol_q hf d).unique_disk ((Hol.affine _ _ _).mul (.affine _ _ _) isOpen_disk) ?_ hz
  intro t ht
  rw [q_real hf d ht]
  have e : (p + t • v) ⬝ᵥ (p + t • v) + d ^ 2 =
      a ^ 2 + t * (cre w * a + cre w * a) + t ^ 2 * cabs w ^ 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_comm v p, ha, hc, hw, sq_clen]
    simp only [smul_eq_mul]
    ring
  rw [e, ← add_mul, map_add, map_add, map_pow, map_mul, map_mul, map_add,
    ← two_mul, two_cre, map_mul, map_pow, map_pow, ← mul_star_eq_cabs_sq]
  ring

/-- Exact chord sector: the velocity length may be as large as
the base length (comparison up to a ratio of `1 + infinitesimal`). -/
theorem affine {p v : AsymptoticVector3} (h : ∀ c : ℝ, 1 < c → clen v ≤ fixed c * clen p) :
    Keel (fun t => p + t • v) := by
  have f : Fare (fun t => p + t • v) ‖p‖ := by
    refine (LineExtensionBound.const _ p).add_same
      ((LineExtensionBound.fare_id.smul (.const _ v)).mono ?_)
    simpa [norm_mul, norm_fixed (show (2 : ℝ) ≠ 0 from two_ne_zero)] using
      norm_mono (clen_nonneg _) (h 2 one_lt_two)
  refine of_q (by simpa) ?_
  intro d z hz
  let a := csqrt (p ⬝ᵥ p + d ^ 2)
  have ha : a ^ 2 = p ⬝ᵥ p + d ^ 2 := sq_csqrt (by rw [← sq_clen]; positivity)
  have an : 0 ≤ a := csqrt_nonneg _
  have le : clen p ≤ a := by
    apply le_of_sq_le_sq _ an
    rw [ha, sq_clen]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have cs := (abs_dot_le_clen p v).trans (mul_le_mul_of_nonneg_right le (clen_nonneg _))
  obtain ⟨w, hw, hc⟩ := factor_aux an (clen_nonneg _) cs
  have hw' : ∀ c : ℝ, 1 < c → cabs w ≤ fixed c * a := by
    intro c h1
    rw [hw]
    exact (h c h1).trans
      (mul_le_mul_of_nonneg_left le (fixed_pos_iff.mpr (zero_lt_one.trans h1)).le)
  rw [factor_id p v d a w f ha hw hc hz, norm_mul,
    sector_factor an hw' hz, sector_factor an (w := star w) (by rw [cabs_star]; exact hw') hz,
    ← sq, ← norm_pow, ha, Plummer.quad_norm, zero_smul, add_zero]

/-! ## The root -/

/-- Square root off the non-positive axis, via the half-angle direction. -/
private def root (z : 𝓒) : 𝓒 :=
  csqrt (cabs z) * ((z + cabs z) / cabs (z + cabs z))

section

private theorem root_real (u : 𝓡) (hu : 0 ≤ u) : root u = csqrt u := by
  rcases hu.eq_or_lt with e | hp
  · simp [root, ← e]
  rw [root, cabs_of_nonneg hp.le, ← map_add, cabs_of_nonneg (add_pos hp hp).le,
    div_self, mul_one]
  exact (map_ne_zero _).mpr (add_pos hp hp).ne'

private theorem sq_root (h : z + cabs z ≠ 0) : root z ^ 2 = z := by
  have h' : (cabs (z + cabs z) : 𝓒) ≠ 0 := (map_ne_zero _).mpr (cabs_pos.mpr h).ne'
  rw [root, mul_pow, ← map_pow, sq_csqrt (cabs_nonneg _), div_pow, ← mul_div_assoc,
    div_eq_iff (pow_ne_zero _ h'), ← mul_star_eq_cabs_sq, star_add, star_ofReal]
  linear_combination -(z + (cabs z : 𝓒)) * mul_star_eq_cabs_sq z

private theorem root_ne (h : z + cabs z ≠ 0) : root z ≠ 0 := by
  intro e
  have v := sq_root h
  rw [e, zero_pow (by decide)] at v
  exact h (by rw [← v]; simp)

private theorem cabs_reg {F : 𝓒 → 𝓒} (h : RegularOn F disk)
    (g : ∀ z ∈ disk, F z ≠ 0) :
    RegularOn (fun z => cabs (F z)) disk := by
  have s : RegularOn (fun z => cabs (F z) ^ 2) disk := by
    simp_rw [cabs_sq]
    exact (h.cre.pow 2).add (h.cim.pow 2)
  simpa only [csqrt_sq_eq_abs, abs_of_nonneg (cabs_nonneg _)] using
    s.csqrt (fun z hz => pow_pos (cabs_pos.mpr (g z hz)) 2)

private theorem reg_root {F : 𝓒 → 𝓒} (h : RegularOn F disk)
    (g : ∀ z ∈ disk, F z + cabs (F z) ≠ 0) :
    RegularOn (fun z => root (F z)) disk := by
  have n : ∀ z ∈ disk, F z ≠ 0 := fun z hz e => g z hz (by simp [e])
  have r := cabs_reg h n
  have u := h.add r.ofReal
  exact (r.csqrt (fun z hz => cabs_pos.mpr (n z hz))).ofReal.mul
    (u.div (cabs_reg u g).ofReal (fun z hz => (map_ne_zero _).mpr (cabs_pos.mpr (g z hz)).ne'))

/-- Holomorphy by implicit differentiation; no branch gluing needed. -/
private theorem hol_root {F : 𝓒 → 𝓒} (h : Hol F disk)
    (g : ∀ z ∈ disk, F z + cabs (F z) ≠ 0) :
    Hol (fun z => root (F z)) disk := by
  have s := reg_root h.reg g
  refine ⟨s, fun z hz => ?_⟩
  have e : EqOn (fun z => root (F z) ^ 2) F disk := fun z hz => sq_root (g z hz)
  have r := (s.regAt (isOpen_disk.mem_nhds hz)).cdr.dirDerivWithin_pow 2
  have a := h.cr z hz
  rw [← dirDerivWithin_congr_open isOpen_disk hz
    e, ← dirDerivWithin_congr_open isOpen_disk hz e, r, r] at a
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at a
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (root_ne (g z hz)))
    (a.trans (mul_left_comm ..))

end

/-- Harmful phase? That would force a zero after *further* regularizing. -/
private theorem q_cut (h : Keel r) (hz : z ∈ disk) (hp : 0 < max ‖r 0‖ ‖d‖) :
    q r d z + cabs (q r d z) ≠ 0 := by
  let a := d ^ 2 + cabs (q r d z)
  have ha : 0 < a := add_pos_of_nonneg_of_pos (sq_nonneg _) (cabs_pos.mpr <|
    norm_pos_iff.mp ((h.norm_q d hz).symm ▸ pow_pos hp _))
  have e : q r d z + cabs (q r d z) = q r (csqrt a) z := by
    conv_rhs => rw [q]
    rw [← map_pow (algebraMap 𝓡 𝓒) (csqrt a), sq_csqrt ha.le]
    rw [show a = d ^ 2 + cabs (q r d z) from rfl, map_add, map_pow, ← add_assoc]
    rfl
  rw [e, ← norm_pos_iff, h.norm_q _ hz]
  exact pow_pos (lt_max_of_lt_right (norm_pos_iff.mpr (csqrt_pos.mpr ha).ne')) _

/-- Price of the regularized inverse length. -/
theorem rad (h : Keel r) (d : 𝓡) :
    Fare (fun t => Plummer.rad d (r t)) ((max ‖r 0‖ ‖d‖)⁻¹) := by
  rcases (show 0 ≤ max ‖r 0‖ ‖d‖ by positivity).eq_or_lt with he | hp
  · rw [← he, inv_zero]
    refine (LineExtensionBound.zero solo).congr (fun t ht => ?_)
    rw [← norm_eq_zero, Plummer.norm_rad, h.norm_eq ht, ← he, inv_zero]
  have g := fun z hz => h.q_cut (z := z) hz hp
  refine ((hol_root (hol_q h.fare d) g).inv isOpen_disk
    (fun z hz => root_ne (g z hz))).fare ?_ ?_
  · intro t ht
    have u : 0 ≤ r t ⬝ᵥ r t + d ^ 2 := by rw [← sq_clen]; positivity
    rw [Plummer.rad, map_inv₀, q_real h.fare d ht, root_real _ u]
  · intro z hz
    have e := (sq_eq_sq₀ (norm_nonneg _) hp.le).mp (show
        ‖root (q r d z)‖ ^ 2 = (max ‖r 0‖ ‖d‖) ^ 2 by
      rw [← norm_pow, sq_root (g z hz), h.norm_q d hz])
    rw [norm_inv, e]

theorem clen_inv (h : Keel r) : Fare (fun t => (clen (r t))⁻¹) ‖r 0‖⁻¹ := by
  simpa [Plummer.rad, clen] using h.rad 0

theorem dot_inv (h : Keel r) : Fare (fun t => (r t ⬝ᵥ r t)⁻¹) ((‖r 0‖ ^ 2)⁻¹) := by
  simpa only [← sq_clen, ← sq, inv_pow] using h.clen_inv.mul h.clen_inv

end Keel
end AsymptoticField.MovingDomain

end

end OAI.Analysis
