module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open BSD.Common
open scoped UpperHalfPlane MatrixGroups

/-- Application parameters. -/
structure Spec (E : EC ℚ) where
  M : ℕ+
  level : E.conductor ∣ M.val
  eight : 8 ∣ M.val
  j : ℕ
  cases_j : j = 0 ∨ j = 1

namespace Spec

variable (E : EC ℚ)

/-- Small standard modulus. -/
def basic (j : ℕ) (hj : j = 0 ∨ j = 1) : Spec E :=
  ⟨⟨E.conductor*8, mul_pos E.conductor_pos (by decide)⟩,
    dvd_mul_right .., dvd_mul_left .., j, hj⟩

def coeff (n : ℕ+) := E.an n * cexp (-ht n / 2)

def levelN : ℕ+ := ⟨E.conductor, E.conductor_pos⟩

lemma growth (p : ℝ) (hp : 0 < p) :
    ∃ C, ∀ n, Tab (coeff E n) (C + p*ht n) := by
  obtain ⟨C, -, h⟩ := E.an_bound (show 1/2 < 1/2+p by linarith)
  refine ⟨C, fun n => ?_⟩
  have ha : Tab (E.an n) (C + ht n * (1/2+p)) := by
    apply tab_of_mul
    rw [Complex.norm_intCast, ht, ← Real.rpow_def_of_pos (by positivity)]
    exact h n
  refine (ha.mul (tab_exp _)).mono ?_
  rw [Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re]
  linarith

open scoped Classical in
lemma hecke (m n : ℕ+) :
    HasSum (fun i : Fork m n => if i.d.Coprime (levelN E) then coeff E (i.x*i.y) else 0)
      (coeff E m * coeff E n) := by
  rw [coeff, coeff, mul_mul_mul_comm, ← Int.cast_mul, E.an_hecke, Int.cast_sum]
  refine ((Fork.hasSum_div m n _).mul_right _).congr_fun ?_
  rintro ⟨d, x, y, rfl, rfl⟩
  have cp : d.Coprime (levelN E) ↔ d.val.Coprime E.conductor :=
    (PNat.coprime_coe ..).symm
  simp only [cp, PNat.mul_coe, Nat.mul_div_cancel_left _ d.pos]
  split
  · rw [coeff, Int.cast_mul, Int.cast_natCast, ← cexp_ht, PNat.mul_coe]
    simp only [ht_mul, Complex.ofReal_add, fuse]
    congr 1 <;> ring
  · simp

def form (z : ℂ) := E.form (UpperHalfPlane.ofComplex z)

lemma form_coe (x : ℍ) : form E x = E.form x := by
  rw [form, UpperHalfPlane.ofComplex_apply]

lemma slash {a b c d : ℤ} (h : a*d-b*c = 1) (hc : (E.conductor : ℤ) ∣ c)
    {z w : ℂ} (hz : 0 < z.im) (hw : w = (a*z+b)/(c*z+d)) :
    w.im = z.im / ‖c*z+d‖^2 ∧ form E w = (c*z+d)^2 * form E z := by
  constructor
  · rw [hw, Complex.div_im, ← sub_div, Complex.sq_norm]
    congr 1
    have hr : (a : ℝ)*d - b*c = 1 := by exact_mod_cast h
    simp
    linear_combination z.im * hr
  let x : ℍ := ⟨z, hz⟩
  let γ : SL(2, ℤ) := ⟨!![a, b;c, d], by simpa⟩
  have hg : γ ∈ CongruenceSubgroup.Gamma0 E.conductor :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc)
  have ew : w = ↑(γ • x) := by
    rw [hw, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, x]
  change form E w = _ * form E x
  rw [ew, form_coe, form_coe]
  have eq := (ModularForm.slash_action_eq'_iff ..).mp
    (congrFun (E.cusp_form.invariant γ hg) x)
  exact eq

lemma drop_zero {f : ℕ → ℂ} {v : ℂ} (hf : HasSum f v) (h₀ : f 0 = 0) :
    HasSum (fun n : ℕ+ => f n) v :=
  listFrom hf _ Subtype.val_injective (fun n hn =>
    ⟨⟨n, Nat.pos_of_ne_zero (by rintro rfl; exact hn h₀)⟩, rfl⟩) (fun _ => rfl)

lemma qexp {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n => coeff E n * cexp (ht n/2) * cexp (2*π*Complex.I*n*z)) (form E z) := by
  rw [show form E z = _ from form_coe E ⟨z, hz⟩]
  refine (drop_zero (E.qSeries_form ⟨z, hz⟩) (by simp)).congr_fun fun n => ?_
  rw [coeff, mul_assoc (E.an n : ℂ) (cexp _), ← Complex.exp_add, neg_div, neg_add_cancel,
    Complex.exp_zero, mul_one, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  simp; left; ring_nf

lemma bound : ∃ C, ∀ z : ℂ, 0 < z.im → z.im * ‖form E z‖ ≤ C := by
  let : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  obtain ⟨C, h⟩ := E.cusp_form.bound_two
  refine ⟨C, fun z hz => ?_⟩
  rw [show form E z = _ from form_coe E ⟨z, hz⟩, mul_comm]
  exact h _

lemma fricke {z w : ℂ} (hz : 0 < z.im) (hw : w = -1 / (E.conductor*z)) :
    form E w = -(E.rootNumber : ℂ)*E.conductor*z^2 * form E z := by
  have hi : 0 < ((E.conductor : ℂ)*z).im := by
    simpa using mul_pos (Nat.cast_pos (α := ℝ) |>.mpr E.conductor_pos) hz
  have hwi : 0 < w.im := by
    let t : ℂ := E.conductor*z
    have ht : t ≠ 0 := by intro e; change 0 < t.im at hi; simp [e] at hi
    rw [hw]
    change 0 < (-1/t).im
    simpa [Complex.div_im, neg_div] using div_pos (show 0 < t.im from hi)
      (Complex.normSq_pos.mpr ht)
  rw [show form E w = _ from form_coe E ⟨w, hwi⟩, show form E z = _ from form_coe E ⟨z, hz⟩]
  exact E.fricke ⟨z, hz⟩ ⟨w, hwi⟩ hw

variable {E}

def setup (P : Spec E) : Setup where
  N := levelN E
  root := E.rootNumber
  root_pm := E.rootNumber_eq
  L := coeff E
  one := by simp [coeff]
  real n := by simp [coeff, Complex.exp_im]
  growth := growth E
  mult h := by
    rw [coeff, coeff, coeff, PNat.mul_coe, E.an_mul_coprime ((PNat.coprime_coe ..).mpr h), ht_mul]
    push_cast
    simp only [fuse]; congr 1 <;> ring
  hecke := hecke E
  f := form E
  qexp := qexp E
  sup := bound E
  slash := slash E
  fricke := fricke E
  M0 := P.M
  level := PNat.dvd_iff.mpr P.level
  eight := P.eight
  j := P.j
  cases_j := P.cases_j

end Spec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
