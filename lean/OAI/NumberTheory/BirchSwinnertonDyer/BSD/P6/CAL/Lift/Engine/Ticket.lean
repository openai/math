module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Atom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Cap
import Mathlib.Analysis.PSeries

/-!
# Lattice growth estimates
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable {ι : Type*}

def fare (n : ℤ) : ℝ := 1 + (n : ℝ)^2
def bill (M : Mat) :=
  (fare (M 0 0) * fare (M 0 1)) * (fare (M 1 0) * fare (M 1 1))

theorem fare_pos (n) : 0 < fare n := by unfold fare; positivity
theorem bill_pos (M) : 0 < bill M := by unfold bill fare; positivity

theorem inv_pair {κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable (fun i => (f i)⁻¹)) (hg : Summable (fun i => (g i)⁻¹))
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i) :
    Summable (fun i : ι × κ => (f i.1 * g i.2)⁻¹) := by
  simp only [mul_inv]
  have h := hf.mul_of_nonneg hg (fun i => (inv_pos.mpr (pf i)).le)
    (fun i => (inv_pos.mpr (pg i)).le)
  exact h

theorem fare_sum : Summable (fun n => (fare n)⁻¹) := by
  refine summable_of_isBigO (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
    (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h : 0 < (n : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  rw [one_mul,one_div, Real.norm_of_nonneg (inv_pos.mpr (fare_pos n)).le,
    Real.norm_of_nonneg (inv_pos.mpr h).le]
  exact inv_anti₀ h (by unfold fare; linarith)

theorem fare2_sum : Summable (fun p : ℤ × ℤ => (fare p.1 * fare p.2)⁻¹) :=
  inv_pair fare_sum fare_sum fare_pos fare_pos

theorem bill_sum : Summable (fun M => (bill M)⁻¹) := by
  have h (p : ℤ × ℤ) : 0 < fare p.1 * fare p.2 := mul_pos (fare_pos _) (fare_pos _)
  have k := inv_pair fare2_sum fare2_sum h h
  have i : Function.Injective (fun M : Mat => ((M 0 0,M 0 1),(M 1 0,M 1 1))) := by
    intro M N e
    simp only [Prod.mk.injEq] at e
    ext i j
    fin_cases i <;> fin_cases j
    exact e.1.1
    exact e.1.2
    exact e.2.1
    exact e.2.2
  unfold bill
  simpa only [Function.comp_def] using k.comp_injective i

def Powder (u : ι → ℝ) (F : ι → ℂ) : Prop :=
  Poly u (fun i => ‖F i‖)

variable {u f : ι → ℝ} {F G : ι → ℂ}

namespace Powder

theorem poly (h : Powder u F) : Poly u (fun i => ‖F i‖) := h

theorem const (c : ℂ) : Powder u (fun _ => c) := Poly.const _ _

theorem cast (h : Poly u f) : Powder u (fun i => f i) := by
  simpa [Powder] using h.abs

theorem mul (h : Powder u F) (k : Powder u G) : Powder u (fun i => F i * G i) := by
  simp only [Powder,norm_mul]
  exact h.poly.mul k.poly

theorem sub (h : Powder u F) (k : Powder u G) : Powder u (fun i => F i - G i) :=
  (h.poly.add k.poly).of_le' (fun i => by rw [abs_norm]; exact norm_sub_le ..)

theorem add (h : Powder u F) (k : Powder u G) : Powder u (fun i => F i + G i) :=
  (h.poly.add k.poly).of_le' (fun i => by rw [abs_norm]; exact norm_add_le ..)

theorem neg (h : Powder u F) : Powder u (fun i => -F i) := by
  simpa [Powder] using h

theorem cnj (h : Powder u F) : Powder u (fun i => conj (F i)) := by
  simpa [Powder] using h

theorem congr (h : Powder u F) (e : ∀ i, F i = G i) : Powder u G :=
  funext e ▸ h

theorem re (h : Powder u F) : Poly u (fun i => (F i).re) :=
  h.poly.of_le' (fun _ => Complex.abs_re_le_norm _)

theorem im (h : Powder u F) : Poly u (fun i => (F i).im) :=
  h.poly.of_le' (fun _ => Complex.abs_im_le_norm _)

end Powder

theorem powder_sq (h : Poly u (fun i => ‖F i‖^2)) : Powder u F :=
  (h.add (Poly.const u 1)).of_le' (fun i => by
    rw [abs_norm]
    nlinarith [sq_nonneg (‖F i‖ - 1)])

theorem row_poly {y : ℂ} (hy : y.im ≠ 0) (a b : ι → ℤ)
    (h : Powder u (fun i => a i * y + b i)) :
    Poly u (fun i => (a i : ℝ)) ∧ Poly u (fun i => (b i : ℝ)) := by
  have ha : Poly u (fun i => (a i : ℝ)) :=
    (h.im.div_const y.im).congr (fun i => by simp [hy])
  exact ⟨ha,(h.re.sub (ha.mul (Poly.const u y.re))).congr (fun i => by simp)⟩

theorem fare_poly {a : ι → ℤ} (h : Poly u (fun i => (a i : ℝ))) :
    Poly u (fun i => fare (a i)) :=
  (Poly.const _ _).add (h.pow 2)

variable {M : ι → Mat} {v : ι → ℍ}

theorem rad_coe (hv : Poly u (fun i => radius (v i))) :
    Powder u (fun i => v i) :=
  hv.of_le' (fun i => by
    rw [abs_norm,radius]
    exact le_add_of_nonneg_right (inv_pos.mpr (v i).im_pos).le)

theorem rad_inv (hv : Poly u (fun i => radius (v i))) :
    Poly u (fun i => (v i).im⁻¹) :=
  hv.trans (Controlled.poly_inv_im.comp v)

theorem bill_poly (hv : Poly u (fun i => radius (v i)))
    (hq : Poly u (fun i => Q (M i) (v i))) :
    Poly u (fun i => bill (M i)) := by
  have vs := rad_coe hv
  have h := hq.mul ((Poly.const u (4*cm.im)).mul vs.im)
  have b : Powder u (fun i => botRow (M i)) := by
    refine powder_sq (((rad_inv hv).pow 2 |>.mul h).of_le' (fun i => ?_))
    rw [abs_of_nonneg (sq_nonneg _),inv_pow, ← div_eq_inv_mul,
      le_div_iff₀ (pow_pos (v i).im_pos _),mul_comm]
    exact bot_bound ..
  have s : Powder u (fun i => strain (M i) (v i)) :=
    powder_sq (h.of_le' (fun i => by rw [abs_of_nonneg (sq_nonneg _)]; exact strain_bound ..))
  have a : Powder u (fun i => topRow (M i)) :=
    (s.add (vs.mul b)).congr (fun _ => sub_add_cancel ..)

  obtain ⟨a₀,a₁⟩ := row_poly (y := cm) cm.im_pos.ne'
    (fun i => M i 0 0) (fun i => M i 0 1) a
  obtain ⟨b₀,b₁⟩ := row_poly (y := cm) cm.im_pos.ne'
    (fun i => M i 1 0) (fun i => M i 1 1) b
  exact ((fare_poly a₀).mul (fare_poly a₁)).mul ((fare_poly b₀).mul (fare_poly b₁))

open Powder in
theorem coeff_powder (hv : Poly u (fun i => radius (v i)))
    (hq : Poly u (fun i => Q (M i) (v i)))
    (ht : Poly u f) (j : Part) :
    Powder u (fun i => coeff (M i) (v i) (f i) j) := by
  have inv : Powder u (fun i => ((v i).im : ℂ)⁻¹) := by
    simpa only [Complex.ofReal_inv] using Powder.cast (rad_inv hv)
  have t := Powder.cast ht
  have r := Powder.cast (hq.of_le' (g := fun i => R (M i) (v i))
    (fun i => by rw [abs_of_nonneg (R_nn ..)]; exact R_le ..))
  have s := Powder.cast (hq.of_le' (g := fun i => S (M i) (v i))
    (fun i => by rw [abs_of_nonneg (S_nn ..)]; exact S_le ..))
  have p : Powder u (fun i => spin (M i) (v i)) :=
    hq.of_le' (fun i => by rw [abs_norm]; exact spin_norm ..)

  have c : Powder u (fun _ => quad) := Powder.const _
  have w : Powder u (fun i => wind (M i) (v i) (f i)) :=
    (c.mul t).mul (p.mul inv)
  have g : Powder u (fun i => gust (M i) (v i) (f i)) :=
    (c.mul t).mul (p.cnj.mul inv)
  have d : Powder u (fun i => pulse (M i) (v i) (f i)) :=
    c.mul (((c.mul t).mul (r.mul s)).sub (Powder.cast hq))
  cases j <;> simp only [coeff]
  · exact t
  · exact t.mul w
  · exact t.mul g
  · exact (Powder.const _).sub ((c.mul s).mul t)
  · exact (Powder.const _).sub ((c.mul r).mul t)
  · exact t.mul ((w.mul w).sub (((Powder.const _).mul w).mul inv))
  · simp only [div_eq_mul_inv, ← inv_pow]
    simp only [sq]
    exact ((t.mul t).mul (inv.mul inv)).mul d
  · exact (c.mul s).neg.mul ((Powder.const _).sub ((c.mul s).mul t))
  · exact d

theorem cooling {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : Poly (fun i => x i + y i) f) {c : ℝ} (hc : 0 < c) :
    Poly y (fun i => f i * Real.exp (-c*x i)) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨n,a⟩ := P.power
  obtain ⟨C,_,b⟩ := buy hc n
  refine (((((Poly.const y 2).add (Poly.refl y)).pow n).mul
    (Poly.const y C)).mul (Poly.const y (Real.exp (2*c)))).of_le' (fun i => ?_)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have hi := hx i
  have hj := hy i
  have k := p i
  rw [abs_of_nonneg (add_nonneg hi hj)] at k
  have t : |f i| ≤ ((2+y i)*(2+x i))^n := (k.trans (a _ (by positivity))).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
  refine (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans ?_
  rw [mul_pow,show -c*x i = -c*(2+x i) + 2*c by ring,
    Real.exp_add, ← mul_assoc, mul_assoc ((2+y i)^n) ((2+x i)^n)]
  gcongr
  exact b _ (by positivity)

theorem atom_sum (v z : ℍ) (j : Part) : Summable (fun M => atom j M v z) := by
  let x M := Q M v
  have q := Poly.refl x
  have r := Poly.const x (radius v)
  have f := (bill_poly (M := id) (v := fun _ => v) r q).mul
    (coeff_powder (M := id) (v := fun _ => v) r q (Poly.const x z.im) j).poly
  have c : 0 < 2*π*z.im := by have := z.im_pos; positivity
  obtain ⟨P,b⟩ := cooling (x := x) (y := fun _ => 0) (f := fun M =>
    bill M * ‖coeff M v z.im j‖) (fun M => Q_nn ..) (fun _ => le_rfl)
    (by simpa using f) c
  refine (bill_sum.mul_right (P |0|)).of_norm_bounded (fun M => ?_)
  rw [atom_norm, ← div_eq_inv_mul, le_div_iff₀ (bill_pos M),mul_comm _ (bill M),
    ← mul_assoc,show -2*π*(Q M v*z.im) = -(2*π*z.im)*x M by unfold x; ring]
  exact (le_abs_self _).trans (b M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
