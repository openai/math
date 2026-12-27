module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron.Divisor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Control

/-!
# Kronecker transform

`pureForm`: divisor series on pairs of nonzero residues mod D, weighted
by a j-th power, is modular of weight j+1 at fixed level. Here width
2 in preparation for the Tile formula.

`auxiliary`: auxiliary weight-one family for raising.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Kron

open Filter Topology
open scoped Real
open Function.Periodic (qParam)

/-!
Horizontal polar kernel and elliptic sum. We regularize functions
at simple poles **by their Laurent constant**; then exact pointwise statements
such as automorphy make sense. On the strip the sum has a divisor expansion.
-/

section Kernel
variable {L D : ℕ}
def ω : ℂ := 2 * π * Complex.I

def e (z : ℂ) : ℂ := Complex.exp (ω * z)

theorem ω_ne : ω ≠ 0 := Complex.two_pi_I_ne_zero
theorem e_ne (z : ℂ) : e z ≠ 0 := Complex.exp_ne_zero _

theorem e_add (z w : ℂ) : e (z+w) = e z * e w := by
  rw [e, mul_add, Complex.exp_add]; rfl

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem e_int (b : ℤ) : e b = 1 := by
  rw [e, mul_comm, ω, Complex.exp_int_mul_two_pi_mul_I]

theorem e_nat (n : ℕ) (z : ℂ) : e (n*z) = e z ^ n := by
  rw [e, mul_left_comm, Complex.exp_nat_mul]; rfl

theorem e_norm (z : ℂ) : ‖e z‖ = Real.exp (-2 * π * z.im) := by
  rw [e, Complex.norm_exp]
  congr 1
  simp [ω]

theorem e_one {z : ℂ} (h : e z = 1) : ∃ b : ℤ, z = b := by
  obtain ⟨b,h⟩ := Complex.exp_eq_one_iff.mp h
  exact ⟨b, mul_left_cancel₀ ω_ne (h.trans (mul_comm ..))⟩

theorem e_analytic (c z : ℂ) : AnalyticAt ℂ (fun w => e (c*w)) z :=
  (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).cexp

theorem e_deriv (c : ℂ) : HasDerivAt (fun z => e (c*z)) (ω*c) 0 := by
  simpa [e] using (((hasDerivAt_id' (0:ℂ)).const_mul c).const_mul ω).cexp

def ct (s : ZMod D) : ℂ := 1/2 - s.val / (D:ℂ)

/-- Horizontal polar kernel, at poles given by Laurent constant. -/
def h (s : ZMod D) (z : ℂ) : ℂ :=
  e (s.val*z) * if e (D*z) = 1 then ct s else (1 - e (D*z))⁻¹

@[simp] theorem h_zero (s : ZMod D) : h s 0 = ct s := by simp [h]

theorem h_diff (s : ZMod D) {z : ℂ} (hz : e (D*z) ≠ 1) :
    DifferentiableAt ℂ (h s) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
    (((e_analytic s.val z).mul
      ((analyticAt_const.sub (e_analytic D z)).inv (sub_ne_zero.mpr hz.symm))).differentiableAt)
  filter_upwards [(e_analytic D z).continuousAt.eventually_ne hz] with w hw
  simp [h,hw]

private theorem dslope_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨U,hU,h⟩ := hf.eventually_analyticAt.exists_mem
  exact ((Complex.differentiableOn_dslope hU).mpr
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)).analyticAt hU

private theorem dslope_deriv (c : ℂ) :
    HasDerivAt (dslope (fun z => e (c*z)) 0) ((ω*c)^2 / 2) 0 := by
  let q := dslope (fun z => e (c*z)) (0:ℂ)
  have dq : HasDerivAt q (deriv q 0) 0 :=
    (dslope_analytic (e_analytic c 0)).differentiableAt.hasDerivAt
  have zq : q 0 = ω*c := (dslope_same ..).trans (e_deriv c).deriv
  have eq : (fun z => e (c*z) * q (-z)) = q := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    simp only [q, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz),
      slope_def_field, sub_zero, mul_zero, e_zero]
    field_simp
    have h : e (c*z) * e (-(c*z)) = 1 := by rw [← e_add]; simp
    linear_combination -h
  have ndq : HasDerivAt (fun z => q (-z)) (-deriv q 0) 0 := by
    have hq : HasDerivAt q (deriv q 0) (-0) := by rw [neg_zero]; exact dq
    simpa using! hq.comp 0 (hasDerivAt_id' (0:ℂ)).neg
  have t := (e_deriv c).mul ndq
  rw [show _ * _ = q from eq, mul_zero, e_zero, neg_zero, zq] at t
  have e : deriv q 0 = (ω*c)^2 / 2 := by linear_combination (dq.unique t)/2
  rw [← e]; exact dq

/-- Removing principal part (using zero extension of z⁻¹). -/
theorem h_polar [NeZero D] (s : ZMod D) :
    DifferentiableAt ℂ (fun z => h s z + 1/(ω*D)/z) 0 := by
  let q := dslope (fun z => e (D*z)) (0:ℂ)
  have aq : AnalyticAt ℂ q 0 := dslope_analytic (e_analytic D 0)
  have zq : q 0 = ω*D := (dslope_same ..).trans (e_deriv D).deriv
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hw := ω_ne
  have hq : q 0 ≠ 0 := zq ▸ mul_ne_zero hw hD
  let g := fun z => -(e (s.val*z) / q z)
  have ag : AnalyticAt ℂ g 0 := ((e_analytic ..).div aq hq).neg
  apply (dslope_analytic ag).differentiableAt.congr_of_eventuallyEq
  filter_upwards [aq.continuousAt.eventually_ne hq] with z hzq
  rcases eq_or_ne z 0 with rfl|hz
  · have dq : HasDerivAt q ((ω*D)^2/2) 0 := dslope_deriv D
    dsimp only [g]
    rw [div_zero, add_zero, h_zero, dslope_same]
    refine Eq.trans ?_ ((e_deriv s.val).div dq hq).neg.deriv.symm
    rw [zq, mul_zero, e_zero, ct]
    field_simp
    ring
  · have eq : z * q z = e (D*z) - 1 := by
      simpa using sub_smul_dslope (fun z => e (D*z)) 0 z
    have ne : e (D*z) ≠ 1 := sub_ne_zero.mp (eq ▸ mul_ne_zero hz hzq)
    rw [dslope_of_ne _ hz, slope_def_field]
    dsimp only [g]
    rw [h, _root_.ite_eq_right ne, show 1 - e (D*z) = -(z * q z) by rw [eq]; ring,
        zq, mul_zero, e_zero, sub_zero]
    field_simp
    ring

theorem h_shift [NeZero D] (s : ZMod D) (z : ℂ) (b : ℤ) :
    h s (z+b/D) = ZMod.stdAddChar (s*(b : ZMod D)) * h s z := by
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have e' : e (s.val * (b/D)) = ZMod.stdAddChar (s*(b : ZMod D)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, e, ω, mul_div_assoc]
      using (ZMod.stdAddChar_coe (N:=D) (s.val*b)).symm
  rw [h, h, mul_add, mul_add, mul_div_cancel₀ _ hD, e_add, e_add, e_int, e', mul_one]
  ring

/-- Kernel on the full grid, shifted by a residue condition vertically. -/
def F (u : ℂ) (r : ZMod L) (s : ZMod D) (z : ℂ) : ℂ :=
  ∑' a : ℤ, if (a : ZMod L) = r then h s (z + a*u) else 0

theorem shift [NeZero D] (u : ℂ) (r : ZMod L) (s : ZMod D) (z : ℂ) (a b : ℤ) :
    F u r s (z+(b/D-a*u)) = ZMod.stdAddChar (s*(b : ZMod D)) * F u (r-(a : ZMod L)) s z := by
  rw [F, F, ← tsum_mul_left, ← (Equiv.addRight a).tsum_eq]
  apply tsum_congr
  intro t
  change (if ((t+a : ℤ) : ZMod L) = r then h s (_ + ((t+a:ℤ) : ℂ) * u) else 0) = _
  simp only [Int.cast_add, eq_sub_iff_add_eq]
  split
  · rw [← h_shift]
    congr 1
    ring
  · rw [mul_zero]

variable [NeZero D] {s : ZMod D} {z : ℂ}

private theorem lt_e (hz : 0 < z.im) : ‖e (D*z)‖ < 1 := by
  rw [e_norm, Real.exp_lt_one_iff, show ((D:ℂ)*z).im = D*z.im by simp]
  have := NeZero.pos D
  exact mul_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) (by positivity)

private theorem h_pos (hs : s ≠ 0) (hz : 0 < z.im) :
    HasSum (fun d : ℤ => if 0 < d ∧ (d : ZMod D) = s then e (d*z) else 0) (h s z) := by
  have t : 0 < s.val := ZMod.val_pos.mpr hs
  have t' := s.val_lt
  have hD : (D:ℤ) ≠ 0 := by omega
  have hinj : Function.Injective (fun n : ℕ => s.val + (D:ℤ)*n) := by
    intro i j hij
    exact_mod_cast mul_left_cancel₀ hD (add_left_cancel hij)
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro d hd
    rw [_root_.ite_eq_right]
    rintro ⟨hd',e⟩
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d-s.val) D).mp (by simp [e])
    have : 0 ≤ k := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ (D:ℤ) by omega)
      omega
    exact hd ⟨k.toNat, by dsimp; rw [Int.toNat_of_nonneg this]; omega⟩
  · have lt := lt_e (D:=D) hz
    rw [h, _root_.ite_eq_right (show e (D*z) ≠ 1 by intro h; rw [h,norm_one] at lt; exact (lt_irrefl _ lt))]
    apply ((hasSum_geometric_of_norm_lt_one lt).mul_left _).congr_fun
    intro n
    simp only [Function.comp_apply]
    rw [_root_.ite_eq_left ⟨by positivity, by simp⟩]
    push_cast
    rw [add_mul, e_add, ← e_nat]
    congr 2
    ring

private theorem h_reflect (hs : s ≠ 0) (hz : z.im < 0) :
    h s z = -h (-s) (-z) := by
  have : NeZero s := ⟨hs⟩
  have lt := lt_e (D:=D) (z:=-z) (by simpa)
  have ne : e (D*-z) ≠ 1 := by intro h; rw [h,norm_one] at lt; exact (lt_irrefl _ lt)
  have eq : e (D*z) * e (D*-z) = 1 := by rw [← e_add]; simp
  have ne' : e (D*z) ≠ 1 := by intro h; rw [h, one_mul] at eq; contradiction
  rw [h, _root_.ite_eq_right ne', h, _root_.ite_eq_right ne, ZMod.val_neg_of_ne_zero,
      Nat.cast_sub s.val_lt.le,
      show ((D:ℂ)-s.val)*-z = s.val*z + D*-z by ring, e_add]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← neg_div,
      div_eq_div_iff (sub_ne_zero.mpr ne'.symm) (sub_ne_zero.mpr ne.symm)]
  linear_combination -e (s.val*z)*eq

/-- Geometric expansion on either half-plane. -/
theorem h_sum (hs : s ≠ 0) (a : ℤ) (haz : 0 < a * z.im) :
    HasSum (fun d : ℤ =>
      if 0 < a*d ∧ (d : ZMod D) = s then a.sign * e (d*z) else 0) (h s z) := by
  rcases mul_pos_iff.mp haz with ⟨ha,hz⟩|⟨ha,hz⟩
  · have ha : 0 < a := by exact_mod_cast ha
    simpa [Int.sign_eq_one_of_pos ha, mul_pos_iff_of_pos_left ha] using h_pos hs hz
  · have ha : a < 0 := by exact_mod_cast ha
    rw [h_reflect hs hz]
    apply (Equiv.neg ℤ).hasSum_iff.mp
    apply (h_pos (neg_ne_zero.mpr hs) (z:=-z) (by simpa)).neg.congr_fun
    intro d
    have e : a*d < 0 ↔ 0 < d := by
      simpa using mul_pos_iff_of_pos_left (neg_pos.mpr ha) (b:=d)
    simp [Int.sign_eq_neg_one_of_neg ha, e, neg_eq_iff_eq_neg]
    split <;> simp

end Kernel

/-!
In a horizontal strip the kernel has an explicit double series expansion
(up to the horizontal pole term). Differentiating gives divisor moments.
-/

section Strip
variable {L D : ℕ}
def atom (u : ℂ) (r : ZMod L) (s : ZMod D) (j : ℕ) (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  if 0 < p.1*p.2 ∧ (p.1 : ZMod L) = r ∧ (p.2 : ZMod D) = s then
    p.1.sign * (p.2:ℂ)^j * e (p.2*(z+p.1*u))
  else 0

def jet (u : ℂ) (r : ZMod L) (s : ZMod D) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' p, atom u r s j p z


variable {u z : ℂ} (r : ZMod L) (s : ZMod D) (j : ℕ)

private theorem cone {c : ℝ} (hz : |z.im| ≤ c)
    {a d : ℤ} (h : 0 < a*d) :
    d*(z.im+a*u.im) ≥ (a*d:ℝ) * (u.im-c) := by
  have hz' : -(d*z.im) ≤ (a*d:ℝ)*c := by
      apply (neg_le_abs _).trans
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast (factor_bound h).2) hz (abs_nonneg _)
        (by exact_mod_cast h.le)
  linarith

private theorem uniform {c : ℝ} (hc : c < u.im) :
    ∃ t : ℤ × ℤ → ℝ, Summable t ∧
      ∀ p z, |z.im| ≤ c → ‖atom u r s j p z‖ ≤ t p := by
  let k := π*(u.im-c)
  have k0 : 0 < k := mul_pos Real.pi_pos (sub_pos.mpr hc)
  let g (i : ℕ) (a : ℤ) := |(a:ℝ)|^i * Real.exp (-k*|a|)
  have sg (i) : Summable (g i) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [g] using Real.summable_pow_mul_exp_neg_nat_mul i k0
  have g0 (i) : 0 ≤ g i := fun a => by dsimp [g]; positivity
  refine ⟨_, (sg 0).mul_of_nonneg (sg j) (g0 _) (g0 _), ?_⟩
  intro p z hz
  rw [atom]
  split
  · rename_i hp
    rw [norm_mul, norm_mul, norm_sign hp.1, norm_pow, Complex.norm_intCast, e_norm, one_mul]
    simp only [g, pow_zero, one_mul]
    rw [mul_left_comm (Real.exp _) (_^j), ← Real.exp_add]
    gcongr
    have h := cone (u:=u) hz hp.1
    have h₂ : |(p.1:ℝ)| + |(p.2:ℝ)| ≤ 2*(p.1*p.2) := by
      rw [two_mul]; exact_mod_cast add_le_add (factor_bound hp.1).1 (factor_bound hp.1).2
    have h₃ := mul_le_mul_of_nonneg_left h₂ k0.le
    simp
    dsimp [k] at h₃ ⊢
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*π by positivity)]
  · rw [norm_zero]; exact mul_nonneg (g0 ..) (g0 ..)

theorem sum_jet (hz : |z.im| < u.im) :
    HasSum (fun p => atom u r s j p z) (jet u r s j z) := by
  obtain ⟨t,ht,ht'⟩ := uniform r s j hz
  exact (ht.of_norm_bounded (fun p => ht' p z le_rfl)).hasSum

private theorem atom_deriv (p : ℤ × ℤ) (z : ℂ) :
    HasDerivAt (atom u r s j p) (ω * atom u r s (j+1) p z) z := by
  unfold atom
  split
  · refine HasDerivAt.congr_deriv
      (((((hasDerivAt_id' z).add_const _).const_mul _).const_mul _).cexp.const_mul _) ?_
    rw [pow_succ, e]; ring
  · rw [mul_zero]; exact hasDerivAt_const ..

theorem jet_deriv (hz : |z.im| < u.im) :
    HasDerivAt (jet u r s j) (ω * jet u r s (j+1) z) z := by
  obtain ⟨c,hz,hc⟩ := exists_between hz
  obtain ⟨t,ht,bnd⟩ := uniform r s j hc
  let V := {w : ℂ | |w.im| < c}
  have vo : IsOpen V := isOpen_lt Complex.continuous_im.abs continuous_const
  have ad (p) : DifferentiableOn ℂ (atom u r s j p) V :=
    fun w _ => (atom_deriv ..).differentiableAt.differentiableWithinAt
  have ab (p) (w) (hw : w ∈ V) : ‖atom u r s j p w‖ ≤ t p := bnd _ _ (le_of_lt hw)
  have vz : z ∈ V := hz
  exact (((Complex.differentiableOn_tsum_of_summable_norm ht ad vo ab).differentiableAt
    (vo.mem_nhds vz)).hasDerivAt).congr_deriv (by
      apply (Complex.hasSum_deriv_of_summable_norm ht ad vo ab vz).unique
      exact ((sum_jet r s (j+1) (hz.trans hc)).mul_left ω).congr_fun
        (fun _ => (atom_deriv ..).deriv))

theorem strip [NeZero D] (hs : s ≠ 0) (hz : |z.im| < u.im) :
    F u r s z = jet u r s 0 z + if r = 0 then h s z else 0 := by
  have t : HasSum (fun a : ℤ =>
      if a ≠ 0 ∧ (a : ZMod L) = r then h s (z+a*u) else 0) (jet u r s 0 z) := by
    apply (sum_jet r s 0 hz).prod_fiberwise
    intro a
    split
    · rename_i ha
      have ha' : 0 < a*a := mul_self_pos.mpr ha.1
      have haz : 0 < a*(z+a*u).im := by
        simp
        exact (mul_pos (by exact_mod_cast ha') (sub_pos.mpr hz)).trans_le (cone le_rfl ha')
      simpa [atom, ha.2] using h_sum hs a haz
    · rename_i ha
      rcases eq_or_ne a 0 with rfl|h0
      · simp [atom]
      · have := mt (And.intro h0) ha
        simp [atom,this]
  unfold F
  apply HasSum.tsum_eq
  apply (t.add (hasSum_ite_eq 0 _)).congr_fun
  intro a
  rcases eq_or_ne a 0 with rfl|ha
  · simp [eq_comm]
  · simp [ha]

def step (v : ℕ) (τ : ℍ) : ℂ := τ / (v:ℂ)

theorem step_pos (v : ℕ) [NeZero v] (τ : ℍ) : 0 < (step v τ).im := by
  have : (step v τ).im = τ.im / (v:ℝ) := by simp [step]
  rw [this]; exact div_pos τ.im_pos (by exact_mod_cast NeZero.pos v)

theorem series (v : ℕ) [NeZero v] :
    QSeries v (fun τ => jet (step v τ) r s j 0) (moment r s 0 j) := by
  intro τ
  apply ((sum_jet r s j (z:=0) (u:=step v τ) (by simpa using step_pos v τ)).tsum_fiberwise
    (fun p => (p.1*p.2).toNat)).congr_fun
  intro n
  rw [tsum_subtype _ (fun p => atom _ _ _ _ p _), tsum_eq_sum (s:=pairs r s n) ?_]
  · rw [moment, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨ha,hb,hc,hd⟩ := mem_pairs.mp hp
    rw [Set.indicator_of_mem (by simpa using hd ▸ Int.toNat_natCast n), atom,
        _root_.ite_eq_left ⟨ha,hb,hc⟩, pow_zero, mul_one, zero_add]
    have : qParam v τ = e (step v τ) := by
      simp [Function.Periodic.qParam, e, step, ω, mul_div_assoc]
    rw [this, ← e_nat, ← Int.cast_natCast, ← hd, Int.cast_mul, mul_comm (p.1:ℂ), mul_assoc (p.2:ℂ)]
  · intro p hp
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    split
    · rw [atom, _root_.ite_eq_right]
      rintro ⟨ha,hb,hc⟩
      exact hp (mem_pairs.mpr ⟨ha,hb,hc,by omega⟩)
    · rfl

variable [NeZero D]

theorem strip_nhds {u z : ℂ} (hz : |z.im| < u.im) :
    ∀ᶠ w in 𝓝 z, |w.im| < u.im :=
  Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds hz)

theorem polar (hs : s ≠ 0) (hu : 0 < u.im) :
    DifferentiableAt ℂ (fun z => F u r s z + if r = 0 then 1/(ω*D)/z else 0) 0 := by
  have hz : |(0:ℂ).im| < u.im := by simpa
  have dj := (jet_deriv r s 0 hz).differentiableAt
  by_cases h : r = 0
  · apply (dj.add (h_polar s)).congr_of_eventuallyEq
    filter_upwards [strip_nhds hz] with z hz'
    rw [strip r s hs hz']
    simp [h, add_assoc]
  · apply dj.congr_of_eventuallyEq
    filter_upwards [strip_nhds hz] with z hz'
    simp [strip r s hs hz', h]

def Grid (D : ℕ) (u z : ℂ) : Prop :=
  ∃ a b : ℤ, z = b/D-a*u

theorem regular (hs : s ≠ 0) (hu : 0 < u.im) (hz : ¬Grid D u z) :
    DifferentiableAt ℂ (F u r s) z := by
  let a := ⌊z.im / u.im⌋
  have h₁ := (le_div_iff₀ hu).mp (Int.floor_le (z.im/u.im))
  have h₂ := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (z.im/u.im))
  have hy : |(z-a*u).im| < u.im := by
    rw [abs_lt]; simp [a]; constructor <;> linarith
  have he : e (D*(z-a*u)) ≠ 1 := by
    intro h
    obtain ⟨b,hb⟩ := e_one h
    have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    apply hz
    refine ⟨-a,b, ?_⟩
    rw [← hb, mul_div_cancel_left₀ _ hd, Int.cast_neg]
    ring
  let t := r+(a:ZMod L)
  have hd : DifferentiableAt ℂ (F u t s) (z-a*u) := by
    have g : DifferentiableAt ℂ (fun w => if t = 0 then h s w else 0) (z-a*u) := by
      split
      · exact h_diff s he
      · exact differentiableAt_const _
    apply ((jet_deriv t s 0 hy).differentiableAt.add g).congr_of_eventuallyEq
    filter_upwards [strip_nhds hy] with w hw
    exact strip t s hs hw
  have eq : F u r s = (F u t s) ∘ (fun w => w-a*u) := by
    funext w
    simpa [t, sub_eq_add_neg] using (shift u t s w a 0).symm
  rw [eq]
  exact hd.comp z (differentiableAt_id.sub_const _)

open Set in
private theorem elliptic_bounded {v : ℂ} (hv : 0 < v.im) (g : ℂ → ℂ) (hc : Continuous g)
    (p : ∀ z (m n : ℤ), g (z+(m-n*v)) = g z) :
    Bornology.IsBounded (Set.range g) := by
  let Φ := fun t : ℝ×ℝ => g (t.1+t.2*v)
  have : Continuous Φ := by unfold Φ; fun_prop
  have k := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).image this
  apply k.isBounded.subset
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,y,rfl⟩ : ∃ x y : ℝ, z = x+y*v := by
    refine ⟨z.re-(z.im/v.im)*v.re, z.im/v.im, ?_⟩
    apply Complex.ext
    · simp
    · simp [div_mul_cancel₀ _ hv.ne']
  refine ⟨(Int.fract x,Int.fract y),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
     ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  convert p (x+y*v) (-⌊x⌋) ⌊y⌋ using 1
  dsimp [Φ]
  congr 1
  simp [Int.fract, -Int.self_sub_floor]
  ring

/-- Liouville after pole cancellation in a family. -/
theorem vanish [NeZero L] (hs : s ≠ 0) (hu : 0 < u.im) (g : ZMod L → ℂ → ℂ)
    (off : ∀ r z, ¬ Grid D u z → DifferentiableAt ℂ (g r) z)
    (zero : ∀ r, DifferentiableAt ℂ (g r) 0)
    (k : ZMod L)
    (p : ∀ r z (a b : ℤ), g r (z+(b/D-a*u)) =
      ZMod.stdAddChar (s*(b:ZMod D)) * g (r-k*(a:ZMod L)) z) :
    g r z = 0 := by
  have dg : Differentiable ℂ (g r) := by
    intro w
    by_cases hw : Grid D u w
    · obtain ⟨a,b,e⟩ := hw
      have eq : g r = fun z =>
          ZMod.stdAddChar (s*(b:ZMod D)) * g (r-k*(a:ZMod L)) (z-w) := by
        funext z
        rw [← p, ← e, sub_add_cancel]
      rw [eq]
      apply DifferentiableAt.const_mul
      have h : DifferentiableAt ℂ (g (r-k*(a:ZMod L))) (w-w) := by rw [sub_self]; apply zero
      exact h.comp (f:=fun z => z-w) w (differentiableAt_id.sub_const _)
    · exact off r w hw
  have hv : 0 < ((L:ℂ)*u).im := by
    simpa using mul_pos (show (0:ℝ) < L by exact_mod_cast NeZero.pos L) hu
  have bg : Bornology.IsBounded (Set.range (g r)) := by
    apply elliptic_bounded hv _ dg.continuous
    intro w m n
    have : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    simpa [mul_assoc,this] using p r w (n*L) (m*D)
  have eq : ZMod.stdAddChar s * g r z = g r z := by
    simpa using ((p r z 0 1).symm.trans (dg.apply_eq_apply_of_bounded bg _ z))
  contrapose! hs
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ hs (eq.trans (one_mul _).symm)

end Strip

/-!
Kronecker modular transform by Liouville with a common pole grid.
-/

section Transform
variable {L D : ℕ} [NeZero L] [NeZero D]
variable (r : ZMod L) {s : ZMod D} {u u' J : ℂ} {A d B C : ℤ}

theorem reframe (hdet : A*d-B*C = 1)
    (hc : (C:ZMod L) = 0) (hb : (B:ZMod D) = 0)
    (top : J * u' = A*u+B/D) (bot : J = C*D*u+d)
    (hu : 0 < u.im) (hu' : 0 < u'.im) (hJ : J ≠ 0)
    (hs : s ≠ 0) (z : ℂ) :
    F u' r s (z/J) / J = F u ((A:ZMod L)*r) ((A:ZMod D)*s) z := by
  have hadL : (A:ZMod L)*d = 1 := by simpa [hc] using congrArg (Int.cast (R:=ZMod L)) hdet
  have hadD : (A:ZMod D)*d = 1 := by simpa [hb] using congrArg (Int.cast (R:=ZMod D)) hdet
  have hr (t : ZMod L) : ((A:ZMod L)*t = 0) ↔ t = 0 := by
    have : IsUnit (A:ZMod L) := isUnit_iff_exists_inv.mpr ⟨_, hadL⟩
    exact this.mul_right_eq_zero
  have hs' : (A:ZMod D)*s ≠ 0 := by
    have : IsUnit (A:ZMod D) := isUnit_iff_exists_inv.mpr ⟨_, hadD⟩
    rwa [Ne, this.mul_right_eq_zero]
  have kinv (a b : ℤ) :
      J * (b/D-a*u') = ((d*b-B*a:ℤ):ℂ)/D - ((A*a-C*b:ℤ):ℂ)*u := by
    rw [mul_sub, mul_left_comm J _ u', top, bot]
    push_cast
    have : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    field_simp; ring
  have k (a b : ℤ) :
      (b/D-a*u)/J = ((A*b+B*a:ℤ):ℂ)/D - ((d*a+C*b:ℤ):ℂ)*u' := by
    rw [div_eq_iff hJ, mul_comm _ J, kinv,
        show d*(A*b+B*a)-B*(d*a+C*b) = b by linear_combination b*hdet,
        show A*(d*a+C*b)-C*(A*b+B*a) = a by linear_combination a*hdet]
  let g := fun t w => F u' t s (w/J) / J - F u ((A:ZMod L)*t) ((A:ZMod D)*s) w
  suffices g r z = 0 from sub_eq_zero.mp this
  refine vanish r _ hs' hu g ?_ ?_ d ?_
  · intro t w hw
    have hw' : ¬ Grid D u' (w/J) := by
      rintro ⟨a,b,e⟩
      rw [div_eq_iff hJ, mul_comm _ J, kinv] at e
      exact hw ⟨_,_,e⟩
    exact (((regular _ s hs hu' hw').comp (f:=fun z => z/J) w
      (differentiableAt_id.div_const _)).div_const _).sub (regular _ _ hs' hu hw)
  · intro t
    have h := polar t s hs hu'
    have aux {f : ℂ → ℂ} : DifferentiableAt ℂ f 0 → DifferentiableAt ℂ f (0/J) := by simp
    have h' := aux h
    have h'' := ((h'.comp (f:=fun z => z/J) 0 (differentiableAt_id.div_const _)).div_const J).sub
      (polar ((A:ZMod L)*t) _ hs' hu)
    apply h''.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro w
    simp only [g, Pi.sub_apply, Function.comp_apply, hr, add_div]
    split
    · rw [div_div _ (w/J) J, div_mul_cancel₀ _ hJ, add_sub_add_right_eq_sub]
    · simp
  · intro t w a b
    dsimp +zetaDelta only [g]
    rw [shift, add_div w, k, shift]
    push_cast
    rw [hc,hb, mul_sub (A:ZMod L) t, ← mul_assoc (A:ZMod L) d, hadL]
    ring_nf

def jfac (γ : SL(2,ℤ)) (τ : ℍ) : ℂ := γ 1 0 * τ + γ 1 1

theorem j_ne (γ : SL(2,ℤ)) (τ : ℍ) : jfac γ τ ≠ 0 := by
  rw [jfac, ← ModularGroup.denom_apply]
  exact denom_ne_zero _ _

theorem transform {v : ℕ} [NeZero v] (γ : SL(2,ℤ)) (τ : ℍ)
    (hc : (D:ℤ)*L ∣ γ 1 0) (hb : (v:ℤ) ∣ γ 0 1) (hs : s ≠ 0) (z : ℂ) :
    F (step v (γ • τ)) r s (z/jfac γ τ) / jfac γ τ =
      F (step v τ) ((γ 0 0 : ZMod L)*r) ((γ 0 0 : ZMod D)*s) z := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,hb⟩ := hb
  have hγ : jfac γ τ * (γ • τ : ℍ) = γ 0 0 * τ + γ 0 1 := by
    rw [coe_specialLinearGroup_apply]
    exact mul_div_cancel₀ _ (j_ne γ τ)
  have hv : (v:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne v
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  refine reframe r (d:=γ 1 1) (B:=D*b) (C:=L*c*v) ?_ ?_ ?_ ?_ ?_
    (step_pos ..) (step_pos ..) (j_ne γ τ) hs z
  · have h := γ.property
    rw [Matrix.det_fin_two, hc, hb] at h
    linear_combination h
  · simp
  · simp
  · rw [step, step, ← mul_div_assoc, hγ, hb]
    push_cast
    field_simp
  · rw [step, jfac, hc]
    push_cast
    field_simp

omit [NeZero L] in
private theorem jet_transform (hu : 0 < u.im) (hu' : 0 < u'.im) (hr : r ≠ 0)
    (hs : s ≠ 0)
    (h : ∀ z, F u' r s (z/J) / J = F u r s z)
    (j : ℕ) :
    (fun z => jet u' r s j (z/J) / J^(j+1)) =ᶠ[𝓝 (0:ℂ)] jet u r s j := by
  have A := strip_nhds (u:=u) (z:=0) (by simpa)
  have B : ∀ᶠ z in 𝓝 (0:ℂ), |(z/J).im| < u'.im :=
    (continuousAt_id.div_const J).eventually (strip_nhds (by simpa))
  induction j with
  | zero =>
    filter_upwards [A,B] with z hz hz'
    simpa [strip r s hs hz, strip r s hs hz', hr] using h z
  | succ j ih =>
    filter_upwards [A,B,ih.deriv] with z hz hz' hd
    have d := ((jet_deriv r s j hz').comp z ((hasDerivAt_id' z).div_const J)).div_const (J^(j+1))
    simp only [Function.comp_def] at d
    rw [d.deriv, (jet_deriv r s j hz).deriv] at hd
    apply mul_left_cancel₀ ω_ne
    rw [← hd, pow_succ _ (j+1)]
    ring

/-- Pure divisor moments are modular, uniformly in the residue pair away from zero. -/
theorem pureForm {r s : ZMod D} (hr : r ≠ 0) (hs : s ≠ 0) (j : ℕ) :
    IsForm (Gamma (2*D^2)) (j+1) (qsum 2 (moment r s 0 j)) := by
  have q := series r s j 2
  norm_num only [Nat.cast_ofNat] at q
  rw [← q.ext ((growth r s 0 j).qseries (by norm_num))]
  refine ⟨q.controlled (by norm_num) (growth ..), ?_⟩
  intro γ hγ
  obtain ⟨ha,hb,hc,-⟩ := Gamma_mem.mp hγ
  have ha' : (γ 0 0 : ZMod D) = 1 := by
    have f := ZMod.castHom (show D ∣ 2*D^2 by exact ⟨2*D, by ring⟩) (ZMod D)
    simpa using congrArg f ha
  have hb' : ((2:ℕ):ℤ) ∣ γ 0 1 := by
    apply dvd_trans _ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb)
    exact_mod_cast dvd_mul_right _ _
  have hc' : (D:ℤ)*D ∣ γ 1 0 := by
    apply dvd_trans _ ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc)
    rw [← pow_two]; exact_mod_cast dvd_mul_left _ _
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, zpow_neg, ← div_eq_mul_inv,
    ← Nat.cast_add_one, zpow_natCast]
  have h := transform r γ τ hc' hb' hs
  rw [ha', one_mul, one_mul] at h
  simpa only [zero_div,jfac] using (jet_transform r (step_pos ..) (step_pos ..) hr hs h j).self_of_nhds

private def polarForm (s : ZMod D) : ℍ → ℂ :=
  if s = 0 then 0 else fun τ => F (step 1 τ) (0:ZMod 1) s 0

private theorem slash (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 D) (s : ZMod D) :
    polarForm s ∣[(1:ℤ)] γ = polarForm ((γ 0 0 : ZMod D) * s) := by
  have hc := Gamma0_mem.mp hγ
  have u : IsUnit (γ 0 0 : ZMod D) := by
    refine isUnit_iff_exists_inv.mpr ⟨γ 1 1, ?_⟩
    have h := γ.property
    rw [Matrix.det_fin_two] at h
    simpa [hc] using congrArg (Int.cast (R:=ZMod D)) h
  rcases eq_or_ne s 0 with rfl|hs
  · simp [polarForm]
  rw [polarForm, polarForm, _root_.ite_eq_right hs, _root_.ite_eq_right (mt u.mul_right_eq_zero.mp hs)]
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, zpow_neg, zpow_one,
      ← div_eq_mul_inv]
  have c : (D:ℤ)*((1:ℕ):ℤ) ∣ γ 1 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
  simpa only [zero_div,mul_zero,jfac] using transform (v:=1) 0 γ τ c (by simp) hs 0

private theorem odd_polar (s : ZMod D) : polarForm (-s) = -polarForm s := by
  have h := slash (-1) (by simp [Gamma0_mem]) s
  have t : (((-1:SL(2,ℤ)) 0 0) : ZMod D) * s = -s := by simp
  rw [t] at h
  rw [← h]
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply]
  simp

private theorem expansion (k : ℤ) (hk : 2*k = D+1) (s : ZMod D) :
    let f := ((-D*(D+1)):ℂ) • polarForm s
    ∃ a : ℕ → ℤ, Controlled f ∧ QSeries 1 f (fun n => (a n : ℂ)) ∧
      ∀ n, (a n : ZMod D) = if n = 0 then s else 0 := by
  dsimp
  rcases eq_or_ne s 0 with rfl|hs
  · simp only [polarForm, _root_.ite_eq_left, smul_zero]
    refine ⟨0, .zero, ?_, by simp⟩
    simpa using! QSeries.zero (w:=1)
  rw [polarForm, _root_.ite_eq_right hs]
  have eq : (fun τ => F (step 1 τ) (0:ZMod 1) s 0) =
      (fun τ => jet (step 1 τ) (0:ZMod 1) s 0 0) + fun _ => ct s := by
    funext τ
    rw [strip _ s hs (by simpa using step_pos 1 τ), _root_.ite_eq_left rfl, h_zero]
    rfl
  rw [eq]
  have jetq := series (0:ZMod 1) s 0 1
  rw [Nat.cast_one] at jetq
  refine ⟨fun n => -D*(D+1)*imoment (0:ZMod 1) s 0 0 n +
    if n = 0 then (D+1)*s.val-D*k else 0,
    ((jetq.controlled zero_lt_one (growth ..)).add (.const _)).smul _, ?_, ?_⟩
  · convert (jetq.add (.const (ct s))).smul _ using 1
    funext n
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    rw [cast_imoment, mul_add _ (moment ..)]
    congr 1
    split
    · have h : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
      have hk' : (k:ℂ) = (D+1)/2 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact_mod_cast hk
      rw [ct,hk']
      field_simp
      ring
    · simp
  · intro n
    by_cases hn : n = 0 <;> simp [hn]

theorem auxiliary (D : ℕ) (hD : Odd D) :
    ∃ (g : ZMod D → ℍ → ℂ) (a : ZMod D → ℕ → ℤ),
      (∀ t, g (-t) = -g t) ∧
      (∀ (γ : SL(2,ℤ)), γ ∈ Gamma0 D → ∀ t, g t ∣[(1:ℤ)] γ = g (γ 0 0 * t)) ∧
      (∀ t, Controlled (g t)) ∧
      (∀ t, QSeries 1 (g t) (fun n => (a t n : ℂ))) ∧
      (∀ t n, (a t n : ZMod D) = if n = 0 then t else 0) := by
  obtain ⟨r,hr⟩ := hD
  have : NeZero D := ⟨by omega⟩
  choose a ca sa va using expansion (D:=D) (r+1) (by omega)
  refine ⟨_,a,?_,?_,ca,sa,va⟩
  · intro s; rw [odd_polar, smul_neg]
  · intro γ hγ s; rw [ModularForm.SL_smul_slash, slash γ hγ]

end Transform

theorem auxiliary4 :
    ∃ (f : ℍ → ℂ) (a : ℕ → ℤ), IsForm (Gamma 4) 1 f ∧
      QSeries 1 f (fun n => (a n : ℂ)) ∧
      ∀ n, (a n : ZMod 2) = if n = 0 then 1 else 0 := by
  let s : ZMod 4 := 1
  have hs : s ≠ 0 := by decide
  have eq : polarForm s =
      (fun τ => jet (step 1 τ) (0:ZMod 1) s 0 0) + fun _ => ct s := by
    rw [polarForm, _root_.ite_eq_right hs]
    funext τ
    rw [strip _ s hs (by simpa using step_pos 1 τ), _root_.ite_eq_left rfl, h_zero]
    rfl
  have j := series (0:ZMod 1) s 0 1
  rw [Nat.cast_one] at j
  have h : IsForm (Gamma 4) 1 ((4:ℂ) • polarForm s) := by
    refine ⟨?_, ?_⟩
    · rw [eq]
      exact ((j.controlled zero_lt_one (growth ..)).add (.const _)).smul _
    · intro γ hγ
      obtain ⟨ha,_,hc,_⟩ := Gamma_mem.mp hγ
      rw [ModularForm.SL_smul_slash, slash γ (Gamma0_mem.mpr hc), ha, one_mul]
  refine ⟨_, fun n => 4 * imoment (0:ZMod 1) s 0 0 n +
    if n = 0 then 1 else 0, h, ?_, ?_⟩
  · rw [eq]
    convert (j.add (.const (ct s))).smul _ using 1
    funext n
    have : ct s = 1/4 := by rw [ct, show s.val = 1 by decide]; norm_num
    by_cases hn : n = 0 <;> simp [hn,this]
    ring
  · intro n
    simp [show (4:ZMod 2)=0 by decide]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron
