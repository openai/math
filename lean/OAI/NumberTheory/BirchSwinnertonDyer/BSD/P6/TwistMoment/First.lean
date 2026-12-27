module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Arch
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Exact first moment: identity at one twist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

lemma Globe.compL_loft (G : Globe) (a b : ℝ) : Loft a b G.compL :=
  ⟨fun _ _ _ => G.diff_compL _, fun r =>
    let ⟨C,h⟩ := G.compL_rapid (|a|+|b|) r
    ⟨C,fun z u v => h z (abs_le.mpr
      ⟨by linarith [neg_abs_le a,abs_nonneg b],
       by linarith [le_abs_self b,abs_nonneg a]⟩)⟩⟩

namespace Setup
variable (s : Setup)

/-- Twists used in the moment proof. The second clause is for
nonzero frequencies; it includes exactness of the varying part q²
of the level (we need only the upper bound). -/
structure Panorama : Prop where
  spins (q : ℕ+) (hs : Squarefree q.val) (hc : q.Coprime s.M0) : ∃ t, s.Spins q t
  broad (q : ℕ+) (hs : Squarefree q.val) (hc : q.Coprime s.M0) (ψ : DirichletCharacter ℂ s.M0) :
    ∃ G : Globe, G.N ∣ s.M0^8*q^2 ∧ q^2 ∣ G.N ∧ G.Shadows s ∧
      ∀ p : Nat.Primes, (pp p).Coprime s.M0 →
      G.a (pp p) = s.L (pp p) * chi q p.val * ψ p.val ∧
      G.det p = (chi q p.val * ψ p.val)^2

def spoke (d n : ℕ+) : ℂ :=
  s.L n * chi d n * cexp (-(ht n : ℂ)/2)

def rayTerm (d n : ℕ+) : ℂ :=
  2 * s.spoke d n * s.W (ht n - ht d)

def first (d : ℕ+) : ℂ :=
  ∑' n : Hard s.M0, s.rayTerm d n.1

lemma spoke_cost : ∃ C, ∀ d n, Tab (2*s.spoke d n) C := by
  obtain ⟨C,h⟩ := s.growth 0.5 (by norm_num)
  refine ⟨‖(2:ℂ)‖+C,fun d n =>
    (tab_self _).mul ((((h n).mul (tab_chi ..)).mul (tab_exp _)).mono ?_)⟩
  simp
  linarith

private lemma ray_line (d n : ℕ+) :
    Line 2 (fun z => 2*s.spoke d n * pole s.j (damp s.loom (ht n - ht d)) z)
      (s.rayTerm d n) :=
  (s.W_line (by norm_num) _).scale _

lemma first_sum (d : ℕ+) :
    HasSum (fun n : Hard s.M0 => s.rayTerm d n.1) (s.first d) := by
  obtain ⟨C,h⟩ := s.spoke_cost
  obtain ⟨D,k⟩ := s.W_cost (x := 2) (by norm_num)
  have w : Summable (s.rayTerm d) := by
    refine ((pays_ht (-2) (by norm_num)).const_add (C+D+2*ht d)).summable fun n => ?_
    exact ((h d n).mul (k (ht n - ht d))).mono (by linarith)
  exact (w.subtype _).hasSum

/-- Doubled completed function, with the width b² and the inverse local factors. -/
def recover (b : ℕ+) (z : ℂ) :=
  s.globe.compL z * s.globe.cut b z * (2 * cexp (2*ht b*z))


private lemma recover_loft (b : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    Loft x 2 (s.recover b) := by
  obtain ⟨C,c⟩ := Globe.cut_tab zero_lt_one
  have k := (s.globe.compL_loft x 2).mul_poly (s.globe.cut b)
    (fun z _ _ => s.globe.diff_cut b z) (C+1*ht b) 0
      (fun z zl _ => by simpa using c s.globe b z (hx.trans zl))
  refine k.mul_poly _ (fun _ _ _ => by fun_prop) (‖(2:ℂ)‖ + 4*ht b) 0
    fun z _ zr => ((tab_self _).mul (tab_exp _)).mono ?_
  simp
  nlinarith [ht_nonneg b]

variable {s} {t : Setup} {q b : ℕ+}

private lemma Spins.term_sum (h : s.Spins q t) (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun n : Hard s.M0 =>
      s.L n.1 * chi (b^2*q) n.1 * cexp ((-1/2-z)*ht n.1))
      (t.globe.cut (b*s.M0) z * t.globe.std z) := by
  classical
  apply (mask_hard (f := fun n => s.L n * chi (b^2*q) n * cexp ((-1/2-z)*ht n))).mp
  refine (mask_hard.mpr (t.globe.cut_sum _ hz)).congr_fun fun n => ?_
  simp only [mask,cp_mul₂,Globe.term,globe_a,h.coeff]
  by_cases hb : n.Coprime b
  · simp [hb,sq_mul_chi hb]
  · have e : chi (b^2*q) n = 0 := by
      rw [← not_ne_iff,chi_ne,cp_mul₂,cp_sq₂]
      simp [hb]
    simp [e,hb]

private lemma Spins.contour_sum (h : s.Spins q t) (hd : s.Good (b^2*q)) (z : ℂ) (hz : z.re = 2) :
    HasSum (fun n : Hard s.M0 =>
      2 * s.spoke (b^2*q) n.1 *
        pole s.j (damp s.loom (ht n.1 - ht (b^2*q))) z)
      (pole s.j (t.recover b) z) := by
  have cp := cp_sq₁.mp (cp_mul₁.mp (hd.cp s.pm)).1
  let k := (2 * s.loom z * cexp ((ht (b^2*q) : ℂ)*z)) / z^(1+s.j)
  have e : t.globe.cut (b*s.M0) z * t.globe.std z * k =
      pole s.j (t.recover b) z := by
    rw [pole,recover,t.globe.compL_eq (by linarith),t.globe.cut_mul cp,
      globe_N,h.level,scale_sq, ← one_mul (_ / z^(1+s.j))]
    conv => rhs; lhs; rw [← h.restore (split_down hd) (z:=z) (by linarith)]
    unfold k loom
    rw [sq,ht_mul,ht_mul,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_add]
    rw [show z * ((scale s.N : ℂ)+ht q) = scale s.N*z + ht q * z by ring,
      show ((ht b : ℂ)+ht b+ht q)*z = 2*ht b*z + ht q*z by ring,
      Complex.exp_add,Complex.exp_add]
    ring
  rw [← e]
  refine ((h.term_sum z (by linarith)).mul_right k).congr_fun fun n => ?_
  unfold k spoke pole damp
  rw [Complex.ofReal_sub,
    show -((ht n.1:ℂ)-ht (b^2*q))*z = -z*ht n.1 + ht (b^2*q)*z by ring,Complex.exp_add,
    show (-1/2-z)*(ht n.1:ℂ) = -(ht n.1:ℂ)/2 + -z*ht n.1 by ring,Complex.exp_add]
  ring

lemma Spins.recovered (h : s.Spins q t) (hd : s.Good (b^2*q)) {x : ℝ} (hx : 0 < x) (xu : x ≤ 2) :
    Line x (pole s.j (t.recover b)) (s.first (b^2*q)) := by
  have f := ((t.recover_loft b hx.le).float.pole_pos hx (j:=s.j))
  refine ⟨(f.line le_rfl xu).1,(f.slide xu).trans ?_⟩
  refine HasSum.unique ?_ (s.first_sum _)
  obtain ⟨C,c⟩ := s.spoke_cost
  obtain ⟨D,d⟩ := (s.loom_loft (by norm_num)).cost (x:=2) (by norm_num) s.j
  refine (((pays_ht (-2) (by norm_num)).const_add (C+D+2*ht (b^2*q))).sub _).scan_sum
    (fun n => s.ray_line _ n.1) (h.contour_sum hd) fun n z hz =>
      ((c _ n.1).mul (d (ht n.1 - ht (b^2*q)) z hz)).mono ?_
  linarith

theorem Spins.jet (h : s.Spins q t) (hq : s.Good q) :
    t.globe.std 0 = (if s.j = 0 then s.first q else 0) ∧
    (s.j = 1 → deriv t.globe.std 0 = s.first q) := by
  have F := (t.globe.compL_loft (-2) 2).float
  have r := h.recovered (b:=1) (by simpa) (x:=2) (by norm_num) le_rfl
  rw [one_pow,one_mul] at r
  have p (z) : t.globe.compL (-z) = (-1)^s.j * t.globe.compL z := by
    rw [compL_neg,h.sign, good_sign hq]
  have m : s.first q = if s.j = 0 then t.globe.compL 0 else deriv t.globe.compL 0 := by
    rw [← F.mirror (by norm_num) s.cases_j p]
    refine r.unique (((F.line_pole (by norm_num) le_rfl (by norm_num)).scale _).congr fun z _ => ?_)
    simp [pole,recover]
    ring
  rw [m]
  rcases s.cases_j with j|j
  · simp [j,Globe.std]
  · have e := p 0
    rw [neg_zero,j,pow_one] at e
    have z : t.globe.compL 0 = 0 := by linear_combination e/2
    rw [j,_root_.ite_eq_right one_ne_zero,_root_.ite_eq_right one_ne_zero]
    refine ⟨by simp [Globe.std,z],fun _ => ?_⟩
    have D : Differentiable ℂ (fun z => (Complex.Gamma (1+z))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_const _ |>.add differentiable_id)
    unfold Globe.std
    rw [deriv_fun_mul (by fun_prop) (t.globe.diff_compL _)]
    simp [z]

end Setup

/-! ## Smooth weight and aggregate interfaces -/

open MeasureTheory ContDiff
open scoped Classical

/-- Smooth, nonnegative nonzero, supported in [1,e]. -/
structure Weight where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg (x) : 0 ≤ f x
  supp {x} : f x ≠ 0 → x ∈ Set.Icc 1 (rexp 1)
  pos : 0 < ∫ x, f x

namespace Weight

variable (Φ : Weight)

def mell (z : ℂ) : ℂ :=
  ∫ x : ℝ, (Φ.f x : ℂ) * cexp (z * (Real.log x : ℝ))

lemma mell_zero : Φ.mell 0 = ((∫ x, Φ.f x : ℝ) : ℂ) := by
  simp only [mell,zero_mul,Complex.exp_zero,mul_one,integral_complex_ofReal]

lemma compact : HasCompactSupport Φ.f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => Φ.supp)

lemma cont : Continuous Φ.f := Φ.smooth.continuous


lemma cost : ∃ C, ∀ x, Tab (Φ.f x) C := by
  obtain ⟨C,h⟩ := Φ.compact.exists_bound_of_continuous Φ.cont
  exact ⟨C,fun x => by rw [Tab,Complex.norm_real]; exact (h x).trans (le_fee _)⟩

lemma packet_smooth (z : ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ => (Φ.f x : ℂ) * cexp (z * (Real.log x : ℝ))) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    refine contDiffAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds zero_lt_one] with y hy
    have : Φ.f y = 0 := by_contra fun ne => hy.not_ge (Φ.supp ne).1
    simp [this]
  · have := Φ.smooth
    change ContDiffAt ℝ ∞ (fun x => Complex.ofRealCLM (Φ.f x) *
      cexp (z * Complex.ofRealCLM (Real.log x))) x
    fun_prop (disch := assumption)

private lemma packet_cost (p : ℝ) :
    ∃ C, ∀ z : ℂ, z.re ≤ p → ∀ x,
      Tab ((Φ.f x : ℂ) * cexp (z * (Real.log x : ℝ))) (C - 1 * |x|) := by
  obtain ⟨C,hC⟩ := Φ.cost
  refine ⟨C + |p| + rexp 1, fun z hz x => ?_⟩
  by_cases hx : Φ.f x = 0
  · simpa only [hx,Complex.ofReal_zero,zero_mul] using tab_zero _
  refine ((hC x).mul (tab_exp _)).mono ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  obtain ⟨l,r⟩ := Φ.supp hx
  have pos : 0 < x := lt_of_lt_of_le zero_lt_one l
  rw [abs_of_pos pos]
  linarith [mul_le_mul (hz.trans (le_abs_self _))
    ((Real.log_le_iff_le_exp pos).mpr r) (Real.log_nonneg l) (abs_nonneg p)]

lemma diff : Differentiable ℂ Φ.mell := by
  intro z
  obtain ⟨C,hC⟩ := Φ.packet_cost (z.re+1)
  refine integral_diff zero_lt_one C ?_
  filter_upwards [Complex.continuous_re.continuousAt (x := z) |>.eventually
    (gt_mem_nhds (lt_add_one _))] with w hw
  exact ⟨(Φ.packet_smooth w).continuous,fun x => ⟨by fun_prop,hC w hw.le x⟩⟩

lemma mell_cost (p : ℝ) : ∃ C, ∀ z : ℂ, z.re ≤ p → Tab (Φ.mell z) C := by
  obtain ⟨C,hC⟩ := Φ.packet_cost p
  exact ⟨_,fun z hz => tab_integral zero_lt_one C (hC z hz)⟩

end Weight

namespace Setup
variable (s : Setup)

/-- The packet of summation parameters in a log-unit interval, split and
divisible by a given square. -/
def mass (X : ℝ) (a : ℕ+) : Finset ℕ+ :=
  (Finset.Iic ⟨⌈rexp (X+1)⌉₊,by positivity⟩).filter fun d =>
    a^2 ∣ d ∧ (d : ZMod s.M0) = s.κ ∧ X ≤ ht d ∧ ht d ≤ X+1

lemma mem_mass (X : ℝ) (a d : ℕ+) :
    d ∈ s.mass X a ↔
    a^2 ∣ d ∧ (d : ZMod s.M0) = s.κ ∧ X ≤ ht d ∧ ht d ≤ X+1 := by
  rw [mass, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  have b := Real.exp_le_exp.mpr h.2.2.2
  rw [exp_ht] at b
  exact Nat.cast_le.mp (b.trans (Nat.le_ceil _))

/-- Main object of the asymptotic (already divided by exp X). -/
def dawnMoment (s : Setup) (Φ : Weight) (X : ℝ) :=
  (∑ d ∈ (s.mass X 1).filter (fun d => Squarefree d.val),
    s.first d * Φ.f (rexp (ht d - X))) * cexp (-(X : ℂ))

def dawnSlice (s : Setup) (Φ : Weight) (X : ℝ) (a : ℕ+) :=
  (∑ d ∈ s.mass X a, s.first d * Φ.f (rexp (ht d - X))) * cexp (-(X : ℂ))

/-! ## Interfaces for the three pieces -/


def Tail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C, ∀ (X : ℝ), 0 ≤ X → ∀ I : Finset (ℕ+ × ℕ+),
    (∀ i ∈ I, i.1^2 ∣ i.2 ∧ s.Good i.2 ∧ X/12 < ht i.1 ∧ X ≤ ht i.2 ∧ ht i.2 ≤ X+1) →
    ∑ i ∈ I, ‖s.first i.2‖ ≤ rexp (C + (11/12+ε)*X)

open MeasureTheory
open scoped Classical ComplexOrder

def Hzero (Φ : Weight) (t : ℝ) :=
  ∫ y : ℝ, (Φ.f y : ℂ) * s.W (t - Real.log y)

def bill (a m : ℕ+) : ℂ :=
  if m.Coprime a then m.val.totient / (m : ℂ) else 0

def zeroSlice (Φ : Weight) (X : ℝ) (a : ℕ+) : ℂ :=
  (2 / s.M0) * cexp (-2 * ht a) *
    ∑' m : Hard s.M0, s.L (m.1^2) * bill a m.1 * cexp (-(ht m.1 : ℂ)) *
      s.Hzero Φ (2 * ht m.1 - X)

def Side : Prop :=
  ∀ (Φ : Weight) (ε : ℝ), 0 < ε → ∃ C, ∀ (X : ℝ), 0 ≤ X → ∀ (a : ℕ+),
    a.Coprime s.M0 → ht a ≤ X/12 →
    Tab (s.dawnSlice Φ X a - s.zeroSlice Φ X a)
      (C + (-1/2+ε)*X + 2 * ht a)

/-- Density product and the series 𝒟(s). -/
structure Ocean where
  A : ℂ
  p : ℕ+ → ℂ
  merge (m : ℕ+) (hm : m.Coprime s.M0) :
    HasSum (fun a : Hard s.M0 => mob a.1 * cexp (-2 * ht a.1) * bill a.1 m) (A*p m)
  cheap (m) : ‖p m‖ ≤ 1
  D : ℂ → ℂ
  posA : 0 < A
  posD : 0 < D 1
  series (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun m : Hard s.M0 => s.L (m.1^2) * cexp (-z*ht m.1) * p m.1) (D z)
  diff (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ D z
  poly (l r : ℝ) (hl : 1/2 < l) :
    ∃ C R, ∀ z : ℂ, l ≤ z.re → z.re ≤ r → Tab (D z) (C + R * wind z.im)

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
