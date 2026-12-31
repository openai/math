module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Sharp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierOffset

/-!
# The qualitative defect functional

An observable is a matrix-valued symbol of degree zero on punctured
phase space with 24 derivatives. Along a weakly null sequence at
level 0, `defect` is a positive functional of observables.
Its value is the limit of the microlocal energy against any symbol
with that principal limit.

Here is the organization.

* Principal limits via Spot tests; compatibility with the PDO calculus
  and the construction by finite-order regularization.
* Energy against an order-zero symbol always has a finite limit. We show
  nonnegativity of that limit whenever the principal limit exists and
  has nonnegative real form on punctured phase space. Indeed, for each
  standard ε > 0, add ε times identity and a finite multiple of a fixed
  positive order-minus-one weight. This achieves global positivity,
  so we can use sharp Gårding. The lower-order correction does not
  contribute.
* Therefore energy limits depend only on the principal limit. Evaluate on
  a regularized symbol to identify them with defect.
* Transfer of defect through rectangular operators here covers general
  order and Sobolev level via normalization, still using degree-zero tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat WeylNotation

@[expose] public section
noncomputable section

open PDO Ray Torus
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Principal limits -/

/-- Symbol with a principal limit in the regular cosphere class.
No homogeneity or expansion required for the input symbols. -/
structure Principal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ)
    (a : ℋ (Symb d E)) (a₀ : Symb d E) : Prop where
  sym : plan.S m 1 a
  cos : Cos 24 m a₀
  asym : Asym m a a₀

variable {m : ℝ}

open Filter

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℋ (Symb d E)} {a₀ : Symb d E}

theorem Cos.cut {k : ℕ∞} (ha : Cos k m a₀) : bridge.raw.S m 1 (cosCut a₀) k := /-impl-/ by
  have g := ((ha.fixed Set.univ).lower (zero_add k).le).cut_periodic one_pos (fun _ => rfl)
  exact g.eval 0 (Ev.all trivial)

theorem principal_iff : Principal m a a₀ ↔
    plan.S m 1 a ∧ Cos 24 m a₀ ∧ ∀ p : Spot d, p.Shows m (a p.z) (a₀ p.q) := /-impl-/
  ⟨fun h => ⟨h.sym, h.cos, h.cos.asym_iff.mp h.asym⟩,
    fun h => ⟨h.1, h.2.1, h.2.1.asym_iff.mpr h.2.2⟩⟩

theorem Principal.shows (ha : Principal m a a₀) (p : Spot d) : p.Shows m (a p.z) (a₀ p.q) :=
  (principal_iff.mp ha).2.2 p

theorem principal_lower {n : ℝ} (ha : plan.S n 1 a) (h : n < m) : Principal m a 0 := /-impl-/
  principal_iff.mpr ⟨ha.order h.le, Cos.zero, fun p => p.shows_symbol ha h⟩

theorem principal_of_rep {raw : ℋ (Symb d E)} {r : ℕ} (hr : 0 < r)
    (ha : bridge.Rep r m 1 raw a) (hc : Cos 24 m a₀) (hl : Asym m raw a₀) :
    Principal m a a₀ := /-impl-/
  principal_iff.mpr ⟨ha.smooth, hc,
    fun p => (hc.asym_iff.mp hl p).of_sub (p.shows_rep ha hr)⟩

theorem Cos.principal [CompleteSpace E] (ha : Cos 24 m a₀) :
    Principal m (obsSymbol a₀) a₀ := /-impl-/ by
  have g : bridge.Rep 20 m 1 (cosCut a₀) (obsSymbol a₀) :=
    Bridge.rep_regularize (ha.lower (by decide)).cut
  exact principal_of_rep (by decide) g ha ((ha.fixed Set.univ).cut_asym isOpen_univ
    (t := 0) tendsto_const_nhds trivial)

theorem Principal.add {b : ℋ (Symb d E)} {b₀ : Symb d E}
    (ha : Principal m a a₀) (hb : Principal m b b₀) :
    Principal m (a+b) (a₀+b₀) := /-impl-/
  principal_iff.mpr ⟨ha.sym.add hb.sym, ha.cos.add hb.cos,
    fun p => (ha.shows p).add (hb.shows p)⟩

theorem Principal.sub {b : ℋ (Symb d E)} {b₀ : Symb d E}
    (ha : Principal m a a₀) (hb : Principal m b b₀) :
    Principal m (a-b) (a₀-b₀) := /-impl-/
  principal_iff.mpr ⟨ha.sym.sub hb.sym, ha.cos.sub hb.cos,
    fun p => (ha.shows p).sub (hb.shows p)⟩

theorem Principal.map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : Principal m a a₀) (L : E →L[ℝ] F) :
    Principal m (fun z => L (a z)) (fun z => L (a₀ z)) := /-impl-/
  principal_iff.mpr ⟨ha.sym.map L, ha.cos.clm L, fun p => (ha.shows p).clm L⟩

theorem Principal.const_smul (ha : Principal m a a₀) (c : ℝ) :
    Principal m (c • a) (c • a₀) := /-impl-/
  ha.map (c • ContinuousLinearMap.id ℝ E)

theorem principal_const (v : E) : Principal (d := d) 0 (fun _ => v) (fun _ => v) := /-impl-/
  principal_iff.mpr ⟨Plan.S.const v, Cos.const v,
    fun _ => Spot.Shows.at_zero.mpr tendsto_const_nhds⟩

end

section
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {a₀ : Symb d (Matrix ι κ ℂ)}

theorem Principal.ct (ha : Principal m a a₀) : Principal m
    (fun z => (a z).conjTranspose) (fun z => (a₀ z).conjTranspose) := /-impl-/
  principal_iff.mpr ⟨ha.sym.conjTranspose, ha.cos.conjTranspose, fun p => (ha.shows p).ct⟩

theorem Spot.shows_compM {ν : Type} [Fintype ν] {n τ : ℝ}
    {b : ℋ (Symb d (Matrix κ ν ℂ))}
    {x : Matrix ι κ ℂ} {y : Matrix κ ν ℂ}
    (p : Spot d) (ha : plan.S m 1 a) (hb : plan.S n 1 b)
    (hx : p.Shows m (a p.z) x) (hy : p.Shows n (b p.z) y) :
    p.Shows (m+n) (compM τ a b p.z) (x * y) := /-impl-/ by
  have h : plan.S (m+n-(@plan d).gain) 1
      (fun z => compM τ a b z - a z * b z) := by
    simpa [compRemM, compTerm] using! ha.compRemM hb τ 1
  exact (hx.mm hy).of_sub (p.shows_symbol h (sub_lt_self _ plan.gain_pos))

theorem Principal.compM {ν : Type} [Fintype ν] {n : ℝ}
    {b : ℋ (Symb d (Matrix κ ν ℂ))} {b₀ : Symb d (Matrix κ ν ℂ)}
    (ha : Principal m a a₀) (hb : Principal n b b₀) (τ : ℝ) :
    Principal (m+n) (compM τ a b) (fun z => a₀ z * b₀ z) := /-impl-/ by
  refine principal_iff.mpr ⟨?_, ha.cos.mm hb.cos,
    fun p => p.shows_compM ha.sym hb.sym (ha.shows p) (hb.shows p)⟩
  simpa only [one_mul] using ha.sym.compM hb.sym τ

theorem Principal.rebaseM (ha : Principal m a a₀) (τ : ℝ) :
    Principal m (rebaseM τ a) a₀ := /-impl-/ by
  refine principal_iff.mpr ⟨ha.sym.rebaseM τ, ha.cos, fun p => ?_⟩
  have h : plan.S (m-(@plan d).gain) 1 (PDO.rebaseM τ a - a) := by
    simpa [rebaseRemM, rebaseTerm] using! ha.sym.rebaseRemM τ 1
  exact (ha.shows p).of_sub (p.shows_symbol h (sub_lt_self _ plan.gain_pos))

end

theorem principal_weight [DecidableEq ι] (m : ℝ) :
    Principal (d := d) m (fun z => br z.2 ^ m • (1 : EndMat ι)) (fun z => freq z ^ m • 1) := /-impl-/ by
  refine principal_iff.mpr ⟨(plan.strong_weightM ι m).sy, ?_, fun p => ?_⟩
  · simpa only [add_zero] using
      (cos_freq_rpow (d := d) (k := 24) m).smul (Cos.const (1 : EndMat ι))
  · have h : p.Shows 0 1 (1 : EndMat ι) :=
      Spot.Shows.at_zero.mpr tendsto_const_nhds
    simpa only [p.freq_q, Real.one_rpow, add_zero] using! (p.shows_weight m).smul h

/-! ## Energy algebra -/

variable {u : ℋ (V d ι)}

theorem has_plan {s : ℝ} (hu : Ev ((H d ι).Has s u)) :
    Ev (((torR d (@plan d).R).pi ι).Has s u) := /-impl-/ by
  evt [hu]
  rwa [show (@plan d).R = 1 from rfl, torR_one]

section
variable {x y z : V d ι} {s t : ℝ}

theorem abs_rpair_bd {a b : ℝ} (hx : (H d ι).Bd s x a) (hy : (H d ι).Bd t y b)
    (hs : 0 ≤ s+t) : |rpair x y| ≤ a*b := /-impl-/ by
  rw [rpair_eq hx.has hy.has hs]
  exact (Complex.abs_re_le_norm _).trans (hx.pair_norm_le (hy.lower (neg_le_iff_add_nonneg'.mpr hs)))

theorem rpair_add (hx : (H d ι).Has s x) (hy : (H d ι).Has t y)
    (hz : (H d ι).Has t z) (hs : 0 ≤ s+t) :
    rpair x (y+z) = rpair x y + rpair x z := /-impl-/ by
  have h := neg_le_iff_add_nonneg'.mpr hs
  rw [rpair_eq hx (hy.add hz) hs, rpair_eq hx hy hs, rpair_eq hx hz hs,
    hx.pair_add_right (hy.lower h) (hz.lower h), Complex.add_re]

theorem rpair_sub (hx : (H d ι).Has s x) (hy : (H d ι).Has t y)
    (hz : (H d ι).Has t z) (hs : 0 ≤ s+t) :
    rpair x (y-z) = rpair x y - rpair x z := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← rpair_add hx (hy.sub hz) hz hs, sub_add_cancel]

end

theorem rpair_smul (c : ℝ) (x y : V d ι) : rpair x (c • y) = c * rpair x y := /-impl-/ by
  unfold rpair
  have e i k : starRingEnd ℂ (x i k) * (c • y) i k =
      c * (starRingEnd ℂ (x i k) * y i k) := by simp [mul_left_comm]
  simp_rw [e, tsum_mul_left, ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem rpair_self {x : V d ι} (hx : (H d ι).Has 0 x) :
    rpair x x = (H d ι).norm 0 x ^ 2 := /-impl-/ by
  have h := (H d ι).pair_inner ((H d ι).pack 0 x) ((H d ι).pack (-0) x)
  rw [neg_zero, hx.pack_val, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map, hx.pack_norm] at h
  rw [rpair_eq hx hx (by simp), h]
  simp [sq]

section
variable {s t : ℝ} {v : ℋ (V d ι)}

theorem Small.conv_rpair (hu : Small (H d ι) s u)
    (hv : ∃ C, Ev ((H d ι).Bd t v C)) (hs : 0 ≤ s+t) : Conv (rpair u v) 0 := /-impl-/ by
  obtain ⟨C, h⟩ := hv
  have h₁ : Ev (‖rpair u v‖ ≤ (H d ι).norm s u * C) := by
    evt [hu.has, h] with a b
    exact abs_rpair_bd a.bd b hs
  apply squeeze_zero_norm' h₁
  simpa using hu.norm.mul_const C

theorem Weak.conv_rpair (hu : Weak (H d ι) s u) (hv : Weak (H d ι) t v)
    (hs : 0 ≤ s+t) : Conv (rpair u v) (std (rpair u v)) := /-impl-/ by
  obtain ⟨C, a⟩ := hu.bd
  obtain ⟨D, b⟩ := hv.bd
  apply cv_finite (C := C*D)
  evt [a, b]
  exact abs_rpair_bd a b hs

end

section
variable {s t : ℝ} {v : ℋ (V d κ)} {a : ℋ (Symb d (Matrix κ ι ℂ))}

theorem has_opM (ha : plan.S m 1 a) (τ : ℝ) (hu : Ev ((H d ι).Has s u)) :
    Ev ((H d κ).Has (s-m) (opM τ a u)) := /-impl-/ by
  obtain ⟨_, g⟩ := opM_std_bound ha τ s
  evt [g, hu]
  exact g.has hu

theorem rpair_opM (ha : plan.S m 1 a) (τ : ℝ)
    (hu : Ev ((H d ι).Has s u)) (hv : Ev ((H d κ).Has t v)) (hs : m ≤ s+t) :
    Ev (rpair v (opM τ a u) = rpair (opM (1-τ) (fun z => (a z).conjTranspose) v) u) := /-impl-/ by
  evt [ha.opM_pair τ (has_plan hu) (has_plan hv) hs, has_opM ha τ hu,
    has_opM ha.conjTranspose (1-τ) hv, hu, hv] with e h k hu hv
  rw [rpair_eq hv h (by linarith only [hs]), rpair_eq k hu (by linarith only [hs])]
  exact congrArg Complex.re e

end

theorem energy_one [DecidableEq ι] {x : V d ι} (hx : (H d ι).Has 0 x) :
    energy 1 x = (H d ι).norm 0 x ^ 2 := /-impl-/ by
  rw [energy, opM_one, rpair_self hx]

theorem energy_smul (c : ℝ) (a : Symb d (EndMat ι)) (x : V d ι) :
    energy (c • a) x = c * energy a x := /-impl-/ by
  rw [energy, ← Complex.coe_smul, opM_smul_left, Complex.coe_smul, rpair_smul]
  rfl

section
variable {a b : ℋ (Symb d (EndMat ι))} {s : ℝ}

theorem energy_add (ha : plan.S m 1 a) (hb : plan.S m 1 b)
    (hu : Ev ((H d ι).Has s u)) (hs : m ≤ s+s) :
    Ev (energy (a+b) u = energy a u + energy b u) := /-impl-/ by
  evt [ha.opM_add_left hb (1/2) (has_plan hu), has_opM ha (1/2) hu, has_opM hb (1/2) hu, hu]
    with e h k hu
  unfold energy
  rw [e, rpair_add hu h k (by linarith only [hs])]

theorem Weak.conv_energy (hu : Weak (H d ι) 0 u) (ha : plan.S 0 1 a) :
    Conv (energy a u) (std (energy a u)) := /-impl-/
  hu.conv_rpair (hu.opM ha (1/2)) (by simp)

end

/-! ## Positivity -/

section
variable (A B : EndMat ι) (x : ι → ℂ)

theorem rform_zero : rform 0 x = 0 := /-impl-/ by simp [rform]

theorem rform_add : rform (A + B) x = rform A x + rform B x := /-impl-/ by
  simp [rform, Matrix.add_mulVec, dotProduct_add]

theorem rform_sub : rform (A - B) x = rform A x - rform B x := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← rform_add, sub_add_cancel]

theorem rform_smul (c : ℝ) : rform (c • A) x = c * rform A x := /-impl-/ by
  simp [rform, Matrix.smul_mulVec, dotProduct_smul]

theorem rform_vec_smul (c : ℝ) : rform A (c • x) = c ^ 2 * rform A x := /-impl-/ by
  rw [rform, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp [rform, sq, mul_assoc]

theorem continuous_rform :
    Continuous (fun p : EndMat ι × (ι → ℂ) => rform p.1 p.2) := /-impl-/ by
  unfold rform
  fun_prop

variable [DecidableEq ι]

theorem rform_one : rform 1 x = ∑ i, ‖x i‖^2 := /-impl-/ by
  simp [rform, dotProduct, Complex.re_sum, Complex.conj_mul', sq]

theorem rform_one_nonneg : 0 ≤ rform 1 x := /-impl-/ by rw [rform_one]; positivity

theorem rform_one_pos (hne : x ≠ 0) : 0 < rform 1 x := /-impl-/ by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [rform_one]
  exact Finset.sum_pos' (by intros; positivity) ⟨i, Finset.mem_univ _, by positivity⟩

end

open scoped Matrix in
theorem rform_pull (A : Matrix ι κ ℂ) (B : EndMat ι) (v : κ → ℂ) :
    rform (A.conjTranspose * B * A) v = rform B (A *ᵥ v) := /-impl-/ by
  rw [rform, rform, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

-- begin internal

private theorem uniform_nat {X : Type} {p : ℋ (X → Prop)} (q : ℋ (ℕ → X → Prop))
    (hm : ∀ [Cur] i j x, i ≤ j → q i x → q j x)
    (h : ∀ x : ℋ X, Ev (p x) → ∃ i, Ev (q i x)) :
    ∃ i, Ev (∀ x, p x → q i x) := by
  obtain ⟨i, hi⟩ := Sat.uniform (Sat.ev p) (Q := fun i x => Ev (q i x))
    (fun i => (Sat.ev (fun x => ¬ q i x)).iff (fun _ => Ev.not_iff))
    (fun _ _ _ le g => g.mono fun b => hm _ _ _ le b)
    h
  exact ⟨i, Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (hi x)⟩

section
variable [DecidableEq ι] {a : ℋ (Symb d (EndMat ι))} {a₀ : Symb d (EndMat ι)}

/-- At a hyper-phase point with infinite frequency, ε I already suffices
for positivity. At finite frequency we can pay with the order-minus-one term. -/
private theorem repair_at (ha : Principal 0 a a₀)
    (h : ∀ z : Phase d, z.2 ≠ 0 → ∀ x, 0 ≤ rform (a₀ z) x)
    {ε : ℝ} (hε : 0 < ε) (z : ℋ (Phase d)) (x : ℋ (ι → ℂ)) (hx : Ev (‖x‖ = 1)) :
    ∃ n : ℕ, Ev (0 ≤ rform (a z) x + ε * rform 1 x + n * ((br z.2)⁻¹ * rform 1 x)) := by
  have hx' := cv_finite (hx.mono fun g => g.le)
  have hp : 0 < rform 1 (std x) := by
    have ne := tendsto_nhds_unique hx'.norm (tendsto_const_nhds.congr' (hx.mono (fun g => g.symm)))
    exact rform_one_pos _ (norm_pos_iff.mp (ne.symm ▸ one_pos))
  have form {A : ℋ (EndMat ι)} {L} (hc : Conv A L) :
      Conv (rform A x) (rform L (std x)) :=
    (continuous_rform.continuousAt.tendsto.comp (hc.prodMk_nhds hx') :)
  have hy : Conv (rform 1 x) (rform 1 (std x)) := form tendsto_const_nhds
  have conv {L : EndMat ι} (hc : Conv (a z) L) :
      Conv (rform (a z) x + ε * rform 1 x) (rform L (std x) + ε * rform 1 (std x)) :=
    (form hc).add (hy.const_mul ε)
  rcases Spot.finite_or_spot @z with ⟨ξ, hξ⟩ | ⟨p, rfl⟩
  · have hc := (continuous_br.continuousAt.tendsto.comp hξ).inv₀ (br_pos _).ne'
    have hL : Conv (a z) (std (a z)) := by
      obtain ⟨C, g⟩ := ha.sym.val z
      simp only [Real.rpow_zero, abs_one, mul_one] at g
      exact cv_finite g
    obtain ⟨n, hn⟩ := exists_lt_nsmul (mul_pos (inv_pos.mpr (br_pos ξ)) hp)
      (- (rform (std (a z)) (std x) + ε * rform 1 (std x)))
    rw [nsmul_eq_mul] at hn
    exact ⟨n, ((conv hL).add ((hc.mul hy).const_mul _)).eventually
      (le_mem_nhds (neg_lt_iff_pos_add'.mp hn))⟩
  · use 0
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (conv (Spot.Shows.at_zero.mp (ha.shows p))).eventually
      (le_mem_nhds (add_pos_of_nonneg_of_pos (h _ p.ne _) (mul_pos hε hp)))

private theorem repair (ha : Principal 0 a a₀)
    (h : ∀ z : Phase d, z.2 ≠ 0 → ∀ x, 0 ≤ rform (a₀ z) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, Ev (∀ z x, 0 ≤ rform ((a + ε • 1 + C • weightM ι 1 (-1) : Symb d (EndMat ι)) z) x) := by
  obtain ⟨n, hn⟩ := uniform_nat (p := fun w : Phase d × (ι → ℂ) => ‖w.2‖ = 1)
    (fun n w => 0 ≤ rform (a w.1) w.2 + ε * rform 1 w.2 + n * ((br w.1.2)⁻¹ * rform 1 w.2))
    (fun _ _ _ le good => good.trans (by
      gcongr
      exact mul_nonneg (inv_nonneg.mpr (br_pos _).le) (rform_one_nonneg _)))
    (fun w => repair_at ha h hε w.1 w.2)
  refine ⟨n, ?_⟩
  evt [hn]
  intro z x
  let B := (a + ε • 1 + (n:ℝ) • weightM ι 1 (-1) : Symb d (EndMat ι)) z
  have hb y (hy : ‖y‖ = 1) : 0 ≤ rform B y := by
    simp only [B, Pi.add_apply, Pi.smul_apply, Pi.one_apply, weightM, rform_add, rform_smul]
    change 0 ≤ _ + (n:ℝ) * ((br z.2)^(-1:ℝ) * _)
    rw [Real.rpow_neg (br_pos _).le, Real.rpow_one]
    exact hn (z, y) hy
  by_cases h0 : x = 0
  · simp [h0, rform]
  · have hp := norm_pos_iff.mpr h0
    have g := hb (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne'])
    rw [rform_vec_smul] at g
    exact nonneg_of_mul_nonneg_right g (by positivity)

end

section
variable {a b : ℋ (Symb d (EndMat ι))} {x y : ℝ}
  {a₀ b₀ : Symb d (EndMat ι)}

/-- Evaluation of the limiting energy. -/
private structure Limit (u : ℋ (V d ι)) (a : ℋ (Symb d (EndMat ι)))
    (a₀ : Symb d (EndMat ι)) (x : ℝ) : Prop where
  weak : Weak (H d ι) 0 u
  principal : Principal 0 a a₀
  conv : Conv (energy a u) x

private theorem Limit.nonneg (h : Limit u a a₀ x)
    (hp : Ev (∀ z v, 0 ≤ rform (a z) v)) : 0 ≤ x := by
  have hu := h.weak
  have sy := h.principal.sym
  obtain ⟨C, ⟨B, g⟩, hc⟩ := sy.gardingM (1/2) hp
  simp only [abs_one, mul_one] at g
  have hC := cv_finite g
  let j := (0 - (@plan d).gain)/2
  have hj : j < 0 := div_neg_of_neg_of_pos (sub_neg.mpr plan.gain_pos) (by norm_num)
  have hl : Conv (-C * ((H d ι).norm j u)^2) 0 := by
    simpa using hC.neg.mul ((hu.small hj).norm.pow 2)
  have e : Ev (-C * ((H d ι).norm j u)^2 ≤ energy a u) := by
    evt [hc, hu.has, (hu.opM sy (1/2)).has] with hc hu hw
    rw [show (@plan d).R = 1 from rfl, torR_one, zero_div] at hc
    rw [energy, rpair_eq hu hw (by simp)]
    exact hc.2 _ hu
  exact le_of_tendsto_of_tendsto hl h.conv e

private theorem Limit.add (h : Limit u a a₀ x) (k : Limit u b b₀ y) :
    Limit u (a+b) (a₀+b₀) (x+y) := by
  refine ⟨h.weak, h.principal.add k.principal, (h.conv.add k.conv).congr' ?_⟩
  exact (energy_add h.principal.sym k.principal.sym h.weak.has (by simp)).mono fun e => e.symm

private theorem Limit.smul (h : Limit u a a₀ x) (c : ℝ) :
    Limit u (c • a) (c • a₀) (c*x) :=
  ⟨h.weak, h.principal.const_smul c, (h.conv.const_mul c).congr fun _ => (energy_smul ..).symm⟩

private theorem Limit.sub (h : Limit u a a₀ x) (k : Limit u b b₀ y) :
    Limit u (a-b) (a₀-b₀) (x-y) := by
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using h.add (k.smul (-1))

private theorem limit_std (ha : Principal 0 a a₀) (hu : Weak (H d ι) 0 u) :
    Limit u a a₀ (std (energy a u)) := ⟨hu, ha, hu.conv_energy ha.sym⟩

private theorem limit_lower (ha : plan.S m 1 a) (hm : m < 0) (hu : Weak (H d ι) 0 u) :
    Limit u a 0 0 :=
  ⟨hu, principal_lower ha hm,
    (hu.small hm).conv_rpair (hu.opM ha (1/2)).bd (by simp)⟩

open scoped Topology in
private theorem Limit.positive (l : Limit u a a₀ x)
    (h : ∀ z : Phase d, z.2 ≠ 0 → ∀ v, 0 ≤ rform (a₀ z) v) :
    0 ≤ x := by
  classical
  let M := std (energy 1 u)
  have hε (ε : ℝ) (he : 0 < ε) : 0 ≤ x + ε * M := by
    obtain ⟨C, hp⟩ := repair l.principal h he
    have w := limit_lower (plan.strong_weightM ι (-1)).sy (by norm_num) l.weak
    have l₁ : Limit u 1 1 M := limit_std (principal_const (1 : EndMat ι)) l.weak
    simpa using ((l.add (l₁.smul ε)).add (w.smul C)).nonneg hp
  have ht : Tendsto id (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ge_of_tendsto ((ht.mul_const M).const_add x) (mem_of_superset self_mem_nhdsWithin hε)

private theorem Limit.le (l : Limit u a a₀ x) (k : Limit u b b₀ y)
    (h : ∀ z : Phase d, z.2 ≠ 0 → ∀ v, rform (a₀ z) v ≤ rform (b₀ z) v) :
    x ≤ y := by
  refine sub_nonneg.mp ((k.sub l).positive fun z hz v => ?_)
  rw [Pi.sub_apply, rform_sub]
  exact sub_nonneg.mpr (h z hz v)

private theorem limit_obs (h : Obs a₀) (hu : Weak (H d ι) 0 u) :
    Limit u (obsSymbol a₀) a₀ (defect u a₀) := limit_std h.principal hu

private theorem Limit.defect_eq (l : Limit u a a₀ x) : defect u a₀ = x :=
  let k := limit_obs l.principal.cos l.weak
  le_antisymm (k.le l (fun _ _ _ => le_rfl)) (l.le k (fun _ _ _ => le_rfl))

end

-- end internal

/-! ## The defect functional -/

section
variable {a b : Symb d (EndMat ι)} (hu : Weak (H d ι) 0 u)
include hu

/-- Energies converge to the defect evaluated on the principal observable. -/
theorem Principal.conv_energy {A : ℋ (Symb d (EndMat ι))} (ha : Principal 0 A a) :
    Conv (energy A u) (defect u a) := /-impl-/ by
  have l := limit_std ha hu
  rw [l.defect_eq]
  exact l.conv

theorem defect_add (ha : Obs a) (hb : Obs b) :
    defect u (a+b) = defect u a + defect u b := /-impl-/
  ((limit_obs ha hu).add (limit_obs hb hu)).defect_eq

theorem defect_smul (ha : Obs a) (c : ℝ) : defect u (c • a) = c * defect u a := /-impl-/
  ((limit_obs ha hu).smul c).defect_eq

theorem defect_zero : defect u 0 = 0 := /-impl-/ by
  simpa using defect_smul hu (show Obs 0 from Cos.zero) 0

theorem defect_sum {α : Type} {s : Finset α} {f : α → Symb d (EndMat ι)}
    (h : ∀ i ∈ s, Obs (f i)) :
    defect u (∑ i ∈ s, f i) = ∑ i ∈ s, defect u (f i) := /-impl-/
  map_sum_on Obs (defect u) (fun ha hb => ha.add hb) Cos.zero (defect_add hu) h

theorem defect_le (ha : Obs a) (hb : Obs b)
    (h : ∀ (z : Phase d), z.2 ≠ 0 → ∀ x : ι → ℂ, rform (a z) x ≤ rform (b z) x) :
    defect u a ≤ defect u b := /-impl-/
  (limit_obs ha hu).le (limit_obs hb hu) h

theorem defect_nonneg (ha : Obs a)
    (h : ∀ (z : Phase d), z.2 ≠ 0 → ∀ x : ι → ℂ, 0 ≤ rform (a z) x) :
    0 ≤ defect u a := /-impl-/
  (limit_obs ha hu).positive h

theorem defect_congr {v : ℋ (V d ι)} (h : Small (H d ι) 0 (u-v)) (ha : Obs a) :
    defect u a = defect v a := /-impl-/ by
  have hv := hu.of_sub h
  have g := ha.principal.sym
  have p := hu.opM g (1/2)
  have q := hv.opM g.conjTranspose (1-1/2)
  rw [sub_self] at p q
  -- Difference: test u-v against symbol applied to u, then against adjoint on v.
  have he : Conv (energy (obsSymbol a) u - energy (obsSymbol a) v) 0 := by
    rw [← add_zero (0:ℝ)]
    refine ((h.conv_rpair p.bd (by simp)).add (h.conv_rpair q.bd (by simp))).congr' ?_
    change Ev _
    evt [hu.has, hv.has, p.has, q.has,
      rpair_opM g (1/2) hu.has hv.has (by simp), rpair_opM g (1/2) hv.has hv.has (by simp)]
      with hu hv p q e f
    rw [rpair_comm, rpair_sub p hu hv (by simp), rpair_comm (u-v), rpair_sub q hu hv (by simp),
      ← e, ← f, energy, energy, rpair_comm u, rpair_comm v, sub_add_sub_cancel]
  exact sub_eq_zero.mp (tendsto_nhds_unique ((limit_obs ha hu).conv.sub (limit_obs ha hv).conv) he)

variable [DecidableEq ι]

theorem defect_one : defect u 1 = std ((H d ι).norm 0 u) ^ 2 := /-impl-/ by
  apply tendsto_nhds_unique ((principal_const (1 : EndMat ι)).conv_energy hu)
  exact (hu.cv_norm.pow 2).congr' (hu.has.mono fun h => (energy_one h).symm)

theorem defect_one_zero_iff : defect u 1 = 0 ↔ Small (H d ι) 0 u := /-impl-/ by
  rw [defect_one hu, sq_eq_zero_iff]
  exact ⟨fun e => ⟨hu.has, by simpa only [e] using hu.cv_norm⟩, fun h => tendsto_nhds_unique hu.cv_norm h.norm⟩

end

theorem defect_of_small (hu : Small (H d ι) 0 u) {a : Symb d (EndMat ι)} (ha : Obs a) :
    defect u a = 0 := /-impl-/ by
  have h := hu.weak.opM ha.principal.sym (1/2)
  exact tendsto_nhds_unique (limit_obs ha hu.weak).conv (hu.conv_rpair h.bd (by simp))

theorem defect_congr_ev {v : ℋ (V d ι)} (he : Ev (u = v)) (a : Symb d (EndMat ι)) :
    defect u a = defect v a := /-impl-/ by
  unfold defect std limUnder
  apply congrArg _
  apply Filter.map_congr
  exact he.mono fun h => congrArg (energy _) h

/-- By construction, the defect functional only sees the observable off the zero section. -/
theorem defect_congr_off_zero {a b : Symb d (EndMat ι)}
    (h : ∀ p : Phase d, p.2 ≠ 0 → a p = b p) :
    defect u a = defect u b := /-impl-/ by
  have he : cosCut a = cosCut b := by
    funext p
    unfold cosCut
    rcases le_or_gt (freq p) 1 with hp | hp
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp), zero_smul, zero_smul]
    · rw [h p (freq_pos.mp (zero_lt_one.trans hp))]
  unfold defect obsSymbol
  rw [he]

/-! ## Output through rectangular operators -/

section

variable {b : Symb d (EndMat κ)} {A : ℋ (Symb d (Matrix κ ι ℂ))}
  {a : Symb d (Matrix κ ι ℂ)} {j : ℝ}

/-- Conjugate a Weyl test by a Weyl operator. -/
def testPull (A : Symb d (Matrix κ ι ℂ)) (B : Symb d (EndMat κ)) : Symb d (EndMat ι) :=
  (fun z => (A z).conjTranspose) ⋆ₛ (B ⋆ₛ A)

theorem rpair_testPull {B : ℋ (Symb d (EndMat κ))} {v : ℋ (V d ι)}
    (ha : plan.S 0 1 A) (hb : plan.S 0 1 B)
    (hu : Ev ((H d ι).Has 0 u)) (hv : Ev ((H d ι).Has 0 v)) :
    Ev (rpair (A ⋆ₒ u) (B ⋆ₒ A ⋆ₒ v) = rpair u (testPull A B ⋆ₒ v)) := /-impl-/ by
  evt [ha.conjTranspose.opM_compM (hb.compM ha (1/2)) (1/2) (has_plan hv),
    hb.opM_compM ha (1/2) (has_plan hv),
    rpair_opM ha (1/2) hu (has_opM hb (1/2) (has_opM ha (1/2) hv)) (by simp)]
    with f g e
  rw [testPull, f, g, rpair_comm, e, show (1:ℝ)-1/2=1/2 by norm_num, rpair_comm]

/-- Transfer for order-zero operators: test the input defect on
the principal-level conjugate of the output observable. -/
theorem defect_output (hu : Weak (H d ι) 0 u) (ha : Principal 0 A a) (τ : ℝ) (hb : Obs b) :
    defect (opM τ A u) b =
      defect u (fun z => (a z).conjTranspose * b z * a z) := /-impl-/ by
  have he : Ev (opM τ A u = opM (1/2) (rebaseM (τ-1/2) A) u) := by
    evt [ha.sym.opM_rebaseM τ (1/2)] with e
    rw [e]
  rw [defect_congr_ev he]
  simp_rw [Matrix.mul_assoc]
  have p := ha.rebaseM (τ-1/2)
  have hw := hu.opM p.sym (1/2)
  have k := p.ct.compM (hb.principal.compM p (1/2)) (1/2)
  simp only [sub_zero, add_zero] at hw k
  refine tendsto_nhds_unique ?_ (k.conv_energy hu)
  exact (limit_obs hb hw).conv.congr' (rpair_testPull p.sym hb.principal.sym hu.has hu.has)

/-- Transfer for order m: measure defect after applying Sobolev weights. -/
theorem defect_output_shift (hu : Weak (H d ι) j u) (ha : Principal m A a) (τ : ℝ)
    (hb : Obs b) :
    defect (up (j-m) (opM τ A u)) b =
      defect (up j u) (fun z =>
        let c := (freq z ^ (-m)) • a z
        c.conjTranspose * b z * c) := /-impl-/ by
  classical
  let D : ℋ (Symb d (Matrix κ ι ℂ)) :=
    compM τ (weightM κ 1 (j-m)) (compM τ A (weightM ι 1 (-j)))
  have hj : Principal (-j) (weightM ι 1 (-j)) (fun z : Phase d => freq z ^ (-j) • 1) :=
    principal_weight _
  have hm : Principal (j-m) (weightM κ 1 (j-m)) (fun z : Phase d => freq z ^ (j-m) • 1) :=
    principal_weight _
  have hc := ha.compM hj τ
  have hD : Principal 0 D (fun z => freq z ^ (-m) • a z) := by
    have h := hm.compM hc τ
    rw [show j-m + (m + -j) = 0 by ring] at h
    refine principal_iff.mpr ⟨h.sym, ?_, fun p => ?_⟩
    · simpa only [neg_add_cancel] using (cos_freq_rpow (-m)).smul ha.cos
    · simpa only [p.freq_q, Real.one_rpow, one_smul, Matrix.one_mul, Matrix.mul_one] using! h.shows p
  have he : Ev (up (j-m) (opM τ A u) = opM τ D (up j u)) := by
    evt [hm.sym.opM_compM hc.sym τ (has_plan hu.up.has),
      ha.sym.opM_compM hj.sym τ (has_plan hu.up.has)] with h g
    rw [h, g, opM_weightM _ le_rfl, opM_weightM _ le_rfl, ← up_eq, ← up_eq,
      up_up, neg_add_cancel, up_zero]
  rw [defect_congr_ev he]
  exact defect_output hu.up hD τ hb

theorem Principal.small (ha : Principal m A 0) (hu : Weak (H d ι) j u) (τ : ℝ) :
    Small (H d κ) (j-m) (opM τ A u) := /-impl-/ by
  classical
  have h : Small (H d κ) 0 (up (j-m) (opM τ A u)) := by
    apply (defect_one_zero_iff (hu.opM ha.sym τ).up).mp
    rw [defect_output_shift (b := 1) hu ha τ (Cos.const _)]
    simpa using! defect_zero hu.up
  simpa only [zero_add] using Small.up_iff.mp h

end

/-- A fixed Fourier multiplier, given as an order-zero symbol. -/
theorem defect_fourier (hu : Weak (H d ι) 0 u) {f : X d → Matrix κ ι ℂ}
    {a : Symb d (Matrix κ ι ℂ)} (hf : Principal 0 (fun z => f z.2) a)
    {b : Symb d (EndMat κ)} (hb : Obs b) :
    defect (fun i k => ∑ j, f (lat k) i j * u j k) b =
      defect u (fun z => (a z).conjTranspose * b z * a z) := /-impl-/ by
  have h := defect_output hu hf 0 hb
  simpa only [opM_freq] using h

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}

theorem principal_space (hp : Per f) (hc : COn ⊤ f Set.univ) :
    Principal 0 (fun z => f z.1) (fun z => f z.1) := /-impl-/ by
  refine ⟨s_space plan hp hc, ⟨⟨fun _ _ => hp, ?_⟩, ?_⟩, ?_⟩
  · intro c _ z _
    rw [Real.rpow_zero, one_smul]; rfl
  · intro z _
    exact ((hc _ trivial).of_le (by decide)).comp z contDiffAt_fst
  · apply asym_iff.mpr
    intro p
    simp only [sub_self]
    exact Spot.Shows.zero

end

theorem opM_diag [DecidableEq ι] (τ : ℝ) (a : Symb d) (x : V d ι) :
    opM τ (fun z => a z • (1 : EndMat ι)) x = fun i => op τ a (x i) := /-impl-/ by
  funext i
  unfold opM
  have e (j : ι) : entry (fun z => a z • (1 : EndMat ι)) i j =
      (if i = j then 1 else (0 : ℂ)) • a := by
    funext z
    simp [entry, Matrix.one_apply]
  simp only [e, op_smul_left]
  simp

section
variable [DecidableEq ι]

theorem opM_space_diag (τ : ℝ) (χ : X d → ℂ) (x : V d ι) :
    opM τ (fun z => χ z.1 • (1 : EndMat ι)) x = fun i => mulD (fc χ) (x i) := /-impl-/ by
  rw [opM_diag _ (fun z => χ z.1)]
  simp only [op_space]

theorem principal_space_diag {χ : X d → ℂ} (hχ : Test χ) :
    Principal 0 (fun z => χ z.1 • (1 : EndMat ι)) (fun z => χ z.1 • 1) := /-impl-/ by
  apply principal_space (f := fun x => χ x • (1 : EndMat ι))
  · intro x k
    exact congrArg (· • (1 : EndMat ι)) (hχ.1 x k)
  · intro x _
    exact hχ.2.contDiffAt.smul contDiffAt_const

end

/-- Multiplication by a smooth spatial cutoff. -/
theorem defect_cut {j : ℝ} (hu : Weak (H d ι) j u) {χ : X d → ℂ} (hχ : Test χ)
    {b : Symb d (EndMat ι)} (hb : Obs b) :
    defect (up j (fun i => mulD (fc χ) (u i))) b =
      defect (up j u) (fun z => (‖χ z.1‖^2) • b z) := /-impl-/ by
  classical
  have h := defect_output_shift hu (principal_space_diag hχ (ι := ι)) 0 hb
  simp only [opM_space_diag, sub_zero, neg_zero, Real.rpow_zero, one_smul] at h
  rw [h]
  apply congrArg
  funext z
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← starRingEnd_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.coe_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
