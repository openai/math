module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Density, part 1: adjoint equations at the initial surface

Goal (`FullRange`): no nonzero continuous covector on our low-order
constraint target annihilates the derivative on all smooth columns,
including variation of the mass.

* Use the Laplacian ansatz and local elliptic regularity to obtain
  representation of such a covector by a regular field q, on compact
  tests ([V] P3).
* Derive the adjoint equations and finite transport: the Hessian
  of q is controlled by lower derivatives.

Here we work directly with the HK formulation. No need to relate q to
spacetime Killing fields — we'll be able to show q vanishes by studying
it on the asymptotically flat end.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF

set_option autoImplicit false

open Set Filter Gauge AFWeight MeasureTheory
open Global Global.HK Global.Elliptic
open scoped Accelerate FastAdditive FastFD Topology ContDiff

variable {s : State} {T : Rhs →ₗ[ℝ] ℝ}

abbrev Scalar := X 3 → ℝ
abbrev Idx := Fin 3

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {j k : ℕ∞} {f : X 3 → E}

def Regular (k : ℕ∞) (f : X 3 → E) := ∀ x, CAt k f x

namespace Regular

theorem lower (h : Regular k f) (hj : j ≤ k) : Regular j f :=
  fun x => (h x).lower hj

theorem cont (h : Regular k f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

theorem pd (h : Regular k f) (i : Idx) (hj : j + 1 ≤ k) :
    Regular j (pd i f) :=
  fun x => (h x).pd i hj

end Regular

end

abbrev Cot := Y →L[ℝ] ℝ

/-- We need the annihilation to hold in these particular weights on the
AF end (encoded in `Y0` and `Column`). -/
structure Annihilator (s : State) (T : Rhs →ₗ[ℝ] ℝ) : Prop where
  ok : OK 12 s
  mass : s.2 ≠ 0
  bound : Y0.Bounded (RawSpace.flat ℝ) T
  kills (u) : Column u → T (D s u) = 0

structure Witness (s : State) (T : Rhs →ₗ[ℝ] ℝ) (q : X 3 → Cot) : Prop
    extends Annihilator s T where
  rq : Regular 2 q
  rep {f} : Y0.Has f → HasCompactSupport f → T f = ∫ x, q x (f x)

/-! Write the linearized operator at full data as the constant-coefficient
principal part L plus lower-order terms. The latter have coefficients H-type
and J-type for zeroth-order H and polar (∂H, K) inputs respectively.
Also group them as needed for applying to Z-columns. -/

section Coefficients

open ContinuousLinearMap (inl inr fst snd compL)

def coeffH (s : State) (x : X 3) : M →L[ℝ] Y :=
  bracket x ^ (-4 : ℝ) • (B (full s) x).comp (inl ..)

def coeffJ (s : State) (x : X 3) : Polar →L[ℝ] Y :=
  bracket x ^ (-2 : ℝ) • (B (full s) x).comp (inr ..)

def coeffLap (s : State) (x : X 3) : G × Y →L[ℝ] Y :=
  (coeffJ s x).comp (zk.comp (fst ..)) +
  (coeffH s x).comp (z0.comp (snd ..))

theorem precomp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X 3 → (F →L[ℝ] Y)}
    (hf : NiceW 13 f) (p : E →L[ℝ] F) : NiceW 13 (fun x => (f x).comp p) :=
  hf.wclm ((compL ℝ E F Y).flip p)

namespace Annihilator

variable (h : Annihilator s T)
include h

theorem dH : WDom .sup 13 (-4) (coeffH s) 1 :=
  (precomp h.ok.sB (inl ..)).wshift (by decide) _ (zero_add _)

theorem dJ : WDom .sup 13 (-2) (coeffJ s) 1 :=
  (precomp h.ok.sB (inr ..)).wshift (by decide) _ (zero_add _)

theorem dLap : NiceW 13 (coeffLap s) :=
  (precomp (E := G × Y) (h.dJ.wnice (by norm_num)) (zk.comp (fst ..))).add
    (precomp (E := G × Y) (h.dH.wnice (by norm_num)) (z0.comp (snd ..)))

end Annihilator

theorem inc_coe (w : Data) : inc (w, 0) = w := by rw [incAt_apply]; simp

theorem D_coe (w : Data) (x) :
    D s (w, 0) x = L w x + (coeffJ s x (jet w x) + coeffH s x (w.1 x)) := by
  have harg : arg w x = bracket x ^ (2 : ℝ) • inr ℝ M Polar (jet w x) +
      inl ℝ M Polar (w.1 x) := by
    rw [arg]
    apply Prod.ext <;> simp
  rw [D_eq, Pi.add_apply, lin, inc_coe, low_scaled, harg, map_add, map_smul, smul_add, smul_smul,
    ← Real.rpow_add (bracket_pos x), show (-4 : ℝ) + 2 = -2 by norm_num]
  rfl

end Coefficients

/-! The elliptic lemma is applied using columns Z(p) with compactly
supported p: the principal part becomes the Laplacian. -/

namespace Annihilator

variable (h : Annihilator s T)
include h

omit h in
theorem column_Z {p : Rhs} (hp : Test p) :
    Column (Z p, 0) := by
  refine ⟨sym_Z p, fun j => ⟨?_, trivial⟩⟩
  have hp' : WDom .l2 (max j 12 + 2) (-3/2) p 1 := RDom.const hp.has
  exact ((hp'.z (le_max_right ..)).dataMono (le_max_left ..) le_rfl).has_std

theorem weak {p : Rhs} (hp : Test p) :
    T (fun x => lap p x + coeffLap s x (grad p x, p x)) = 0 := by
  convert h.kills _ (column_Z hp) using 2
  funext x
  rw [D_coe, L_Z (cAt₂ hp.smooth), jet_Z (hp.smooth.differentiable (by simp) x)]
  rfl

theorem witness : ∃ q, Witness s T q := by
  have ha := (h.dLap.wmono (by decide : 12 ≤ 13) le_rfl).has_std
  obtain ⟨q, hr, he⟩ := lap_adjoint (T := T) (by decide : 10 ≤ 12)
    isOpen_univ isClosed_univ (Subset.refl _)
    (fun x _ => space_hAt ha x)
    (fun _ hF _ {_ _} hf hs => by
      apply (RawSpace.flat_dom _).mp
      refine h.bound.dom (WDom.of_support (fun y hy => ?_) (fun _ => ⟨_, univ_mem, hf⟩))
      evt [escapes_avoid hy hF, hs] with hy hs
      exact image_eq_zero_of_notMem_tsupport (fun hy' => hy (hs hy')))
    (fun _ hp hc _ => h.weak ⟨hp, hc⟩)
  exact ⟨q, h, fun x => (hr x trivial).lower (by decide),
    fun hf hc => he _ (fun x _ => space_hAt hf x) hc (subset_univ _)⟩

end Annihilator

theorem eq_test {U : Set (X 3)} (hu : IsOpen U)
    {f g : Scalar} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ p : Scalar, Test p → tsupport p ⊆ U → (∫ x, p x * f x) = ∫ x, p x * g x) :
    EqOn f g U := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hu hf hg
  rw [← hu.interior_eq]
  refine ae_eq_of_wtest ?_ ?_ fun p hp => h p ⟨hp.smooth, hp.compact⟩
    (hp.supp.trans interior_subset)
  · rw [hu.interior_eq]; exact hf.locallyIntegrableOn hu.measurableSet
  · rw [hu.interior_eq]; exact hg.locallyIntegrableOn hu.measurableSet

section Adjoint

variable {q : X 3 → Cot}

/-- Integration-by-parts bookkeeping. -/
structure Shift (F : Scalar → Scalar) (f : Scalar) : Prop where
  cont : Continuous f
  int {p} : Test p → Integrable (F p)
  eq {p} : Test p → ∫ x, F p x = ∫ x, p x * f x

namespace Shift

variable {F G : Scalar → Scalar} {f g p : Scalar}

private theorem mul_int (hp : Test p) (hf : Continuous f) : Integrable (fun x => p x * f x) :=
  (hp.smooth.continuous.mul hf).integrable_of_hasCompactSupport hp.compact.mul_right

theorem add (a : Shift F f) (b : Shift G g) :
    Shift (fun p x => F p x + G p x) (fun x => f x + g x) where
  cont := a.cont.add b.cont
  int hp := (a.int hp).add (b.int hp)
  eq hp := by
    simp_rw [mul_add]
    rw [integral_add (a.int hp) (b.int hp), a.eq hp, b.eq hp,
      integral_add (mul_int hp a.cont) (mul_int hp b.cont)]

theorem total {F : Idx → Scalar → Scalar} {f : Idx → Scalar} (a : ∀ i, Shift (F i) (f i)) :
    Shift (fun p x => ∑ i, F i p x) (fun x => ∑ i, f i x) := by
  simp_rw [Fin.sum_univ_three]
  exact ((a _).add (a _)).add (a _)

theorem keep (hf : Continuous f) : Shift (fun p x => p x * f x) f :=
  ⟨hf, fun hp => mul_int hp hf, fun _ => rfl⟩

theorem derivative (a : Shift F f) (hf : Regular 1 f) (i : Idx) :
    Shift (fun p => F (pd i p)) (fun x => -pd i f x) := by
  have h := (hf.pd i (j := 0) le_rfl).cont
  refine ⟨h.neg, fun hp => a.int (hp.pd i), fun {p} hp => ?_⟩
  simp_rw [a.eq (hp.pd i), mul_neg]
  rw [integral_neg, ← neg_eq_iff_eq_neg]
  symm
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (mul_int (hp.pd i) a.cont)
    (mul_int hp h) (mul_int hp a.cont) (fun x _ => hp.smooth.differentiable (by simp) x)
    (fun x _ => (hf x).diff1)

theorem once (i : Idx) (hf : Regular 1 f) :
    Shift (fun p x => pd i p x * f x) (fun x => -pd i f x) :=
  (keep hf.cont).derivative hf i

theorem twice (i j : Idx) (hf : Regular 2 f) :
    Shift (fun p x => pd j (pd i p) x * f x) (pd i (pd j f)) := by
  have h := (once j (hf.lower (by decide))).derivative (fun x => (hf.pd j le_rfl x).neg) i
  simp_rw [pd_neg, neg_neg] at h
  exact h

end Shift

def test (p : Scalar) (A B : M) : Data := (fun x => p x • A, fun x => p x • B)

/-- Get adjoint equation for either type of column, given a
computation of the formal adjoint. -/
theorem Witness.adjoint (h : Witness s T q) {A B : M} (ha : A.Symm) (hb : B.Symm)
    {F f} (hf : Shift F f)
    (he : ∀ p : Scalar, Test p → ∀ x, q x (D s (test p A B, 0) x) = F p x)
    (x) : f x = 0 := by
  refine eq_test isOpen_univ hf.cont.continuousOn continuousOn_const ?_ (mem_univ x)
  intro p hp _
  have hw : Column (test p A B, 0) :=
    ⟨fun x => ⟨fun i j => congrArg (p x • ·) (ha i j),
      fun i j => congrArg (p x • ·) (hb i j)⟩, fun j => ⟨⟨
      (hp.times A).has, (hp.times B).has⟩, trivial⟩⟩
  simp_rw [mul_zero]
  rw [← hf.eq hp, ← funext (he p hp), ← h.rep, h.kills _ hw, integral_zero]
  · exact (h.ok.sD (RDom.const (hw.2 _))).has_std
  · apply HasCompactSupport.of_support_subset_isCompact hp.compact
    intro y hy
    by_contra hn
    have he (C : M) : (fun z => p z • C) =ᶠ[𝓝 y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
      simp [hz]
    apply hy
    rw [D, inc_coe]
    exact (HK.dphi_congr _ .rfl .rfl (he A) (he B)).trans (HK.dphi_zero ..)

def E (i j : Idx) : M := fun k l => if k = i then (if l = j then 1 else 0) else 0
def S (i j : Idx) : M := E i j + E j i

theorem sym_S (i j) : (S i j).Symm := by
  intro k l
  simp only [S, Pi.add_apply, E]
  rw [add_comm]
  congr 1 <;> split_ifs <;> simp_all

def e (i : Idx) : X 3 := Pi.single i 1

def time : Y := (1, 0)
def spaceAxis (i : Idx) : Y := (0, e i)

def place (i : Idx) (A : M) : Polar := (Pi.single i A, 0)

variable {p : Scalar}

theorem pd_scale (hp : Test p) (A : M) (i) :
    pd i (fun x => p x • A) = fun x => pd i p x • A :=
  funext fun x =>
    pd_clm i (ContinuousLinearMap.id ℝ ℝ |>.smulRight A) (hp.smooth.differentiable (by simp) x)

theorem test_jet (hp : Test p) (x A B) :
    jet (test p A B) x =
      (∑ k, pd k p x • place k A) + p x • (0, B) := by
  apply Prod.ext
  · funext i
    simp [jet, test, pd_scale hp, place, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [jet, test, place, Prod.snd_sum]

theorem test_L (hp : Test p) (x A B) :
    L (test p A B) x = (∑ i, ∑ j, pd i (pd j p) x * A i j,
      fun i => ∑ j, pd j p x * B i j) := by
  simp only [L, test, pd_scale hp,
    pd_scale (hp.pd _)]
  rfl

theorem test_LH (hp : Test p) (x i j) :
    L (test p (S i j) 0) x =
      pd j (pd i p) x • time + pd j (pd i p) x • time := by
  rw [test_L hp]
  apply Prod.ext
  · simp [S, E, mul_add, Finset.sum_add_distrib, time, pd_comm i j (cAt₂ hp.smooth)]
  · funext k
    simp [time]

theorem test_LK (hp : Test p) (x i j) :
    L (test p 0 (S i j)) x =
      pd j p x • spaceAxis i + pd i p x • spaceAxis j := by
  rw [test_L hp]
  apply Prod.ext
  · simp [spaceAxis]
  · funext k
    simp [S, E, mul_add, Finset.sum_add_distrib, spaceAxis, e, Pi.single_apply]

def component (q : X 3 → Cot) (y : Y) (x : X 3) := q x y
abbrev timeComp (q) := component q time
abbrev spaceComp (q) (i) := component q (spaceAxis i)

def readH (s : State) (q : X 3 → Cot) (A : M) (x : X 3) := q x (coeffH s x A)
def readJ (s : State) (q : X 3 → Cot) (A : Polar) (x : X 3) := q x (coeffJ s x A)

namespace Witness

variable (h : Witness s T q)
include h

theorem comp (y) : Regular 2 (component q y) :=
  fun x => (h.rq x).clm_apply contDiffAt_const

theorem coeffH_reg : Regular 2 (coeffH s) :=
  fun x => Ev.const_iff.mp ((h.dH.wloc x).cAt cv_const (k := 2) (by decide))

theorem coeffJ_reg : Regular 2 (coeffJ s) :=
  fun x => Ev.const_iff.mp ((h.dJ.wloc x).cAt cv_const (k := 2) (by decide))

theorem regH (A) : Regular 2 (readH s q A) :=
  fun x => (h.rq x).clm_apply ((h.coeffH_reg x).clm_apply contDiffAt_const)

theorem regJ (A) : Regular 1 (readJ s q A) := fun x =>
  (h.rq.lower (by decide : (1 : ℕ∞) ≤ 2) x).clm_apply
    (((h.coeffJ_reg x).lower (by decide)).clm_apply contDiffAt_const)

/-- Testing the H-column gives equations for the time-component Hessian. -/
theorem adj_H (i j x) :
    2 * pd i (pd j (timeComp q)) x =
      (∑ k, pd k (readJ s q (place k (S i j))) x) - readH s q (S i j) x := by
  let A := S i j
  have hf := Shift.twice i j (h.comp time)
  have hg := Shift.total fun k => Shift.once k (h.regJ (place k A))
  have he := (hf.add hf).add (hg.add (Shift.keep (h.regH A).cont))
  have hh := h.adjoint (sym_S i j) (B := 0) (fun _ _ => rfl) he ?_ x
  · rw [two_mul]
    rw [Finset.sum_neg_distrib] at hh
    linear_combination hh
  · intro p hp y
    rw [D_coe, test_LH hp, test_jet hp]
    have h0 : ((0, 0) : Polar) = 0 := rfl
    simp [test, h0, A, component, readJ, readH]

theorem strainReg (i j) : Regular 1 (pd i (spaceComp q j)) :=
  (h.comp _).pd i (by decide)

/-- Testing K gives equations for the symmetric gradient of the space components. -/
theorem adj_K (i j x) :
    pd i (spaceComp q j) x + pd j (spaceComp q i) x = readJ s q (0, S i j) x := by
  let A := S i j
  have hk (i j) := Shift.once i ((h.comp (spaceAxis j)).lower (by decide))
  have he := ((hk j i).add (hk i j)).add (Shift.keep (h.regJ (0, A)).cont)
  have hh := h.adjoint (A := 0) (fun _ _ => rfl) (sym_S i j) he ?_ x
  · linear_combination -hh
  · intro p hp y
    rw [D_coe, test_LK hp, test_jet hp]
    have h0 (k) : place k 0 = 0 := by simp [place]
    simp [test, h0, A, component, readJ, -Prod.smul_mk]

theorem diagonal (i x) :
    pd i (spaceComp q i) x = readJ s q (0, E i i) x := by
  have he : ((0, S i i) : Polar) = (0, E i i) + (0, E i i) :=
    Prod.ext (zero_add _).symm rfl
  have hh := h.adj_K i i x
  rw [he, readJ, map_add, map_add] at hh
  unfold readJ
  linarith only [hh]

/-- Hence all space Hessian components too by a cyclic identity. -/
theorem Hess_space (i j k x) :
    2 * pd i (pd j (spaceComp q k)) x =
      pd i (readJ s q (0, S j k)) x + pd j (readJ s q (0, S i k)) x -
      pd k (readJ s q (0, S i j)) x := by
  have he (a b c) :
      pd a (readJ s q (0, S b c)) x =
        pd a (pd b (spaceComp q c)) x + pd a (pd c (spaceComp q b)) x := by
    rw [← funext (h.adj_K b c)]
    exact pd_add a (h.strainReg b c x).diff1 (h.strainReg c b x).diff1
  rw [he, he, he, pd_comm j i (h.comp _ x), pd_comm k i (h.comp _ x), pd_comm k j (h.comp _ x)]
  ring

end Witness
end Adjoint

/-! Bound the whole Hessian using the adjoint equations. Schematically
    ∂²q = ∂(q · O(r⁻²)) + q · O(r⁻⁴)
in components, r the bracket. -/
structure Transport {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (q : X 3 → U) : Prop where
  c : Regular 2 q
  law {R a : ℋ ℝ} {x : ℋ (X 3)} : Ev (1 ≤ R) → Like (bracket x) R →
    ordinary.Dom (q x) a → ordinary.Dom (fderiv ℝ q x) (a/R) →
    ordinary.Dom (fderiv ℝ (fderiv ℝ q) x) (a/R^3)

theorem coeff_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {j : ℕ} {δ : ℝ} {f : ℋ (X 3 → V)}
    (h : WDom .sup j δ f 1) (hj : 6 ≤ j)
    {x : ℋ (X 3)} {R : ℋ ℝ} (hl : Like (bracket x) R) :
    ordinary.Dom (f x) (R ^ δ) :=
  (h.weval hj x).trans (by simp only [one_mul]; exact (hl.rpow _).dom)

theorem pd_clm_const {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X 3 → U →L[ℝ] V} {x} (hf : DifferentiableAt ℝ f x) (i : Idx) (u : U) :
    pd i (fun y => f y u) x = pd i f x u :=
  pd_clm i ((ContinuousLinearMap.apply ℝ V) u) hf

namespace Witness
open scoped Dominance

variable {q : X 3 → Cot} (h : Witness s T q)
include h

theorem component_hessian (i j : Idx) (y : Y) (x) :
    pd i (pd j (component q y)) x = fderiv ℝ (fderiv ℝ q) x (axis _ i) (axis _ j) y := by
  rw [show pd j (component q y) = fun x => pd j q x y from funext fun x =>
      pd_clm_const ((h.rq x).diff (by decide)) j y,
    pd_clm_const (((h.rq x).pd j (by decide)).diff1)]
  exact congrArg (fun L : Cot => L y)
    (pd_clm_const (((h.rq x).fderiv_c (by decide)).diff1) i (axis _ j))

theorem pd_readJ (i : Idx) (A : Polar) (x) :
    pd i (readJ s q A) x =
      pd i q x (coeffJ s x A) + q x (pd i (coeffJ s) x A) := by
  have hd := (h.coeffJ_reg x).diff (by decide)
  unfold readJ
  rw [pd_eval i ((h.rq x).diff (by decide)) (hd.clm_apply (differentiableAt_const _)),
    pd_clm_const hd]

theorem transport : Transport q := by
  refine ⟨h.rq, ?_⟩
  intro R a x hr hl hq hd
  -- All the terms on the RHS of the adjoint equations have the bound.
  have hh (A) : ordinary.Dom (readH s q A x) (a/R^3) :=
    (Dom.eval hq (Dom.eval (coeff_bound h.dH (by decide) hl) (Dom.const A))).trans
      (by dominance only [hr])
  have hj (i : Idx) (A : Polar) : ordinary.Dom (pd i (readJ s q A) x) (a/R^3) := by
    simp_rw [h.pd_readJ]
    apply Dom.add
    · exact (Dom.eval (Dom.eval hd (Dom.const (axis _ i)))
        (Dom.eval (coeff_bound h.dJ (by decide) hl) (Dom.const A))).trans
        (by dominance only [hr])
    · exact (Dom.eval hq (Dom.eval
        (coeff_bound (h.dJ.wpder (by decide) i) (by decide) hl) (Dom.const A))).trans
        (by dominance only [hr])
  -- Now in components.
  refine Dom.of_columns fun i => Dom.of_columns fun j => Dom.of_columns fun k => ?_
  simp_rw [← h.component_hessian]
  have twice {b : ℋ ℝ} (hb : ordinary.Dom (2 * b) (a/R^3)) : ordinary.Dom b (a/R^3) := by
    dominance only [hb]
  apply twice
  cases k with
  | inl _ =>
    change ordinary.Dom (2 * pd i (pd j (timeComp q)) x) (a/R^3)
    simp_rw [h.adj_H]
    exact (Dom.sum _ (fun k _ => hj k (place k (S i j)))).sub (hh _)
  | inr k =>
    simp_rw [axis_inr, axis_pi]
    change ordinary.Dom (2 * pd i (pd j (spaceComp q k)) x) (a/R^3)
    simp_rw [h.Hess_space]
    exact ((hj _ _).add (hj _ _)).sub (hj _ _)

end Witness

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF
