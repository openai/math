module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.RenderWeakDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
import Mathlib.Analysis.Convex.Cone.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

import Mathlib.Algebra.Order.Star.Real

/-!
# Elliptic regularity by reconstruction

Using the uniform mode decay, represent a family
of weak solutions by classical solutions, with locally uniform
bounds on derivatives. For each cutoff we form the local Fourier
coefficients by testing waves. By decay, the inverse series converges
in high regularity; it represents the functional since wave
polynomials are dense.

Hahn–Banach then gives approximation by divergences in
regions free of local symmetries; and a pairing inequality
against compact stress tests yields a generator of pure gauge.
In both applications one applies regularity to the adjoint
problem arising by duality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances

local notation "X" => SmoothBranching.V 4
local notation "G" => SmoothBranching.EAlg.Ten ℝ

section
namespace EAlg.Weak
open scoped VacuumCollapse.Extensions.Matrix

open Set MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {m n : ℕ} {U : Set X} {ι : Type}

open Filter Micro
open scoped Topology ComplexConjugate

namespace WKB

/-- Values of a real linear functional on the two real unit vectors
at each lattice point, recorded as complex coefficients. -/
private def coeff {I : Type} (F : Arr I →ₗ[ℝ] ℝ) : Arr I :=
  fun k => ⟨F (unit k), F (Complex.I • unit k)⟩

private theorem coeff_pair {I : Type} {F : Arr I →ₗ[ℝ] ℝ} {w : Wt I} {C : ℝ}
    (hF : ∀ x, Ball w x 1 → |F x| ≤ C) (hc : Fits w⁻¹ (coeff F)) {x} (hx : Fits w x) :
    F x = (pair (coeff F) x).re := by
  apply HasSum.unique _ (Complex.hasSum_re (hc.hasSum_pair hx))
  have e (k) (z : ℂ) : (conj (coeff F k) * z).re = F (z • unit k) := by
    have : z • unit k = z.re • unit k + z.im • (Complex.I • unit k) := by
      conv => lhs; rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul]
      simp
    rw [this, map_add, map_smul, map_smul]
    simp [coeff, mul_comm]
  simp only [e]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D, hD, hCD⟩ : ∃ D : ℝ, 0 < D ∧ C < D*ε :=
    let ⟨_, h⟩ := exists_gt (max 0 (C/ε))
    ⟨_, (max_lt_iff.mp h).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp h).2⟩
  filter_upwards [hx.tendsto_proj D⁻¹ (by positivity)] with s hs
  rw [← map_sum, sum_unit, Real.dist_eq, ← map_sub]
  have hb := hs.rsmul D
  rw [abs_of_pos hD, mul_inv_cancel₀ hD.ne'] at hb
  have hl := lt_of_le_of_lt (hF _ hb) hCD
  rwa [map_smul, smul_eq_mul, abs_mul, abs_of_pos hD, mul_lt_mul_iff_right₀ hD] at hl

private theorem cut_hi (k : ℕ) : (4 : ℕ) / (2 : ℝ) < k + 3 :=
  lt_of_lt_of_le (show (4 : ℕ) / (2 : ℝ) < 3 by norm_num)
    (le_add_of_nonneg_left (by positivity))

private theorem synth_local {y : ι → Arr (Λ 4)} {C : ℝ}
    (hy : ∀ i, Ball (sob (n + 3)) (y i) C) (W : Set X) :
    LocalBounded n W (fun i => synth (y i)) :=
  have ht i := (hy i).tor_synth (cut_hi n)
  have h : (n : ℝ) + (4 : ℕ) / 2 < n + 3 := by gcongr; norm_num
  ⟨fun i _ _ => ((ht i).contDiff h).contDiffAt,
    fun _ _ _ => ⟨_, fun i x _ => (ht i).jnorm_le h x⟩⟩

local notation "Func" => (X → X) →ₗ[ℝ] ℝ

private def probe (T : Func) (u : X → X) : Arr (Λ 4) →ₗ[ℝ] ℝ where
  toFun a := T (fun x => (synth a x).re • u x)
  map_add' a b := by
    rw [map_add, ← map_add T]
    congr 1
    funext x
    rw [Pi.add_apply, Complex.add_re, add_smul]
    rfl
  map_smul' c a := by
    rw [RingHom.id_apply, synth.map_smul_of_tower, ← map_smul T]
    congr 1
    funext x
    simp [Complex.real_smul, mul_smul]

variable {g : ι → Connection} {B : ι → X → Mat 10 10} {L : ι → Func} {h : ι → X → X}
  {u : X → X}

private theorem probe_bd (hl : Order m U L) (hu : Test ∞ U u) (i) :
    ∃ C, ∀ a, Ball (sob (m + 3)) a 1 → |probe (L i) u a| ≤ C := by
  let σ := {a : Arr (Λ 4) // Ball (sob (m+3)) a 1}
  have hv : Packet m U (fun j : σ => u) := (hu.finite _).packet
  have hs := synth_local (fun j : σ => j.2) U
  have hw := (hs.prod hv.loc).map (fun z => z.1.re • z.2)
    ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_snd)
  obtain ⟨C, hC⟩ := hl (fun _ => i) _ (hv.post hw (fun _ _ h => by simp [h]))
  exact ⟨C, fun a ha => hC ⟨a, ha⟩⟩

private theorem probe_wave (T : Func) (u : X → X) (z : ℂ) (k) :
    probe T u (z • unit k) = T (wave z k • u) := by
  change T (fun x => (synth _ x).re • u x) = _
  rw [map_smul, synth_unit]
  rfl

variable (hl : Order m U L) (hs : ∀ i, Solves m U (g i) (B i) (L i) (h i))
  (hc : FieldCoeff (3*m + 2*(n+6)) U g B) (hh : LocalBounded (m+(n+6)) U h)
include hl hs hc hh

private theorem probe_decay (hu : Test ∞ U u) :
    ∃ C, ∀ i, Ball (sob (n+3)) (coeff (probe (L i) u)) C := by
  obtain ⟨C, hC⟩ := decay hl hs hc hh (z := 1) (by simp) hu
  obtain ⟨D, hD⟩ := decay hl hs hc hh (z := Complex.I) (by simp) hu
  refine ⟨_, fun i => (ball_one_sob (s := 3) (by norm_num)).dom_mul
    (show 0 ≤ |C+D| by positivity) (fun k => ?_)⟩
  rw [Pi.one_apply, norm_one, mul_one, Wt.inv_apply, ← div_eq_mul_inv, le_div_iff₀ (Wt.pos ..),
    mul_comm (sob _ k), mul_assoc]
  have e : sob (n+3) k * sob 3 k = brk (freq k) ^ (n+6) := by
    rw [← sob_nat]
    change (sob (n+3) * sob 3 : Wt (Λ 4)) k = _
    rw [← sob_add, add_assoc]
    norm_num
  rw [e]
  refine (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _)
    (pow_nonneg (brk_pos _).le _)).trans ?_
  change (|probe (L i) u _| + |probe (L i) u _|) * _ ≤ _
  rw [probe_wave, ← one_smul ℂ (unit k), probe_wave, add_mul]
  exact (add_le_add (hC i k) (hD i k)).trans (le_abs_self _)

/-- Scalar reconstruction formula on the period cell. -/
private theorem probe_integral (hu : Test ∞ U u) (W : Set X) (p : X) :
    ∃ y : ι → X → ℝ, LocalBounded n W y ∧
      ∀ i (f : X → ℝ), TPer f → ContDiff ℝ ∞ f →
        L i (f • u) = ∫ x in Metric.ball p (1/2), f x * y i x := by
  obtain ⟨_, hb⟩ := probe_decay hl hs hc hh hu
  refine ⟨_, (synth_local hb W).map _ Complex.reCLM.contDiff, fun i f hf hcd => ?_⟩
  let a := coeff (probe (L i) u)
  have ha : Fits (sob (n+3)) a := (hb i).fits
  have hw : Continuous (synth a) := ((hb i).tor_synth (cut_hi n)).continuous
  let t : X → ℂ := fun x => f x
  have ht : TPer t := fun x k => congrArg Complex.ofReal (hf x k)
  have ct : ContDiff ℝ ∞ t := Complex.ofRealCLM.contDiff.comp hcd
  have hm : Fits (sob (m+3))⁻¹ a := by
    rw [← sob_neg]
    exact ha.smono (neg_nonpos.mpr (by positivity) |>.trans (by positivity))
  obtain ⟨_, hF⟩ := probe_bd hl hu i
  calc L i (f • u)
    _ = probe (L i) u (analyze t) := by
      change _ = L i (fun x => (synth (analyze t) x).re • u x)
      rw [synth_analyze_smooth ht ct]
      rfl
    _ = (pair a (analyze t)).re := coeff_pair hF hm (fits_analyze_smooth ht ct _)
    _ = ∫ x, f x * (synth a x).re ∂tvol := by
      have e := pair_analyze (memLp_tvol hw _) (memLp_tvol ct.continuous _)
      rw [analyze_synth (ha.summable_sob (cut_hi n))] at e
      rw [e]
      change RCLike.re (_ : ℂ) = _
      rw [← integral_re]
      · simp [t, mul_comm]
      · exact integrable_tvol ((Complex.continuous_conj.comp hw).mul ct.continuous)
    _ = _ :=
      (TPer.integral_ball (fun x k => by rw [hf x k, tper_synth a x k]) p).symm

private theorem represent_here (ho : IsOpen U) {p} (hp : p ∈ U) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∃ y, LocalBounded n W y ∧
      ∀ i v, Test ∞ W v → L i v = pairing (y i) v := by
  let S := Metric.ball p (1/2)
  have hS := inter_mem (ho.mem_nhds hp) (show S ∈ 𝓝 p from Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨χ, hχ, e⟩ := cutoff hS
  obtain ⟨W, hW, hoW, hpW⟩ := mem_nhds_iff.mp (inter_mem hS e)
  let u (j : Fin 4) (x : X) : X := Pi.single j (χ x)
  have hu (j) : Test ∞ U (u j) :=
    (hχ.mono inter_subset_left).clm (ContinuousLinearMap.single ℝ (fun _ => ℝ) j)
  choose y hy he using fun j => probe_integral hl hs hc hh (hu j) W p
  let z i x j := y j i x
  have hz : LocalBounded n W z := LocalBounded.pi hy
  refine ⟨W, hoW, hpW, fun _ h => (hW h).1.1, z, hz, fun i v hv => ?_⟩
  let w j x : X := Pi.single j (v x j)
  have sum : ∑ j, w j = v := by
    funext x
    rw [Finset.sum_apply]
    exact Finset.univ_sum_single _
  rw [← sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f x := v x j
  have hf : Test ∞ W f := hv.clm (ContinuousLinearMap.proj j)
  have hw : Test ∞ W (w j) := hf.clm (ContinuousLinearMap.single ℝ (fun _ => ℝ) j)
  have hfS : Test ∞ S f := hf.mono fun _ h => (hW h).1.2
  have eq := periodSum_eqOn_ball ((subset_closure.trans hfS.inside.2).trans
    Metric.ball_subset_closedBall)
  have uw : periodSum f • u j = w j := by
    funext x
    change periodSum f x • (Pi.single j (χ x) : X) = Pi.single j (f x)
    rw [← Pi.single_smul, smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [eq hx]
      by_cases hx' : x ∈ W
      · rw [show χ x = 1 from (hW hx').2, mul_one]
      rw [hf.inside.off_eq hx', zero_mul]
    rw [hfS.inside.off_eq hx, hχ.inside.off_eq (fun h => hx h.2), mul_zero]
  specialize he j i _ (tper_periodSum f) (contDiff_periodSum hf.inside.1 hf.cd)
  rw [uw] at he
  rw [he, pairing_eq hw (hz.1 i)]
  simp only [w, single_dotProduct, z]
  change _ = ∫ x, f x * y j i x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (μ := volume)
    (fun x hx => by rw [hfS.inside.off_eq hx, zero_mul])]
  exact setIntegral_congr_fun measurableSet_ball fun x hx => by rw [eq hx]

/-- A finite-order distribution solving the elliptic system is
represented by a $C^n$ function (given sufficiently regular coefficients
and data). Uniform hypotheses give uniform local bounds. -/
theorem represent (ho : IsOpen U) :
    ∃ y, LocalBounded n U y ∧ ∀ i v, Test m U v → L i v = pairing (y i) v := by
  classical
  choose W hW hw hsub z hz eq using fun p : U => represent_here hl hs hc hh ho p.2
  let y i x := if hx : x ∈ U then z ⟨x, hx⟩ i x else 0
  have e (p i) : EqOn (y i) (z p i) (W p) := by
    intro x hx
    let q : U := ⟨x, hsub p hx⟩
    unfold y
    rw [dite_eq_left (hsub p hx)]
    exact eq_of_pairing ((hW q).inter (hW p))
      (fun x hx => (hz q).1 i x hx.1) (fun x hx => (hz p).1 i x hx.2)
      (fun v hv => (eq q i v (hv.mono inter_subset_left)).symm.trans
        (eq p i v (hv.mono inter_subset_right))) ⟨hw q, hx⟩
  have hw' (p : U) := (hW p).mem_nhds (hw p)
  have hy : LocalBounded n U y :=
    .of_local (fun x hx => ⟨_, hw' ⟨x, hx⟩, _, hz _, e _⟩)
  refine ⟨y, hy, fun i => Order.ext_test (M := fun j => pairing (y j))
    ho hl (order_pairing hy m) i ?_⟩
  exact test_local le_rfl (by simp)
    (fun _ _ _ _ h h' => by rw [map_add, map_add, h, h'])
    (fun x hx => ⟨_, hw' ⟨x, hx⟩, fun v hv =>
      (eq _ i v hv).trans (pairing_congr hv.inside (e _ i).symm)⟩)

end WKB

variable {g : Connection}

/-- The representative solves the elliptic equation pointwise. -/
theorem Solves.strong {B : X → Mat 10 10} {T : (X → X) →ₗ[ℝ] ℝ}
    {h y : X → X} (hs : Solves m U g B T h) (ho : IsOpen U)
    (hc : Coeff (m+2) U g B) {k : ℕ∞ω} (hh : Reg k U h) (hy : Reg 2 U y)
    (he : ∀ v, Test m U v → T v = pairing y v) :
    EqOn (elliptic g B y) h U := by
  have hc' := hc.lower (show 2 ≤ _ by omega)
  refine eq_of_pairing ho (hy.ell (n := 0) hc') hh (fun v hv => ?_)
  rw [← pair_ell hc' (hv.finite 2) hy,
    ← he _ ((hv.finite (m+2)).ell hc), hs v (hv.finite _)]

/-- Regularity for a weak solution of the adjoint of divergence. -/
theorem weak_kill {g : ι → Connection} (ho : IsOpen U) (hn : 1 ≤ n)
    {L : ι → (X → X) →ₗ[ℝ] ℝ} (hl : Order m U L)
    (hg : LocalBounded (3*m+2*n+11) U g)
    {h : ι → X → G} (hh : LocalBounded (m+n+7) U h)
    (hs : ∀ i s, Test ∞ U s → L i (dOp (g i) s) = pairing (h i) s) :
    ∃ y, LocalBounded n U y ∧
      (∀ i v, Test m U v → L i v = pairing (y i) v) ∧
      ∀ i, EqOn (killOp (g i) (y i)) (h i) U := by
  have hg' := hg.lower (show m ≤ _ by omega)
  have hg1 := hg.lower (show 0 ≤ _ by omega)
  have hord : Order (m+1) U (fun i => L i ∘ₗ dOp (g i)) :=
    fun p u hu => hl p _ (hu.d (hg'.pull p))
  have hs' i := Order.ext_test (L := fun j => L j ∘ₗ dOp (g j))
    (M := fun j => pairing (h j))
    ho hord (order_pairing hh _) i (hs i)
  have sol (i) : Solves m U (g i) 1 (L i) (dOp (g i) (h i)) := by
    intro v hv
    have e : matOp 1 (kOp (g i) v) = kOp (g i) v := funext fun x => one_mulVec (kOp (g i) v x)
    change L i (dOp (g i) (matOp 1 (kOp (g i) v))) = _
    rw [e]
    exact (hs' i _ (hv.k ((hg.1 i).lower_nat (by omega)))).trans
      (pair_k (g i) ((hh.1 i).lower_nat (show 1 ≤ _ by omega))
        (hv.lower_nat (show 1 ≤ _ by omega)))
  have cf : FieldCoeff (3*m+2*n+12) U g (fun _ => 1) :=
    ⟨hg, Reg.constant (fun _ _ => contDiffAt_const),
      fun _ _ _ => ⟨{1}, isCompact_singleton, by rintro _ rfl; exact PosDef.one,
        fun _ _ _ => rfl⟩⟩
  obtain ⟨y, hy, e⟩ := WKB.represent (n := n) hl sol
    (cf.lower (by omega))
    ((hh.dOp_bound (hg.lower (by omega))).lower (by omega)) ho
  refine ⟨y, hy, e, fun i => ?_⟩
  have hy1 := (hy.1 i).lower_nat hn
  have hK : EqOn (kOp (g i) (y i)) (h i) U := by
    refine eq_of_pairing ho (hy1.k (n := 0) (hg1.1 i)) (hh.1 i) (fun s ht => ?_)
    rw [← pair_d (g i) (ht.finite 1) hy1,
      ← e _ _ ((ht.finite _).d (hg'.1 i)), hs i s ht]
  exact fun x hx => (kOp_eq ((hy1 x hx).differentiableAt (by decide))).symm.trans (hK hx)

/-- Metric version. -/
theorem weak_killing {g : X → G} (ho : IsOpen U) (hn : 1 ≤ n)
    {L : ι → (X → X) →ₗ[ℝ] ℝ} (hl : Order m U L)
    (hg : Healthy (3*m+2*n+12 : ℕ) U g)
    {h : ι → X → G} (hh : LocalBounded (m+n+7) U h)
    (hs : ∀ i s, Test ∞ U s → L i (dOp (conn g) s) = pairing (h i) s) :
    ∃ y, LocalBounded n U y ∧
      (∀ i v, Test m U v → L i v = pairing (y i) v) ∧
      ∀ i, EqOn (K g (y i)) (h i) U := by
  exact weak_kill ho hn hl hg.conn.constant hh hs

end EAlg.Weak
end

section
namespace Gauge.Valid

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E}

/-- Factorization with bounded gauge norm, by Hahn–Banach. -/
theorem factor_bound (hp : p.Valid) (T : F →ₗ[ℝ] E) (ht : ∀ x, p.mem (T x))
    (L : F →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ x r, p (T x) r → |L x| ≤ C*r) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x r, p x r → |g x| ≤ C*r) ∧ ∀ x, g (T x) = L x := by
  let S := T.codRestrict hp.dom ht
  obtain ⟨s, hs⟩ := S.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.surjective_rangeRestrict)
  have e (x : S.range) : T (s x) = x.val.val :=
    congrArg (fun y : S.range => y.val.val) (LinearMap.congr_fun hs x)
  let N (x : hp.dom) := C * p.norm x
  have hm (a : ℝ) (ha : 0 < a) (x) : N (a • x) = a * N x := by
    change C * p.norm (a • x.val) = _
    rw [hp.norm_smul _ x.2, abs_of_pos ha, mul_left_comm]
  have ha (x y) : N (x+y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.norm_add_le x.2 y.2) hc
  have hb (x : S.range) : L (s x) ≤ N x :=
    (le_abs_self _).trans (hl _ (p.norm x.val) (by rw [e]; exact hp.self x.val.2))
  obtain ⟨f, hf, hfn⟩ := exists_extension_of_le_sublinear ⟨S.range, L ∘ₗ s⟩ N hm ha hb
  obtain ⟨g, hg⟩ := f.exists_extend
  have hg' (x r) (hx : p x r) : g x ≤ C*r := by
    let y : hp.dom := ⟨x, ⟨_, hx⟩⟩
    exact (LinearMap.congr_fun hg y).trans_le ((hfn y).trans
      (mul_le_mul_of_nonneg_left (hp.norm_le hx) hc))
  refine ⟨g, fun x r hx => abs_le'.mpr ⟨hg' x r hx, by rw [← map_neg]; exact hg' _ _ (hp.neg hx)⟩,
    fun x => ?_⟩
  let y := S.rangeRestrict x
  refine ((LinearMap.congr_fun hg (S x)).trans (hf y)).trans ?_
  have h0 : T (s y - x) = 0 := by rw [map_sub, e]; exact sub_self _
  have hz := hl (s y - x) 0 (by rw [h0]; exact hp.zero)
  rw [mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at hz
  exact hz

/-- Density by testing bounded annihilators. -/
theorem dense_of_annihilator (hp : p.Valid) (T : F →ₗ[ℝ] E) (ht : ∀ x, p.mem (T x))
    {y : E} (hy : p.mem y)
    (h : ∀ g : E →ₗ[ℝ] ℝ, (∀ x r, p x r → |g x| ≤ r) → (∀ x, g (T x) = 0) → g y = 0)
    {ε : ℝ} (he : 0 < ε) : ∃ x, p (T x - y) ε := by
  by_contra hn
  let S : (F × ℝ) →ₗ[ℝ] E := T.coprod (- LinearMap.toSpanSingleton ℝ _ y)
  have hs (x) : p.mem (S x) :=
    hp.add_mem (ht x.1) (hp.neg_mem (hp.smul_mem x.2 hy))
  let L : (F × ℝ) →ₗ[ℝ] ℝ := ε • LinearMap.snd _ _ _
  have hl : ∀ x r, p (S x) r → |L x| ≤ 1 * r := by
    rintro ⟨x, a⟩ r hr
    change |ε*a| ≤ _
    rw [abs_mul, abs_of_pos he, mul_comm, one_mul]
    obtain rfl|ha := eq_or_ne a 0
    · simpa using hp.nonneg hr
    change p (T x + -(a • y)) r at hr
    rw [← sub_eq_add_neg] at hr
    have hb := hp.smul a⁻¹ hr
    rw [abs_inv, smul_sub, inv_smul_smul₀ ha, ← map_smul] at hb
    rw [← le_inv_mul_iff₀ (abs_pos.mpr ha)]
    exact le_of_not_ge (fun hh => hn ⟨_, hp.mono hb hh⟩)
  obtain ⟨g, hg, e⟩ := hp.factor_bound S hs L zero_le_one hl
  simp only [one_mul] at hg
  have eq (x a) : g (T x + -(a • y)) = ε*a := e (x, a)
  have hz := h g hg (fun x => by simpa using eq x 0)
  exact he.ne (by simpa [hz] using eq 0 1)

end Gauge.Valid
end

/-! ## Density from a witness -/

namespace EAlg.Weak
open SmoothBranching.Extensions

open _root_.Set MeasureTheory _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {m : ℕ} {U : Set X} {ι : Type} {g : X → G}

def testSpace (k : ℕ∞ω) (U : Set X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (X → E) where
  carrier := {u | Test k U u}
  zero_mem' := Test.zero
  add_mem' := Test.add
  smul_mem' := fun _ _ h => Test.smul h _

theorem pairing_smul {I : Type} [Fintype I] (a : ℝ) (y u : X → I → ℝ) :
    pairing (a • y) u = a * pairing y u := by
  rw [← smul_eq_mul]
  change Tube.hamInt _ _ = a • Tube.hamInt _ _
  rw [← map_smul]
  congr 1
  exact funext fun x => dotProduct_smul a (u x) (y x)

/-- The witness rules out solutions of the homogeneous adjoint system. -/
theorem on_witness (ho : IsOpen U) (hg : Healthy 1 U g)
    {hom : Bool} (hw : Coord.NoSymmetry hom (fun x => mat (g x)) U)
    {b : ℝ} (hb : hom = false → b = 0)
    {y} (hy : Reg 2 U y) (hs : EqOn (K g y) (b • g) U) :
    EqOn y 0 U ∧ (U.Nonempty → b = 0) := by
  have hy0 : EqOn y 0 U := by
    refine hw y (-2*b) (fun h => by rw [hb h, mul_zero]) hy (fun x hx => ?_)
    have e := killing_j1 ((hg.1 x hx).differentiableAt one_ne_zero) y
    change mat (K g y x) = _ at e
    rw [hs hx, Pi.smul_apply, map_smul] at e
    rw [Pi.smul_apply, mul_smul, e, ← mul_smul]
    norm_num
  refine ⟨hy0, ?_⟩
  rintro ⟨x, hx⟩
  have e := K_zero_at (g := g) (hy0.eventuallyEq_of_mem (ho.mem_nhds hx))
  rw [hs hx, Pi.smul_apply, smul_eq_zero] at e
  refine e.resolve_right (fun h => hg.2 x hx ?_)
  simp [h]

/-- Density in any gauge bounded on test packets. When ruling
out homotheties too, we can additionally approximate a scalar
trace moment (on nonempty domains). -/
theorem density (ho : IsOpen U) (hg : Healthy (3*m+16 : ℕ) U g)
    {hom : Bool} (hw : Coord.NoSymmetry hom (fun x => mat (g x)) U)
    {p : Gauge (X → X)} (hp : p.Valid)
    (hd : ∀ {ι : Type} {u : ι → X → X}, Packet m U u → ∃ r, ∀ i, p (u i) r)
    {v} (hv : Test m U v) (b : ℝ) (hb : b ≠ 0 → U.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ s, Test ∞ U s ∧ p (D g s - v) ε ∧ (hom = true → |pairing g s - b| ≤ ε) := by
  let c : ℝ := if hom then 1 else 0
  let T := (dOp (conn g)).prod (c • pairing g) ∘ₗ (testSpace ∞ U G).subtype
  let q := p.prod (Gauge.ofNorm (E := ℝ))
  have hq : q.Valid := hp.prod Gauge.ofNorm_valid
  have mem (u) (hu : Test m U u) (a : ℝ) : q.mem (u, a) := by
    obtain ⟨_, h⟩ := hd (ι := Unit) hu.packet
    exact ⟨_, hp.mono (h ()) (le_max_left ..), le_max_right ..⟩
  have ht (s) : q.mem (T s) :=
    mem _ (((show Test ∞ U s.val from s.2).finite _).d (hg.lower_nat (by omega)).conn) _
  suffices ∃ s, q (T s - (v, c*b)) ε by
    obtain ⟨s, h⟩ := this
    have hs : Test ∞ U s.val := s.2
    refine ⟨s.val, hs, ?_, fun hh => ?_⟩
    · rw [← show dOp (conn g) s.val = D g s.val from
        funext fun x => dOp_conn (hs.cd.differentiable (by decide) x)]
      exact h.1
    · simpa [c, hh] using show |c*pairing g s.val - c*b| ≤ ε from h.2
  refine hq.dense_of_annihilator T ht (mem _ hv _) ?_ he
  intro F hf eq
  let L := F ∘ₗ LinearMap.inl _ _ _
  let a := c * F (0, 1)
  have split (u z) : F (u, c*z) = L u + a*z := by
    rw [show (u, c*z) = (u, 0) + (c*z) • ((0, 1) : (X → X) × ℝ) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, mul_right_comm]
    rfl
  have hord : Order m U (fun _ : Unit => L) := by
    intro _ _ u hu
    obtain ⟨r, h⟩ := hd hu
    exact ⟨r, fun i => hf (u i, 0) r ⟨h i, Gauge.ofNorm_valid.zero_of_nonneg (hp.nonneg (h i))⟩⟩
  have hr : Reg (3*m+16 : ℕ) U ((-a) • g) := fun x hx => contDiffAt_const.smul (hg.1 x hx)
  have hs (_ : Unit) s (ht : Test ∞ U s) : L (dOp (conn g) s) = pairing ((-a) • g) s := by
    rw [pairing_smul, neg_mul, ← add_eq_zero_iff_eq_neg, ← split]
    exact eq ⟨s, ht⟩
  obtain ⟨y, hy, e, hK⟩ := weak_killing (L := fun _ => L) ho (n := 2) (by decide)
    hord hg (hr.constant.lower (by omega)) hs
  obtain ⟨hz, ha⟩ := on_witness ho (hg.lower_nat (show 1 ≤ _ by omega)) hw
    (fun hh => by simp [a, c, hh]) (hy.1 ()) (hK ())
  rw [split, e () v hv, pairing_congr hv.inside hz, pairing_zero, zero_add]
  by_cases h : b = 0
  · rw [h, mul_zero]
  rw [neg_eq_zero.mp (ha (hb h)), zero_mul]

/-- Local uniform derivative gauge. -/
def supGauge (m : ℕ) (H : Set X) : Gauge (X → X) :=
  ⟨fun v r => 0 ≤ r ∧ Reg m H v ∧ ∀ x ∈ H, jnorm m v x ≤ r⟩

theorem supGauge_valid (m H) : (supGauge m H).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h le := ⟨h.1.trans le, h.2.1, fun x hx => (h.2.2 x hx).trans le⟩
  closed _ r h :=
    ⟨le_of_forall_gt_imp_ge_of_dense (fun s hs => (h s hs).1), (h _ (lt_add_one r)).2.1,
     fun x hx => le_of_forall_gt_imp_ge_of_dense fun s hs => (h s hs).2.2 x hx⟩
  zero := ⟨le_rfl, fun _ _ => contDiffAt_const, fun _ _ => by rw [jnorm_zero_fun]⟩
  add _ _ _ _ h k :=
    ⟨add_nonneg h.1 k.1, fun x hx => (h.2.1 x hx).add (k.2.1 x hx), fun x hx =>
      (jnorm_add (h.2.1 x hx) (k.2.1 x hx)).trans (add_le_add (h.2.2 x hx) (k.2.2 x hx))⟩
  smul c _ _ h :=
    ⟨mul_nonneg (abs_nonneg _) h.1, fun x hx => contDiffAt_const.smul (h.2.1 x hx), fun x hx =>
      (jnorm_const_smul c (h.2.1 x hx)).trans_le
        (mul_le_mul_of_nonneg_left (h.2.2 x hx) (abs_nonneg _))⟩

theorem supGauge_packet (H) {u : ι → X → X} (hu : Packet m U u) :
    ∃ r, ∀ i, supGauge m H (u i) r := by
  obtain ⟨r, hr, h⟩ := hu.bound
  exact ⟨r, fun i => ⟨hr, fun _ _ => (hu.test i).cd.contDiffAt, fun x _ => h i x⟩⟩

theorem density_zero (ho : IsOpen U) (hg : Healthy 16 U g)
    {hom : Bool} (hw : Coord.NoSymmetry hom (fun x => mat (g x)) U)
    {v} (hv : Test 0 U v) (b : ℝ) (hb : b ≠ 0 → U.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ s, Test ∞ U s ∧ (∀ x, ‖D g s x - v x‖ ≤ ε) ∧
      (hom = true → |pairing g s - b| ≤ ε) := by
  obtain ⟨s, hs, h, hb⟩ := density (m := 0) ho hg hw
    (supGauge_valid 0 univ) (supGauge_packet univ) hv b hb he
  exact ⟨s, hs, fun x => (norm_le_jnorm 0 (D g s - v) x).trans (h.2.2 x trivial), hb⟩

/-! ## Extraction of pure gauges -/

theorem to_generator (ho : IsOpen U) (hg : Healthy m U g) (hm : 1 ≤ m)
    {y : ι → X → X} (hy : LocalBounded m U y) :
    ∃ v, LocalBounded m U v ∧ ∀ i,
      EqOn (J g (v i)) (K g (y i)) U ∧ ∀ x, y i x = 0 → v i x = 0 := by
  let a x := (mat (g x))⁻¹
  let r : ℝ := -1/2
  let v i x := a x *ᵥ (r • y i x)
  have ha : Reg m U a := fun x hx =>
    (mat.contDiff.contDiffAt.comp x (hg.1 x hx)).matrix_inv (hg.2 x hx)
  have hv : LocalBounded m U v :=
    (ha.constant.prod hy).map (fun p => p.1 *ᵥ (r • p.2))
      (contDiff_fst.matrix_mulVec (contDiff_snd.const_smul r))
  refine ⟨v, hv, fun i => ⟨?_, fun x h => by simp [v, h]⟩⟩
  intro x hx
  have e : EqOn (Lower g (v i)) (r • y i) U := by
    intro z hz
    unfold Lower v a
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.2 z hz)),
      one_mulVec]
    rfl
  have hK : K g (Lower g (v i)) x = K g (r • y i) x := by
    rw [K, K, WJ.j1_congr (e.eventuallyEq_of_mem (ho.mem_nhds hx))]
  have cy : DifferentiableAt ℝ (y i) x :=
    ((hy.lower hm).1 i x hx).differentiableAt one_ne_zero
  rw [J_eq (hg.lower_nat hm) ((hv.lower hm).1 i) hx, hK,
    ← kOp_conn (cy.const_smul r), map_smul, Pi.smul_apply, kOp_conn cy, ← mul_smul]
  norm_num [r]

private theorem extract {n : ℕ} (hn : 1 ≤ n)
    {H : Set X} (ho : IsOpen U) (hH : IsOpen (U \ H))
    (hg : Healthy (3*m+2*n+12 : ℕ) U g)
    {h : ι → X → G} (hh : LocalBounded (m+n+7) U h)
    {C : ℝ}
    (he : ∀ i (s : X → G), ContDiff ℝ ∞ s → Inside U s → ∀ r : ℝ, 0 < r →
      (∀ x ∈ U ∩ H, jnorm m (D g s) x ≤ r) →
      |∫ x, s x ⬝ᵥ h i x| ≤ C * r) :
    ∃ v, LocalBounded n U v ∧
      ∀ i, EqOn (J g (v i)) (h i) U ∧ EqOn (v i) 0 (U \ H) := by
  let H' := U ∩ H
  let T := dOp (conn g) ∘ₗ (testSpace ∞ U G).subtype
  have ht (s) : (supGauge m H').mem (T s) := by
    have hs : Test ∞ U s.val := s.2
    have ht : Test m U (T s) := (hs.finite _).d (hg.lower_nat (by omega)).conn
    obtain ⟨r, hr⟩ := supGauge_packet H' (ι := Unit) ht.packet
    exact ⟨r, hr ()⟩
  have factor (i) := (supGauge_valid m H').factor_bound T ht
    (pairing (h i) ∘ₗ (testSpace ∞ U G).subtype) (abs_nonneg C) ?_
  swap
  · intro s r hr
    have hs : Test ∞ U s.val := s.2
    change |pairing (h i) s.val| ≤ _
    rw [pairing_eq hs (hh.1 i)]
    refine ge_of_tendsto (tendsto_const_nhds.mul
      (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi r)))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have eq : T s = D g s.val := funext fun x => dOp_conn (hs.cd.differentiable (by decide) x)
    have hp := lt_of_le_of_lt hr.1 ht
    refine (he i s.val hs.cd hs.inside t hp ?_).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) hp.le)
    rw [← eq]
    exact fun x hx => (hr.2.2 x hx).trans (le_of_lt ht)
  choose L hb hs using factor
  have hl : Order m U L := by
    intro σ p u hu
    obtain ⟨r, hr⟩ := supGauge_packet H' hu
    exact ⟨_, fun i => hb _ _ _ (hr i)⟩
  obtain ⟨y, hy, e, hK⟩ := weak_killing (L := L) ho hn hl hg hh
    (fun i s htest => hs i ⟨s, htest⟩)
  obtain ⟨v, hv, hJ⟩ := to_generator ho (hg.lower_nat (by omega)) hn hy
  refine ⟨v, hv, fun i => ⟨(hJ i).1.trans (hK i), ?_⟩⟩
  suffices EqOn (y i) 0 (U \ H) from fun x hx => (hJ i).2 x (this hx)
  refine eq_of_pairing hH (fun x hx => hy.1 i x hx.1)
    (l := 0) (fun _ _ => contDiffAt_const) (fun u hu => ?_)
  rw [pairing_zero, ← e _ _ ((hu.finite _).mono sdiff_subset)]
  apply abs_nonpos_iff.mp
  refine (hb i u 0 ⟨le_rfl, fun _ _ => (hu.finite _).cd.contDiffAt, ?_⟩).trans (mul_zero _).le
  intro x hx
  rw [jnorm_congr (hu.inside.off (fun h => h.2 hx.2)), jnorm_zero_fun]

theorem buildAPI : API where
  dense ho _ hg hw _ hv hi _ he := by
    obtain ⟨s, hs, h, -⟩ := density_zero ho (hg.of_le (by decide)) hw
      ⟨contDiff_zero.mpr hv, hi⟩ 0 (by simp) he
    exact ⟨s, hs.cd, hs.inside, h⟩
  pure ho hH _ hg _ _ hh _ he := extract (m := 500) (n := 100) (by decide) ho hH
    (hg.of_le (by decide)) (hh.lower (by decide)) he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.EAlg.Weak.buildAPI

end EAlg.Weak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
