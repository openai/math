module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Symmetric positive systems on the torus and the cylinder

Given finite-dimensional target and fixed bilinear pairing,
uniform H^K solvability for systems B ∂ + C
with B symmetric small in H^K
and C uniformly coercive, bounded in H^K.
Proof by energy estimates including on Galerkin sections.

Then spot frames give global solutions on the cylinder, in uniform local
Sobolev, for symmetric-positive systems with a large potential (`Sys.Sound.runs`).
As a consequence also in a causal setting with permanent radial weight:
see `Sys.Sound.ready`, working with an equivalent tilted weight from
the energy argument. Finally we give a version with pseudodifferential-like
feedback (`Sys.Sound.reactive`), needing control and a gain on high norms of
the feedback operator but with smallness only in low norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Filter Cyl
open scoped ContDiff Topology FastInstances
open Micro MeasureTheory
open scoped ComplexConjugate

namespace Wheel

/-! ## Galerkin projection -/

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] {u v f : V n → E} {r s R : ℝ}

open Micro.Physical

def proj (R : ℝ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  lift (projOp (freqBall n R))

lemma sent (R : ℝ) (f : V n → E) : Sends (projOp (freqBall n R)) f (proj R f) :=
  sends_freqBall _ _

lemma pin (R : ℝ) (f : V n → E) : proj R (proj R f) = proj R f := by
  have h := sent R f
  refine (sent _ _).unique ⟨h.per, h.continuous, fun L => ?_⟩
  rw [h.ray]
  funext k
  simp only [projOp_apply]; split <;> rfl

def On (R : ℝ) (u : V n → E) : Prop := proj R u = u

lemma On.eq (hu : On R u) : proj R u = u := hu

lemma On.sent (hu : On R u) : Sends (projOp (freqBall n R)) u u :=
  by simpa only [hu.eq] using Wheel.sent R u

lemma smooth (R : ℝ) (f : V n → E) : ContDiff ℝ ∞ (proj R f) :=
  smooth_trunc_freq _ _

lemma On.per (hu : On R u) : TPer u := hu.sent.per

lemma On.cd (hu : On R u) {k : ℕ} : ContDiff ℝ k u :=
  hu.eq ▸ (smooth R u).of_le (WithTop.coe_le_coe.mpr le_top)

lemma On.c1 (hu : On R u) : ContDiff ℝ 1 u := by simpa using hu.cd (k := 1)

lemma through (hp : TPer u) (hc : ContDiff ℝ 1 u) (R : ℝ) (i : Fin n) :
    proj R (pd i u) = pd i (proj R u) := by
  have S := sent R u
  have s := sends_pd S.per ((smooth R u).of_le (by simp)) i
  refine (sent _ _).unique ⟨s.per, s.continuous, fun L => ?_⟩
  rw [s.ray, S.ray, (sends_pd hp hc i).ray]
  funext k
  simp [projOp_apply, diffOp_apply]

lemma On.pd (hu : On R u) (i : Fin n) : On R (pd i u) := by
  rw [On, through hu.per hu.c1, hu.eq]

def space (R : ℝ) : Submodule ℝ (V n → E) := LinearMap.range (proj R)

lemma space_on (u : space (E := E) (n := n) R) : On R u.val := by
  rcases u with ⟨_, y, rfl⟩
  exact pin _ _

instance (R : ℝ) : FiniteDimensional ℝ (space (E := E) (n := n) R) := by
  let S := space (E := E) (n := n) R
  let A (u : S) (k : Λ n) : (E →L[ℝ] ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun L => rayAnalyze L u.val k
      map_add' := by
        intro L M
        simp only [rayAnalyze_def, add_apply, Complex.ofReal_add]
        rw [← Pi.add_def, map_add]; rfl
      map_smul' := by
        intro c L
        simp only [rayAnalyze_def, smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply]
        rw [show (fun x => (c : ℂ) * ↑(L (u.val x))) = (c : ℂ) • (fun x => (L (u.val x) : ℂ)) by rfl,
          map_smul, Pi.smul_apply, Complex.coe_smul] }
  let B : S →ₗ[ℝ] (freqBall n R → (E →L[ℝ] ℝ) →ₗ[ℝ] ℂ) :=
    { toFun := fun u k => A u k
      map_add' := by
        intro u v
        funext k
        refine LinearMap.ext fun L => congrFun (map_add (rayAnalyze L) u.val v.val) k
      map_smul' := by
        intro c u
        funext k
        refine LinearMap.ext fun L => congrFun (map_smul (rayAnalyze L) c u.val) k }
  refine FiniteDimensional.of_injective B fun u v h => Subtype.ext ?_
  have U := space_on u
  have V := space_on v
  refine eq_of_ray U.per U.sent.continuous V.per V.sent.continuous fun L => ?_
  rw [U.sent.ray L, V.sent.ray L]
  funext k
  rw [projOp_apply, projOp_apply]
  split
  · exact DFunLike.congr_fun (congrFun h ⟨k, ‹_›⟩) L
  · rfl

lemma On.orthogonal (hu : On R u) (hv : Continuous v) (b : Pairing E) :
    ∫ x, b (u x) (v x) ∂tvol = ∫ x, b (u x) (proj R v x) ∂tvol := by
  let m := Module.finBasis ℝ E
  let L i := (m.coord i).toContinuousLinearMap
  have hc := hu.c1.continuous
  have e (w : V n → E) (hw : Continuous w) :
      ∫ x, b (u x) (w x) ∂tvol = ∑ i, ∫ x, L i (u x) * b (m i) (w x) ∂tvol := by
    rw [← integral_finsetSum]
    · congr 1; funext x
      conv => lhs; rw [← m.sum_repr (u x), map_sum, sum_apply]
      simp only [map_smul]; rfl
    · exact fun i _ => integrable_tvol (((L i).continuous.comp hc).mul
        ((b (m i)).continuous.comp hw))
  have hc' := (Wheel.sent R v).continuous
  rw [e _ hv, e _ hc']
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_injective ?_
  let M := b (m i)
  have form (w : V n → E) (hw : Continuous w) :
      HasSum (fun k => conj (rayAnalyze (L i) u k) * rayAnalyze M w k)
        ((∫ x, L i (u x) * M (w x) ∂tvol : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, rayAnalyze_def, rayAnalyze_def]
    simpa only [Complex.ofReal_mul, Complex.conj_ofReal, Function.comp_def] using hasSum_analyze_pair
      (memLp_tvol (Complex.continuous_ofReal.comp ((L i).continuous.comp hc)) 2)
      (memLp_tvol (Complex.continuous_ofReal.comp (M.continuous.comp hw)) 2)
  exact (form v hv).unique ((form _ hc').congr_fun (fun k => by
    rw [(Wheel.sent R v).ray, hu.sent.ray, projOp_apply, projOp_apply]
    split
    · rfl
    · simp))

/-! ## The system -/

variable {P : Sys n E} {b : Pairing E} {M c δ : ℝ} {K k : ℕ}

section
open SmoothBranching.Extensions
open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

def app (A : V n → Endo E) (u : V n → E) (x : V n) : E := A x (u x)

def act (P : Sys n E) (u : V n → E) : V n → E :=
  (∑ i, app (P.B i) (pd i u)) + app P.C u

omit [FiniteDimensional ℝ E] in
lemma act_apply (P : Sys n E) (u : V n → E) (x : V n) :
    act P u x = ∑ i, P.B i x (pd i u x) + P.C x (u x) := by
  rw [act, Pi.add_apply, Finset.sum_apply]; rfl

structure Clean (P : Sys n E) (b : Pairing E) (K : ℕ) (c M δ : ℝ) : Prop where
  high : 1 + n / 2 < (K : ℝ)
  B (i : Fin n) : TorBall (sob K) (P.B i) δ
  C : TorBall (sob K) P.C M
  sym : ∀ x, P.Sym b x
  pos : ∀ x u, c * ‖u‖ ^ 2 ≤ b u (P.C x u)

omit [FiniteDimensional ℝ E] in
lemma Clean.mono (h : Clean P b K c M δ) (hδ : δ ≤ s) : Clean P b K c M s :=
  { h with B := fun i => (h.B i).mono hδ }

lemma Clean.cb (h : Clean P b K c M δ) (i : Fin n) : ContDiff ℝ 1 (P.B i) :=
  (h.B i).contDiff (k := 1) (by simpa using h.high)

lemma Clean.cc (h : Clean P b K c M δ) : ContDiff ℝ 1 P.C :=
  h.C.contDiff (k := 1) (by simpa using h.high)

omit [FiniteDimensional ℝ E] in
lemma Clean.per (h : Clean P b K c M δ) (hp : TPer u) : TPer (act P u) := by
  intro x l
  simp only [act_apply, fun i => (h.B i).per x l, h.C.per x l, hp x l, fun i => hp.pd i x l]

omit [FiniteDimensional ℝ E] in
lemma Clean.ct (h : Clean P b K c M δ) (hc : ContDiff ℝ 1 u) : Continuous (act P u) := by
  rw [show act P u = _ by exact funext (act_apply P u)]
  exact (continuous_finsetSum _ (fun i _ => (h.B i).continuous.clm_apply
    (hc.pd i (m := 0) (by simp)).continuous)).add (h.C.continuous.clm_apply hc.continuous)

def dp (P : Sys n E) (i : Fin n) : Sys n E := ⟨fun j => pd i (P.B j), pd i P.C⟩

lemma Clean.comm (h : Clean P b K c M δ) (hu : On R u) (i : Fin n) :
    proj R (act P (pd i u)) =
      pd i (proj R (act P u)) - proj R (act (dp P i) u) := by
  have bi (j : Fin n) : ContDiff ℝ 1 (app (P.B j) (pd j u)) :=
    (h.cb j).clm_apply (hu.pd j).c1
  have s : ContDiff ℝ 1 (∑ j, app (P.B j) (pd j u)) :=
    by simpa only [← Finset.sum_apply] using ContDiff.sum (s := Finset.univ) fun j _ => bi j
  have t : ContDiff ℝ 1 (app P.C u) := h.cc.clm_apply hu.c1
  rw [← through (h.per hu.per) (s.add t), eq_sub_iff_add_eq, ← map_add, add_comm]
  congr 1
  funext x
  rw [Pi.add_apply, act_apply, act_apply, act, pd_add (s.differentiable one_ne_zero x)
    (t.differentiable one_ne_zero x), pd_sum fun j _ => (bi j).differentiable one_ne_zero x,
    add_add_add_comm, ← Finset.sum_add_distrib]
  unfold app
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (pd_clm_apply
    (h.cc.differentiable one_ne_zero x) (hu.c1.differentiable one_ne_zero x)).symm
  rw [pd_clm_apply ((h.cb j).differentiable one_ne_zero x)
    ((hu.pd j).c1.differentiable one_ne_zero x),
    pd_comm (hu.cd (k := 2)).contDiffAt]
  rfl

/-! ## Low energy -/

def tiny (n : ℕ) (b : Pairing E) (K : ℕ) (c δ : ℝ) : Prop :=
  ‖b‖ * (n * (embedC n (K - 1) * δ)) ≤ c

omit [FiniteDimensional ℝ E] in
lemma tiny_ex (n : ℕ) (b : Pairing E) (K : ℕ) (hc : 0 < c) :
    ∃ δ > 0, tiny n b K c δ := by
  have h : Continuous (fun d => ‖b‖ * (n * (embedC n (K - 1) * d))) := by fun_prop
  have he : ∀ᶠ d in 𝓝[>] 0, tiny n b K c d :=
    (h.continuousAt (x := 0)).continuousWithinAt (Iic_mem_nhds (by simpa using hc))
  exact (eventually_mem_nhdsWithin.and he).exists

lemma Clean.coerce (h : Clean P b K c M δ) (hd : tiny n b K c δ) (hu : ContDiff ℝ 1 u)
    (x : V n) :
    ∑ i, pd i (P.flux b u i) x + c * ‖u x‖ ^ 2 ≤ 2 * b (u x) (act P u x) := by
  let Q : Sys n E := ⟨P.B, 0⟩
  have he : P.C x = (Q.shift P.C 1).C x := by simp [Q, Sys.shift]
  rw [act_apply, he, show c = 2 * 1 * c - c by rarith]
  refine Sys.energy (P := Q) (h.sym x) _ (fun i => pd i u x)
    (fun i => pd i (P.B i) x) (fun i => pd i (P.flux b u i) x)
    ?_ zero_le_one (h.pos _ _) ?_
  · intro i
    have du := hu.differentiable one_ne_zero x
    have db := (h.cb i).differentiable one_ne_zero x
    unfold Sys.flux
    rw [pd_bilinear b du (db.clm_apply du), pd_clm_apply db du]
  · simp only [Q, Pi.zero_apply, add_zero, sub_zero]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg b)) hd
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (norm_sum_le_of_le (s := Finset.univ) fun i _ =>
        ((h.B i).pd_lower (h.cb i) i).norm_le_sob (by rarith [h.high]) x)

def lowCost (b : Pairing E) (c : ℝ) : ℝ := 2 * ‖b‖ * frameCost E / c

lemma lowCost_nonneg (b : Pairing E) (hc : 0 < c) : 0 ≤ lowCost b c :=
  div_nonneg (mul_nonneg (by positivity) (frameCost_nonneg E)) hc.le

/-- Common low estimate for the exact and Galerkin equations. -/
lemma Clean.low (h : Clean P b K c M δ) (hd : tiny n b K c δ) (hc : 0 < c)
    (hp : TPer u) (hu : ContDiff ℝ 1 u) (hf : TorBall 1 f r)
    (he : ∫ x, b (u x) (act P u x) ∂tvol = ∫ x, b (u x) (f x) ∂tvol) :
    TorBall 1 u (lowCost b c * r) := by
  have ub := b.continuous.comp' hu.continuous
  have ib := integrable_tvol (ub.clm_apply (h.ct hu))
  have ibf := integrable_tvol (ub.clm_apply hf.continuous)
  have cu : Integrable (fun x => ‖u x‖^2) tvol := integrable_tvol (hu.continuous.norm.pow 2)
  have cf : Integrable (fun x => ‖f x‖^2) tvol := integrable_tvol (hf.continuous.norm.pow 2)
  have jp (i) : TPer (P.flux b u i) := by
    intro x k
    rw [Sys.flux, hp, (h.B i).per]; rfl
  have jc (i) : ContDiff ℝ 1 (P.flux b u i) :=
    (b.contDiff.comp hu).clm_apply ((h.cb i).clm_apply hu)
  have ji (i) := integrable_tvol ((jc i).pd (m := 0) i (by simp)).continuous
  have js := integrable_finsetSum Finset.univ (fun i _ => ji i)
  have first := integral_mono (js.add (cu.const_mul c)) (ib.const_mul 2) (h.coerce hd hu)
  simp only [Pi.add_apply] at first
  rw [integral_add js (cu.const_mul c), integral_finsetSum _ (fun i _ => ji i),
    integral_const_mul, integral_const_mul, he,
    Finset.sum_eq_zero (fun i _ => (jp i).integral_pd (jc i) i), zero_add] at first
  have young (x : V n) : 4*c * b (u x) (f x) ≤
      c^2 * ‖u x‖^2 + (2*‖b‖)^2 * ‖f x‖^2 := by
    have bnd := (le_abs_self _).trans (b.le_opNorm₂ (u x) (f x))
    rarith [mul_le_mul_of_nonneg_left bnd hc.le, sq_nonneg (c*‖u x‖ - 2*‖b‖*‖f x‖)]
  have snd := integral_mono (ibf.const_mul (4*c))
    ((cu.const_mul (c^2)).add (cf.const_mul ((2*‖b‖)^2))) young
  simp only [Pi.add_apply] at snd
  rw [integral_const_mul, integral_add (cu.const_mul _) (cf.const_mul _),
    integral_const_mul, integral_const_mul] at snd
  refine torBall_of_integral hp hu.continuous (mul_nonneg (lowCost_nonneg _ hc) hf.nonneg) ?_
  rw [lowCost, div_mul_eq_mul_div, div_pow, le_div_iff₀ (sq_pos_of_pos hc)]
  rarith [mul_le_mul_of_nonneg_left first hc.le, snd,
    mul_le_mul_of_nonneg_left hf.l2 (sq_nonneg (2*‖b‖))]

/-! ## Higher energy -/

-- Ordinary version of the TorBoxAPI estimate (compare bilin_loc_bound).

lemma prod_estimate [TorBoxAPI] {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (h : SobProd n r s s) :
    ∃ D > 0, ∀ {a t} {g : V n → E} {y : V n → F}, TorBall (sob r) g a →
      TorBall (sob s) y t → TorBall (sob s) (fun x => L (g x) (y x)) (D * (a * t)) := by
  obtain ⟨D, hd, he⟩ := (torGauge_valid (sob s)).extract_bound
    (fun i : ((V n → E) × (V n → F)) × ℝ × ℝ =>
      torGauge (sob r) i.1.1 i.2.1 ∧ torGauge (sob s) i.1.2 i.2.2)
    (fun i x => L (i.1.1 x) (i.1.2 x)) (fun i => i.2.1 * i.2.2) (fun _ hi =>
      let ⟨hf, hg⟩ := eventually_and.mp hi
      Ultra.GBound.tor_bilin (.of_ball hf) (.of_ball hg) L h)
  refine ⟨D, hd, fun {a t g y} hg hy => ?_⟩
  rw [← abs_of_nonneg (mul_nonneg hg.nonneg hy.nonneg)]
  exact he ((g,y),a,t) ⟨hg,hy⟩

def Bound (n : ℕ) (b : Pairing E) (K k : ℕ) (c M δ H : ℝ) : Prop :=
  ∀ {P : Sys n E}, Clean P b K c M δ →
    ∀ {R u}, On R u → ∀ {r}, TorBall (sob k) (proj R (act P u)) r →
      TorBall (sob k) u (H * r)

lemma grow [TorBoxAPI] (b : Pairing E) (hk : k+1 ≤ K) (hK : 1 + n / 2 < (K : ℝ))
    (hM : 0 ≤ M) {H : ℝ} (hH : 0 ≤ H)
    (ih : Bound n b K k c M δ H) :
    ∃ d > 0, ∃ J ≥ 0, Bound n b K (k+1) c M (min δ d) J := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hn' : (0:ℝ) ≤ n + 1 := by rarith [hn]
  obtain ⟨D, hD, prod⟩ := prod_estimate (ContinuousLinearMap.id ℝ (Endo E))
    (show SobProd n (K - 1) k k from .self_right (by rarith [hK])
      (by rarith [hK, hn, Nat.cast_nonneg (α := ℝ) k])
      (by rarith [show (k : ℝ) + 1 ≤ K by exact_mod_cast hk]))
  let T : ℝ := (n + 1) * H * n * D
  let J : ℝ := (n + 1) * H * (1 + D * M * H)
  have h2 : 0 < 2*T + 1 := by unfold T; rarith [hn' * hH * hn * hD]
  let d := 1 / (2*T + 1)
  have hd : 0 < d := one_div_pos.mpr h2
  refine ⟨d, hd, 2*J, by unfold J; rarith [hn' * hH, hn' * hH * hD * hM * hH], ?_⟩
  intro Q hQ R u hu r hf
  push_cast at hf ⊢
  let p : Gauge (V n → E) := torGauge (sob (k+1))
  have hp : p.Valid := torGauge_valid _
  let A := p.norm u
  have haut : TorBall (sob (k+1)) u A :=
    hp.self (tor_mem_smooth hu.per (hu.eq ▸ smooth R u) _)
  have hA := haut.nonneg
  have low := ih (hQ.mono (min_le_left ..)) hu (hf.wmono (sob_mono (by rarith)))
  let err : ℝ := n * (D * (d * A)) + D * (M * (H * r))
  have hr := hf.nonneg
  have he : 0 ≤ err := by unfold err; rarith [hn * hD * hd * hA, hD * hM * hH * hr]
  have deriv (i : Fin n) : TorBall (sob k) (pd i u) (H * (r + err)) := by
    refine ih (hQ.mono (min_le_left ..)) (hu.pd i) ?_
    rw [hQ.comm hu]
    refine TorBall.sub ?_ ?_
    · simpa using hf.pd_lower ((smooth _ _).of_le (by simp)) i
    · refine TorBall.trunc_freq (TorBall.add ?_ ?_) _
      · have hh (j : Fin n) : TorBall (sob k) (app (pd i (Q.B j)) (pd j u)) (D * (d * A)) :=
          prod (((hQ.B j).mono (min_le_right ..)).pd_lower (hQ.cb j) i)
            (by simpa using haut.pd_lower hu.c1 j)
        simpa only [dp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          TorBall.sum (t := Finset.univ) fun j _ => hh j
      · exact prod (hQ.C.pd_lower hQ.cc i) low
  have high := (low.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hH)).pd_higher
    hu.c1 deriv
  have h : A ≤ J*r + T*d*A :=
    le_trans (hp.norm_le high) (le_of_eq (by unfold J T err; rarith))
  have half : T*d ≤ 1/2 := by
    unfold d; rw [mul_one_div, div_le_iff₀ h2]
    rarith
  exact haut.mono (by rarith [h, mul_le_mul_of_nonneg_right half hA])

lemma estimated [TorBoxAPI] (b : Pairing E) (hk : k ≤ K)
    (hK : 1 + n / 2 < (K : ℝ)) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ d > 0, ∃ H ≥ 0, Bound n b K k c M d H := by
  induction k with
  | zero =>
    obtain ⟨d, hd, he⟩ := tiny_ex n b K hc
    refine ⟨d, hd, lowCost b c, lowCost_nonneg b hc, ?_⟩
    intro Q h R u hu r hf
    rw [Nat.cast_zero, sob_zero] at hf ⊢
    exact h.low he hc hu.per hu.c1 hf (hu.orthogonal (h.ct hu.c1) b)
  | succ k ih =>
    obtain ⟨d, hd, H, hH, h⟩ := ih (by omega)
    obtain ⟨d', hd', he⟩ := grow b hk hK hM hH h
    exact ⟨_, lt_min hd hd', he⟩

/-! ## Existence -/

omit [FiniteDimensional ℝ E] in
lemma act_sub (P : Sys n E) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    act P (u - v) = act P u - act P v := by
  funext x
  simp only [Pi.sub_apply, act_apply, pd_sub (hu x) (hv x), map_sub, Finset.sum_sub_distrib]
  abel

end

def compression (P : Sys n E) (R : ℝ) : Module.End ℝ (space (E := E) (n := n) R) :=
  (proj (E := E) (n := n) R).rangeRestrict.comp
    ({ toFun := fun u => act P u.val
       map_add' := by
         intro u v
         rw [← sub_eq_iff_eq_add, ← act_sub P ((space_on (u+v)).c1.differentiable one_ne_zero)
           ((space_on v).c1.differentiable one_ne_zero)]
         simp
       map_smul' := by
         intro a u
         change act P (a • u.val) = a • act P u.val
         funext x
         simp only [Pi.smul_apply, act_apply, pd_const_smul, map_smul, smul_add,
           Finset.smul_sum] } : space (E := E) (n := n) R →ₗ[ℝ] (V n → E))

variable {H : ℝ}

lemma finiteSolve (h : Clean P b K c M δ) (hB : Bound n b K K c M δ H)
    (hf : TorBall (sob K) f r) (R : ℝ) :
    ∃ u, proj R (act P u) = proj R f ∧ TorBall (sob K) u (H * r) := by
  have hj : Function.Injective (compression P R) := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => Subtype.ext ?_
    have he : proj R (act P u.val) = 0 := congrArg Subtype.val hu
    have hz := hB h (space_on u) (r := 0) (he.symm ▸ (torGauge_valid _).zero)
    rw [mul_zero] at hz
    exact hz.eq_zero
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hj ⟨proj R f, f, rfl⟩
  have he : proj R (act P u.val) = proj R f := congrArg Subtype.val hu
  exact ⟨_, he, hB h (space_on u) (by rw [he]; exact hf.trunc_freq R)⟩

open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

lemma Clean.transport [TorBoxAPI] (h : Clean P b K c M δ) :
    ∃ D > 0, ∀ {u}, ContDiff ℝ 1 u → ∀ {r}, TorBall (sob 1) u r →
      TorBall (sob 0) (act P u) (D * r) := by
  have hk : (n : ℝ)/2 < K := by rarith [h.high]
  have hk0 : (0 : ℝ) ≤ K := by positivity
  obtain ⟨D, hD, prod⟩ := prod_estimate (ContinuousLinearMap.id ℝ (Endo E))
    (SobProd.self_right hk (neg_nonpos.mpr hk0) hk0)
  refine ⟨max (n * (D * δ) + D * M) 1, by positivity, fun {u} hu {r} hr => ?_⟩
  have summand (i) : TorBall (sob 0) (app (P.B i) (pd i u)) (D * (δ * r)) :=
    prod (h.B i) (by simpa only [sub_self] using hr.pd_lower hu i)
  refine ((TorBall.sum (t := Finset.univ) fun i _ => summand i).add
    (prod h.C (hr.wmono (sob_mono zero_le_one)))).mono ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hr.nonneg)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_mul, mul_assoc, le_refl]

lemma Clean.solve [TorBoxAPI] (h : Clean P b K c M δ) (hB : Bound n b K K c M δ H)
    (hf : TorBall (sob K) f r) :
    ∃ u, act P u = f ∧ TorBall (sob K) u (H * r) := by
  choose U hU hb using finiteSolve h hB hf
  let L := Ultrafilter.of (α := ℝ) atTop
  have hk : (n : ℝ)/2 < K := by rarith [h.high]
  have hk1 : (1 : ℝ) < K := by rarith [h.high, Nat.cast_nonneg (α := ℝ) n]
  have hl : ∀ᶠ i in L, TorBall (sob K) (U i) (H*r) := .of_forall hb
  obtain ⟨u, hu, ht⟩ := (isCompact_torBall_sob hk _).ultrafilter_le_nhds' (L.map U) hl
  change TorBall _ _ _ at hu
  have high : ((1 : ℕ) : ℝ) + n/2 < K := by simpa using h.high
  have cu : ContDiff ℝ 1 u := hu.contDiff high
  have ht' := tor_tendsto_sob hk hk1 ht hl
  have trunc {g : V n → E} {c : ℝ} (hg : TorBall (sob 0) g c) :
      (torGauge (sob 0)).Tendsto (fun i => proj i g) L g :=
    fun _ he => Ultrafilter.of_le _ (tor_tendsto_trunc ⟨_,hg⟩ _ he)
  refine ⟨u, sub_eq_zero.mp (TorBall.eq_zero ((torGauge_valid (sob 0)).tendsto_unique ?_
    (trunc (hf.wmono (sob_mono (by positivity)))))), hu⟩
  obtain ⟨D, hD, bound⟩ := h.transport
  intro ε he
  filter_upwards [ht' ((ε/2)/D) (by positivity),
    trunc (bound cu (hu.wmono (sob_mono hk1.le))) (ε/2) (by positivity)] with i hi he'
  have ci : ContDiff ℝ 1 (U i) := (hb i).contDiff high
  have he₁ := bound (u := U i - u) (ci.sub cu) hi
  rw [mul_div_cancel₀ _ hD.ne', act_sub P (ci.differentiable one_ne_zero)
    (cu.differentiable one_ne_zero)] at he₁
  rw [← hU, ← sub_add_sub_cancel _ (proj i (act P u)), ← map_sub, ← add_halves ε]
  exact (he₁.trunc_freq i).add he'

structure Solvable (P : Sys n E) (K : ℕ) (H : ℝ) : Prop where
  ex : ∀ {f r}, TorBall (sob K) f r → ∃ u, TPer u ∧ ContDiff ℝ 1 u ∧ act P u = f
  est : ∀ {u r}, TPer u → ContDiff ℝ 1 u → TorBall (sob K) (act P u) r →
    TorBall (sob K) u (H*r)

/-- Uniform solvability if the principal matrices are small enough. -/
theorem solve [TorBoxAPI] (b : Pairing E) (hK : 1 + n / 2 < (K : ℝ))
    (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ d > 0, ∃ H ≥ 0, ∀ P : Sys n E, Clean P b K c M d → Solvable P K H := by
  obtain ⟨d, hd, H, hH, hB⟩ := estimated b le_rfl hK hM hc
  obtain ⟨e, he, hem⟩ := tiny_ex n b K hc
  have hk' : ((1 : ℕ) : ℝ) + n/2 < K := by simpa
  refine ⟨min d e, lt_min hd he, H, hH, fun P h => ?_⟩
  have hd' := h.mono (min_le_left ..)
  constructor
  · intro f r hf
    obtain ⟨v, hv, hv'⟩ := hd'.solve hB hf
    exact ⟨_, hv'.per, hv'.contDiff hk', hv⟩
  intro u r hp cu hf
  obtain ⟨v, hv, hv'⟩ := hd'.solve hB hf
  have cv : ContDiff ℝ 1 v := hv'.contDiff hk'
  have hz : act P (u - v) = 0 := by
    rw [act_sub P (cu.differentiable one_ne_zero) (cv.differentiable one_ne_zero), hv, sub_self]
  have h0 := (h.mono (min_le_right ..)).low hem hc (hp.sub hv'.per) (cu.sub cv)
    ((torGauge_valid _).zero) (by rw [hz])
  rw [mul_zero] at h0
  rwa [sub_eq_zero.mp h0.eq_zero]

end Wheel

open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-! ## Some gauge helpers -/

section
variable {X Y Z : Type} {p : Gauge X} {q : Gauge Y} {r : Gauge Z} {f : X → Y}

/-- Bound by some constant. -/
def Link (p : Gauge X) (q : Gauge Y) (f : X → Y) := (p.op q).mem f

lemma Link.comp {g : Y → Z} (hg : Link q r g) (hf : Link p q f) :
    Link p r (fun x => g (f x)) :=
  let ⟨_, hg⟩ := hg
  let ⟨_, hf⟩ := hf
  ⟨_, Gauge.op_comp hg hf⟩

lemma Link.congr (hf : Link p q f) {g : X → Y} (h : ∀ x, p.mem x → f x = g x) :
    Link p q g :=
  let ⟨c, hc, e⟩ := hf
  ⟨c, hc, fun x _ hx => (h x ⟨_,hx⟩) ▸ e hx⟩

lemma Link.mem (hf : Link p q f) {x} (hx : p.mem x) : q.mem (f x) :=
  let ⟨_, _, e⟩ := hf
  let ⟨_, hx⟩ := hx
  ⟨_, e hx⟩

variable [AddCommGroup Y] [Module ℝ Y]

lemma Link.add (hq : q.Valid) (hf : Link p q f) {g : X → Y} (hg : Link p q g) :
    Link p q (fun x => f x + g x) :=
  let ⟨_, hc, he⟩ := hf
  let ⟨_, hd, he'⟩ := hg
  ⟨_, add_nonneg hc hd, fun _ _ hx => by rw [add_mul]; exact hq.add (he hx) (he' hx)⟩

lemma Link.sum {ι : Type} [Fintype ι] {g : ι → X → Y}
    (hq : q.Valid) (h : ∀ i, Link p q (g i)) :
    Link p q (fun x => ∑ i, g i x) := by
  choose c hc using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => (hc i).1, fun _ _ hx => ?_⟩
  rw [Finset.sum_mul]
  exact hq.sum fun i _ => (hc i).2 hx

end

/-- Correct an intermediate variable when the error is a contraction,
allowing auxiliary witnesses. -/
lemma correct {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    {p : Gauge X} (hp : p.Valid) (hc : p.Complete) (hs : p.Separated)
    (R : X → Y → Prop) (e : Y → X)
    (ex : ∀ x, p.mem x → ∃ u, R x u)
    (sub : ∀ {x y u v}, R x u → R y v → R (x-y) (u-v) ∧ e (u-v) = e u - e v)
    (small : ∀ {x u r}, p x r → R x u → p (e u) (1/2 * r))
    {x : X} {r} (hx : p x r) :
    ∃ y u, p y (2*r) ∧ R y u ∧ y + e u = x := by
  choose! Q hQ using ex
  let g y := x - e (Q y)
  have h0 : p (g 0) ((1 - 1/2) * (2*r)) :=
    (show (1 - 1/2) * (2*r) = r + 1/2*0 by rarith).symm ▸ hp.sub hx
      (small hp.zero (hQ _ ⟨_, hp.zero⟩))
  obtain ⟨y, hy, he⟩ := hp.contraction hc (by norm_num) (by norm_num) h0
    (fun a b t ha hb hab => by
      obtain ⟨h, eq⟩ := sub (hQ _ ⟨_,ha⟩) (hQ _ ⟨_,hb⟩)
      rw [show g a - g b = -e (Q a - Q b) by rw [eq]; unfold g; abel]
      exact hp.neg (small hab h))
  exact ⟨_, _, hy, hQ _ ⟨_,hy⟩, eq_sub_iff_add_eq.mp (sub_eq_zero.mp (hs he))⟩

/-! ## Tame multipliers -/

local notation:max "H[" s "]" => loc (sob s)

variable {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {K : ℕ} {s : ℝ}

lemma Tame.loc {f : V n → E} (hf : Tame K f) : H[K].mem (puncture f) :=
  loc_mem_of_cd hf le_rfl

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [DilationAPI] [TorBoxAPI]

lemma Tame.mult {f : V n → E} (hf : Tame K f) (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd n K s s) : Link H[s] H[s] (fun u x => L (f x) (u x)) := by
  obtain ⟨m, hm⟩ := hf.loc
  obtain ⟨C, hc, he⟩ := bilin_loc_bound L h
  refine ⟨C*m, mul_nonneg hc.le ((loc_valid _).nonneg hm), fun u _ hu => ?_⟩
  rw [mul_assoc]
  have eq : (fun x => L (f x) (u x)) = fun x => L (puncture f x) (u x) := by
    funext x
    by_cases hx : x = 0
    · rw [hx, hu.at_zero, map_zero, map_zero]
    rw [puncture_eq _ hx]
  beta_reduce
  rw [eq]; exact he hm hu

lemma Tame.link {A : V n → E →L[ℝ] F} (hA : Tame K A)
    (h : SobProd n K s s) : Link H[s] H[s] (fun u x => A x (u x)) :=
  hA.mult (ContinuousLinearMap.id ℝ _) h

end

/-! ## Transfer to the cylinder

Spot torus solves and patch back; the error comes just from derivatives
of cutoffs and any lower-order term we held back, so is again of full
regularity and small thanks to the large shift.
-/

namespace Wheel

variable {P : Sys n E} {b : Pairing E} {A : V n → Endo E}

structure Patches (P : Sys n E) (A : V n → Endo E) (a : ℝ) (Q : ℤ → Sys n E) : Prop where
  B : ∀ j i x, spotOut x ≠ 0 →
    (Q j).B i x = a⁻¹ • rad x • P.B i (dy j x)
  C : ∀ j x, spotOut x ≠ 0 → (Q j).C x = A (dy j x)

def tile (P : Sys n E) (A : V n → Endo E)
    (η : V n → ℝ) (z : V n) (a : ℝ) (j : ℤ) : Sys n E :=
  ⟨fun i => a⁻¹ • look j (η * rad) (P.B i),
    look j η (fun x => A x - A z) + fun _ => A z⟩

variable {η : V n → ℝ} {a : ℝ} {z : V n}

lemma patches_tile (h : ∀ x, spotOut x ≠ 0 → η x = 1) :
    Patches P A a (tile P A η z a) := by
  have s (x : V n) hx := (spotBand_region (support_spotOut (a := x) hx)).2.trans
    (by norm_num : (1:ℝ)/4 < 1/2)
  constructor
  · intro j i x hx
    simp [tile, look_eq _ _ _ (s x hx), h x hx]
  intro j x hx
  simp [tile, look_eq _ _ _ (s x hx), h x hx]

lemma off (h : Mask η) (j : ℤ) (x : V n) (hx : η x ≠ 0) : dy j x ≠ 0 :=
  smul_ne_zero (by positivity) (h.region (subset_tsupport _ hx)).1

lemma tile_sym (h : P.Sound b K) (hm : Mask η) (j : ℤ) (x : V n) :
    (tile P A η z a j).Sym b x := by
  intro i v w
  simp only [tile, Pi.smul_apply, look_apply, Pi.mul_apply, smul_apply, map_smul]
  by_cases hx : η (wrap x) = 0
  · rw [hx, zero_mul, zero_smul, zero_smul]
  rw [h.sym _ (off hm j _ hx)]

lemma tile_pos {c : ℝ} (hm : Mask η) (hb : ∀ x, η x ∈ Set.Icc (0:ℝ) 1) (hz : z ≠ 0)
    (h : ∀ x, x ≠ 0 → ∀ u, c * ‖u‖ ^ 2 ≤ b u (A x u))
    (j : ℤ) (x : V n) (u : E) :
    c * ‖u‖ ^ 2 ≤ b u ((tile P A η z a j).C x u) := by
  simp only [tile, Pi.add_apply, look_apply, add_apply, smul_apply, sub_apply, map_add,
    map_smul, map_sub, smul_eq_mul]
  by_cases hx : η (wrap x) = 0
  · rw [hx, zero_mul, zero_add]; exact h _ hz u
  have hy := off hm j _ hx
  have h1 := (hb (wrap x)).1
  have h2 := sub_nonneg.mpr (hb (wrap x)).2
  rarith [h1 * (h _ hy u), h2 * (h _ hz u)]

lemma looked [DilationAPI] (h : Mask η) {f : V n → E} (hf : Tame K f) :
    ∃ r, ∀ j, TorBall (sob K) (look j η f) r := by
  obtain ⟨C, _, hb⟩ := look_loc_bound (E := E) h K
  obtain ⟨r, hr⟩ := hf.loc
  refine ⟨C*r, fun j => ?_⟩
  have he : look j η (puncture f) = look j η f :=
    look_congr _ fun y hy => puncture_eq _ (off h j _ hy)
  rw [← he]
  exact hb hr j

lemma tiny_mul (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in atTop, |a⁻¹| * x ≤ d :=
  (tendsto_inv_atTop_zero.abs.mul_const x).eventually
    (ge_mem_nhds (by simpa using hd))

lemma localize [Nonempty (Fin n)] [DilationAPI] [TorBoxAPI] [FiniteDimensional ℝ E]
    (h : P.Sound b K) (high : 1 + n / 2 < (K : ℝ))
    (hA : Tame K A) (hp : UPos b A) :
    ∃ H ≥ 0, ∀ᶠ a in atTop, ∃ Q, Patches P A a Q ∧ ∀ j, Solvable (Q j) K H := by
  obtain ⟨z,hz⟩ := exists_ne (0 : V n)
  obtain ⟨η, hm, he, hb⟩ := exists_mask (isCompact_spotBand (n := n)) spotBand_region
  obtain ⟨c, hc, hp⟩ := hp
  obtain ⟨r, hr⟩ := looked hm (hA.sub (Tame.const (A z)))
  have hC j := (hr j).add (torBall_const _ (A z))
  obtain ⟨d, hd, H, hH, solve⟩ := solve b high (hC 0).nonneg hc
  have hB : ∀ᶠ a in atTop, ∀ i j, TorBall (sob K) ((tile P A η z a j).B i) d := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨t, ht⟩ := looked hm.mul_rad (h.B i)
    exact (tiny_mul t hd).mono fun _ h' j => ((ht j).smul _).mono h'
  exact ⟨H, hH, hB.mono fun a h' => ⟨tile P A η z a, patches_tile
    (fun _ hx => subset_of_mem_nhdsSet he (support_spotOut hx)),
    fun j => solve _ ⟨high, fun i => h' i j, hC j, tile_sym h hm j,
      tile_pos hm hb hz hp j⟩⟩⟩

variable {Q : ℤ → Sys n E} {U V' : ℤ → V n → E} {f g : V n → E}

lemma Patches.pushC (h : Patches P A a Q) (x : V n) :
    putSpots (fun j => app (Q j).C (U j)) x = A x (putSpots U x) := by
  simp only [putSpots, patchSum_apply, patch_apply, app, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.C _ _ ((mem_patchAt mask_spotOut.annular).mp hj), ← dy_add, add_neg_cancel, dy_zero]

lemma Patches.pushB (h : Patches P A a Q) (x : V n) (i : Fin n) :
    putSpots (fun j => app ((Q j).B i) (U j)) x =
      a⁻¹ • P.B i x (patchSum (spotOut * rad) U x) := by
  rw [patchSum_eq mask_spotOut.mul_rad.annular _ fun _ hj =>
    (mem_patchAt mask_spotOut.annular).mpr (left_ne_zero_of_mul hj)]
  simp only [putSpots, patchSum_apply, patch_apply, app, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.B _ _ _ ((mem_patchAt mask_spotOut.annular).mp hj), ← dy_add, add_neg_cancel, dy_zero,
    smul_apply, smul_apply, Pi.mul_apply, mul_smul, smul_comm _ a⁻¹]

structure Copies (Q : ℤ → Sys n E) (f : V n → E) (U : ℤ → V n → E) : Prop where
  per : ∀ j, TPer (U j)
  cd : ∀ j, ContDiff ℝ 1 (U j)
  eq : ∀ j, act (Q j) (U j) = spot j f

def spill (P : Sys n E) (U : ℤ → V n → E) : V n → E :=
  (∑ i, app (P.B i) (patchSum (rpd i spotOut) U)) + app P.C (putSpots U)

lemma Copies.eqn (hu : Copies Q f U) (h : Patches P A a Q) (ha : a ≠ 0) (hf : f 0 = 0) :
    (P.shift A a).op (a⁻¹ • putSpots U) = f + a⁻¹ • spill P U := by
  have rep : f = putSpots ((∑ i, fun j => app ((Q j).B i) (pd i (U j))) +
      fun j => app (Q j).C (U j)) := by
    refine (putSpots_spot hf).symm.trans (congrArg putSpots ?_)
    funext j
    rw [← hu.eq, Pi.add_apply, Finset.sum_apply, act]
  funext x
  have der (i) : rpd i (a⁻¹ • putSpots U) x = a⁻¹ •
      (patchSum (rpd i spotOut) U x + patchSum (spotOut * rad) (fun j => pd i (U j)) x) := by
    rw [rpd, pd_const_smul, smul_comm _ a⁻¹, ← rpd, putSpots,
      rpd_patchSum _ mask_spotOut hu.cd, Pi.add_apply]
  rw [Sys.op_shift, Sys.op, rep, map_add, map_sum, Pi.add_apply, Pi.add_apply,
    Finset.sum_apply, h.pushC]
  simp only [fun i => h.pushB (U := fun j => pd i (U j)) x i, der, Pi.smul_apply,
    map_smul, map_add, spill, Pi.add_apply, Finset.sum_apply, app, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, smul_inv_smul₀ ha]
  abel

lemma Copies.sub (hu : Copies Q f U) (hv : Copies Q g V') : Copies Q (f - g) (U - V') :=
  ⟨fun j => (hu.per j).sub (hv.per j), fun j => (hu.cd j).sub (hv.cd j), fun j => by
    rw [Pi.sub_apply, act_sub _ ((hu.cd j).differentiable one_ne_zero)
      ((hv.cd j).differentiable one_ne_zero), hu.eq, hv.eq, map_sub]⟩

lemma spill_sub (P : Sys n E) (U V' : ℤ → V n → E) :
    spill P (U - V') = spill P U - spill P V' := by
  funext x
  simp only [spill, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, app, map_sub,
    Finset.sum_sub_distrib]
  abel

lemma copies {H : ℝ} (h : ∀ j, Solvable (Q j) K H) (hf : H[K].mem f) :
    ∃ U, Copies Q f U := by
  obtain ⟨_,hf⟩ := hf
  choose U hp hc he using fun j => (h j).ex (hf.bound j)
  exact ⟨U, hp, hc, he⟩

def tiles (K : ℕ) : Gauge (ℤ → V n → E) := Gauge.pi fun _ => torGauge (sob K)

lemma Copies.est {H r : ℝ} (hu : Copies Q f U) (h : ∀ j, Solvable (Q j) K H)
    (hH : 0 ≤ H) (hf : LocBall (sob K) f r) : tiles K U (H*r) :=
  ⟨mul_nonneg hH hf.nonneg, fun j =>
    (h j).est (hu.per j) (hu.cd j) (by rw [hu.eq]; exact hf.bound _)⟩

lemma patch_link [DilationAPI] (K : ℕ) (h : Mask η) :
    Link (tiles K) H[K] (patchSum (E := E) η) :=
  let ⟨_, hc, hb⟩ := patchSum_loc_bound (E := E) h K
  ⟨_, hc.le, fun _ _ hu => hb hu.2⟩

lemma spill_link [DilationAPI] [TorBoxAPI] [FiniteDimensional ℝ E]
    (h : P.Sound b K) (hk : (n : ℝ)/2 < K) : Link (tiles K) H[K] (spill P) :=
  Link.add (loc_valid _) (Link.sum (loc_valid _) (fun i =>
    ((h.B i).link (SobProd.self hk)).comp (patch_link K (mask_spotOut.rpd i))))
    ((h.C.link (SobProd.self hk)).comp (patch_link K mask_spotOut))

end Wheel

namespace Sys

variable {P : Sys n E} {b : Pairing E} {A : V n → Endo E}

/-- Right solution in uniform local Sobolev space. -/
def Runs (P : Sys n E) (K : ℕ) : Prop :=
  ∃ D ≥ 0, ∀ {f r}, LocBall (sob K) f r → ∃ u,
    P.op u = f ∧ LocBall (sob K) u (D*r)

open Wheel

theorem Sound.runs [Nonempty (Fin n)] [DilationAPI] [TorBoxAPI] [FiniteDimensional ℝ E]
    (h : P.Sound b K) (hk : 1 + n / 2 < (K : ℝ))
    (hA : Tame K A) (hp : UPos b A) :
    ∀ᶠ a in atTop, (P.shift A a).Runs K := by
  have hi : (n : ℝ) / 2 < K := by rarith [hk]
  obtain ⟨H, hH, he⟩ := localize h hk hA hp
  obtain ⟨S, _, bs⟩ := spill_link h hi
  obtain ⟨D, hD, bd⟩ := patch_link (n := n) (E := E) K mask_spotOut
  filter_upwards [he, tiny_mul (S*H) (by norm_num : (0:ℝ)<1/2),
    eventually_gt_atTop 0] with a h' ht ha
  obtain ⟨Q, hp', hQ⟩ := h'
  refine ⟨|a⁻¹| * D * H * 2, by positivity, fun {f r} hf => ?_⟩
  have small {g U t} (hg : LocBall (sob K) g t) (hu : Copies Q g U) :
      LocBall (sob K) (a⁻¹ • spill P U) (1/2*t) := by
    refine (loc_valid _).mono ((loc_valid _).smul _ (bs (hu.est hQ hH hg))) ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ht hg.nonneg
  obtain ⟨g, U, hg, hu, heq⟩ := correct (loc_valid _) (loc_complete hi) (loc_separated _)
    (Copies Q) (fun U => a⁻¹ • spill P U) (fun _ => copies hQ)
    (fun hu hv => ⟨hu.sub hv, by rw [spill_sub, smul_sub]⟩) small hf
  refine ⟨_, (hu.eqn hp' ha.ne' hg.at_zero).trans heq, ?_⟩
  rw [mul_assoc, mul_assoc, mul_assoc]
  exact (loc_valid _).smul _ (bd (hu.est hQ hH hg))

end Sys

/-! ## The outgoing solver -/

variable {L : Cloak n} {f g : V n → E} {r : Reach n}

def shoot (I : V n → E →L[ℝ] F) : (V n → E) →ₗ[ℝ] (V n → F) where
  toFun f x := I x (f x)
  map_add' _ _ := funext fun x => map_add (I x) _ _
  map_smul' _ _ := funext fun x => map_smul (I x) _ _

lemma Reach.Keeps.shoot (h : r.Keeps f) (I : V n → E →L[ℝ] F) :
    r.Keeps (shoot I f) :=
  fun x hx => (congrArg (I x) (h x hx)).trans (map_zero _)

omit [NormedSpace ℝ E] in
lemma Reach.Keeps.sub (hf : r.Keeps f) (hg : r.Keeps g) : r.Keeps (f - g) :=
  fun x hx => by rw [Pi.sub_apply, hf x hx, hg x hx, sub_zero]

lemma Cloak.peel_shoot (L : Cloak n) (I : V n → E →L[ℝ] F) (f) :
    L.peel (shoot I f) = shoot I (L.peel f) :=
  funext fun x => (map_smul (I x) _ _).symm

def crate (L : Cloak n) (t : ℝ) : Gauge (V n → E) := H[t].pull L.peel

lemma crate_valid (L : Cloak n) (t : ℝ) : (crate (E := E) L t).Valid :=
  (loc_valid _).pull (map_add _) (map_smul _)

lemma crate_sep (L : Cloak n) (t : ℝ) : (crate (E := E) L t).Separated :=
  fun _ h => L.peel.injective ((loc_separated _ h).trans (map_zero _).symm)

lemma crate_ball {m} :
    crate L s f m ↔ LocBall (sob s) (L.peel f) m := Iff.rfl

lemma crate_lower {t m} (h : t ≤ s) (hf : crate L s f m) : crate L t f m :=
  (crate_ball.mp hf).of_le h

lemma Good.crateMem (hf : Good L K f) (h : s ≤ K) : (crate L s).mem f :=
  loc_mem_of_cd hf h

lemma of_crate [FiniteDimensional ℝ E] (hk : (K : ℝ) + n/2 < s) (hf : (crate L s).mem f) :
    Good L K f := cd_mem_of_loc hf hk

lemma Tame.sends [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TorBoxAPI] [DilationAPI]
    {I : V n → E →L[ℝ] F} (hi : Tame K I) (hp : SobProd n K s s) :
    ∃ D ≥ 0, ∀ (L : Cloak n) {f m}, crate L s f m → crate L s (shoot I f) (D*m) := by
  obtain ⟨D,hD,he⟩ := hi.link hp
  refine ⟨D, hD, fun L f m hf => ?_⟩
  rw [crate_ball, L.peel_shoot]
  exact he hf

namespace Sys

/-- Solves on the given side with a small energy bound. -/
structure Ready (P : Sys n E) (r : Reach n) (L : Cloak n) (K : ℕ) (ε : ℝ) : Prop where
  solves : ∃ D ≥ 0, ∀ {f m}, r.Keeps f → crate L K f m →
    ∃ u, P.op u = f ∧ r.Keeps u ∧ crate L K u (D*m)
  low : ∀ {u m}, Good L 1 u → r.Keeps u →
    crate L 0 (P.op u) m → crate L 0 u (ε*m)

variable {P : Sys n E} {b : Pairing E} {ε : ℝ}

theorem Sound.ready [Nonempty (Fin n)] [DilationAPI] [TorBoxAPI] [FiniteDimensional ℝ E]
    (h : P.Sound b K) (hk : 1 + n / 2 < (K : ℝ)) (hp : P.Time r b) :
    ∀ᶠ d in atTop, ∀ ε > 0, ∀ᶠ a in atTop, P.Ready r (r.hood d a) K ε := by
  have high : ((1 : ℕ) : ℝ) + n / 2 < K := by simpa
  have h1 := h.low (l := 1) (by exact_mod_cast (show (1:ℝ) ≤ K by
    rarith [hk, Nat.cast_nonneg (α := ℝ) n]))
  filter_upwards [h.target_pos hp] with d hd ε he
  filter_upwards [h.runs hk (h.symbol (r.aim_tame d)) hd, support h1 hd hp,
    Sys.low h1 hd he] with a ha supp lo
  let L := r.hood d a
  constructor
  · obtain ⟨D,hD,sol⟩ := ha
    refine ⟨D, hD, fun {f m} hs hf => ?_⟩
    obtain ⟨v,hv,hv'⟩ := sol hf
    have hg := cd_mem_of_loc hv'.mem high
    have hvs : r.Keeps v := supp v (Good.plain.mpr hg) (hv.symm ▸ hs.peel L)
    let u := L.peel.symm v
    have eu : L.peel u = v := L.peel.apply_symm_apply _
    have hus : r.Keeps u := hvs.lift L
    have hu : crate L K u (D*m) := crate_ball.mpr (eu.symm ▸ hv')
    refine ⟨_, L.peel.injective ?_, hus, hu⟩
    rw [P.peel_eq (of_crate high ⟨_, hu⟩) hus, eu]
    exact hv
  intro u m hu hs hf
  rw [crate_ball, sob_zero] at hf ⊢
  rw [P.peel_eq hu hs] at hf
  exact lo _ (Good.plain.mpr hu) _ hf

lemma Ready.unique (h : P.Ready r L K ε) (hf : Good L 1 f) (hg : Good L 1 g)
    (hs : r.Keeps f) (ht : r.Keeps g) (he : P.op f = P.op g) : f = g := by
  have he' : P.op (f - g) = 0 :=
    funext fun x => (P.op_sub hf.d hg.d).trans (sub_eq_zero.mpr (congrFun he x))
  have hz := h.low (hf.sub hg) (hs.sub ht) (he'.symm ▸ (crate_valid _ _).zero)
  rw [mul_zero] at hz
  exact sub_eq_zero.mp (crate_sep _ _ hz)

end Sys

/-! ## A two-norm feedback argument -/

lemma tighten {t : ℝ} (hs : s < t) (L : Cloak n) (D : ℝ) :
    ∃ δ > 0, ∀ {f : V n → E} {m}, 0 ≤ m →
      crate L t f (D*m) → crate L 0 f (δ*m) → crate L s f (1/2*m) := by
  obtain ⟨ε, hε, he⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/4) D
  obtain ⟨C, -, hc⟩ := (compactWt_sob (n := n) hs).ehrling (sob 0) hε
  obtain ⟨δ, hd, he'⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/4) C
  refine ⟨δ, hd, fun {f m} hm hf hf' => ?_⟩
  rw [crate_ball] at *
  exact ⟨hf.at_zero, fun j => TorBall.of_test (hf.bound j).per (hf.bound j).continuous
    fun l hl => (hc ((hf.bound j).test hl) ((hf'.bound j).test hl)).mono
      (by rarith [he.le * hm, he'.le * hm])⟩

def duo (r : Reach n) (L : Cloak n) (s δ : ℝ) : Gauge (V n → E) :=
  ⟨fun f m => r.Keeps f ∧ crate L s f m ∧ crate L 0 f (δ*m)⟩

variable {δ : ℝ}

lemma duo_valid (r : Reach n) (L : Cloak n) (s : ℝ) (hd : 0 < δ) :
    (duo (E := E) r L s δ).Valid where
  nonneg _ _ h := (crate_valid _ _).nonneg h.2.1
  mono _ _ _ h e :=
    ⟨h.1, (crate_valid _ _).mono h.2.1 e,
      (crate_valid _ _).mono h.2.2 (mul_le_mul_of_nonneg_left e hd.le)⟩
  closed _ m h := ⟨(h _ (lt_add_one m)).1, (crate_valid _ _).closed (fun _ ht => (h _ ht).2.1),
    (crate_valid _ _).closed (fun t ht => by
      have hm : m < t/δ := (lt_div_iff₀ hd).mpr (by rwa [mul_comm])
      simpa only [mul_div_cancel₀ _ hd.ne'] using (h _ hm).2.2)⟩
  zero := ⟨fun _ _ => rfl, (crate_valid _ _).zero, by rw [mul_zero]; exact (crate_valid _ _).zero⟩
  add _ _ _ _ hf hg := ⟨fun x hx => by rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero],
    (crate_valid _ _).add hf.2.1 hg.2.1, by rw [mul_add]; exact (crate_valid _ _).add hf.2.2 hg.2.2⟩
  smul a _ _ hf := ⟨fun x hx => by rw [Pi.smul_apply, hf.1 x hx, smul_zero],
    (crate_valid _ _).smul a hf.2.1,
    by rw [mul_left_comm]; exact (crate_valid _ _).smul a hf.2.2⟩

lemma duo_mem (hs : 0 ≤ s) (hd : 0 < δ) (hf : (crate L s).mem f) (hr : r.Keeps f) :
    (duo r L s δ).mem f :=
  let ⟨m, h⟩ := hf
  ⟨max m (m/δ), hr, (crate_valid _ _).mono h (le_max_left ..),
    (crate_valid _ _).mono (crate_lower hs h) ((div_le_iff₀' hd).mp (le_max_right ..))⟩

lemma duo_complete [FiniteDimensional ℝ E]
    (r : Reach n) (L : Cloak n) (hs : (n : ℝ)/2 < s) (hd : 0 < δ) :
    (duo (E := E) r L s δ).Complete := by
  apply (duo_valid r L s hd).complete_of_compact
  intro m
  have c : Continuous (L.peel (E := E)).symm :=
    continuous_pi fun x => continuous_const.smul (continuous_apply x)
  refine ((loc_isCompact hs m).image c).of_isClosed_subset ?_
    (fun f hf => ⟨_,hf.2.1,L.peel.symm_apply_apply f⟩)
  refine isClosed_iff_forall_filter.mpr fun f l hl hb ht => ?_
  have b : ∀ᶠ g in l, duo r L s δ g m := le_principal_iff.mp hb
  have t := tendsto_id'.mpr ht
  have hp : Tendsto L.peel l (𝓝 (L.peel f)) := tendsto_pi_nhds.mpr fun x =>
    tendsto_const_nhds.smul (tendsto_pi_nhds.mp t x)
  have fhigh := LocBall.of_tendsto hs hp (b.mono fun _ h => h.2.1)
  refine ⟨fun x hx => isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp t x)
    (b.mono fun _ h => h.1 x hx), fhigh, fhigh.at_zero, fun j => ?_⟩
  have hc := isClosed_inter_torBall (E := E) (fits_one_sob hs) m (sob 0) (δ*m)
  exact (hc.mem_of_tendsto (((continuous_spot_map j).tendsto _).comp hp)
    (b.mono fun _ h => ⟨(crate_ball.mp h.2.1).bound j, (crate_ball.mp h.2.2).bound j⟩)).2

/-- The allowed states are high-regularity, outbound and can additionally
be constrained by a predicate `S`. Both bounds are in the indicated
weight. Only `cost` enters the threshold on that weight. -/
structure Feedback (r : Reach n) (L : Cloak n) (s cost : ℝ)
    (S : (V n → E) → Prop) (T : (V n → E) → V n → F) : Prop where
  sub : ∀ {u v}, S u → S v → T (u - v) = T u - T v
  keeps : ∀ {u}, S u → r.Keeps (T u)
  high : ∃ t > s, ∃ D ≥ 0, ∀ {u m}, S u → crate L s u m → crate L t (T u) (D*m)
  low : ∀ {u m}, S u → crate L 0 u m → crate L 0 (T u) (cost*m)

/-- Two-norm contraction with witnesses in an auxiliary solution relation
`R`, already absorbing the insertion of the source. -/
lemma Feedback.close [FiniteDimensional ℝ F]
    {S : (V n → E) → Prop} {T : (V n → E) → V n → F}
    {cost D e : ℝ} (h : Feedback r L s cost S T) (hs : (n : ℝ)/2 < s)
    (R : (V n → F) → (V n → E) → Prop) (valid : ∀ {y u}, R y u → S u)
    (sub : ∀ {x y u v}, R x u → R y v → R (x - y) (u - v))
    (ex : ∀ x, r.Keeps x → (crate L s).mem x → ∃ u, R x u)
    (high : ∀ {x u m}, R x u → crate L s x m → crate L s u (D*m))
    (low : ∀ {x u m}, R x u → crate L 0 x m → crate L 0 u (e*m))
    (cheap : cost*e ≤ 1/2)
    {x} (hx : r.Keeps x) (hx' : (crate L s).mem x) :
    ∃ u, R (x - T u) u := by
  obtain ⟨t, ht, M, _, hi⟩ := h.high
  obtain ⟨δ, hd, tight⟩ := tighten (E := F) ht L (M*D)
  have ss : 0 ≤ s := (by positivity : (0:ℝ) ≤ n/2).trans hs.le
  obtain ⟨m,hm⟩ := duo_mem ss hd hx' hx
  have small {y u m} (hy : duo r L s δ y m) (hu : R y u) :
      duo r L s δ (T u) (1/2*m) := by
    have nn := (duo_valid _ _ _ hd).nonneg hy
    have l : crate L 0 (T u) (δ*(1/2*m)) :=
      (crate_valid _ _).mono (h.low (valid hu) (low hu hy.2.2)) (by rarith [cheap * hd * nn])
    exact ⟨h.keeps (valid hu), tight nn (by rw [mul_assoc]; exact hi (valid hu) (high hu hy.2.1))
      ((crate_valid _ _).mono l (by rarith [hd * nn])), l⟩
  obtain ⟨y, u, -, hu, he⟩ := correct (duo_valid _ _ _ hd)
    (duo_complete _ _ hs hd) (fun _ h => crate_sep _ _ h.2.1) R T
    (fun y ⟨_,hy⟩ => ex y hy.1 ⟨_,hy.2.1⟩)
    (fun hu hv => ⟨sub hu hv, h.sub (valid hu) (valid hv)⟩) small hm
  exact ⟨u, by rwa [← he, add_sub_cancel_right]⟩

namespace Sys

def Active (P : Sys n E) (I : V n → F →L[ℝ] E)
    (r : Reach n) (L : Cloak n) (K : ℕ) (u : V n → E) : Prop :=
  (crate L K).mem u ∧ r.Keeps u ∧ ∃ y, P.op u = shoot I y

def Reactive (P : Sys n E) (I : V n → F →L[ℝ] E)
    (r : Reach n) (L : Cloak n) (K : ℕ) (cost : ℝ) : Prop :=
  ∀ T, Feedback r L K cost (P.Active I r L K) T →
    ∀ x, r.Keeps x → (crate L K).mem x →
    ∃ u, (crate L K).mem u ∧ r.Keeps u ∧ P.op u = shoot I (x - T u)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Sys n E} {b : Pairing E} {I : V n → F →L[ℝ] E}

theorem Sound.reactive [Nonempty (Fin n)] [DilationAPI] [TorBoxAPI]
    (h : P.Sound b K) (hk : 1 + n / 2 < (K : ℝ)) (hp : P.Time r b) (hi : Tame K I) :
    ∀ᶠ d in atTop, ∀ cost, ∀ᶠ a in atTop, P.Reactive I r (r.hood d a) K cost := by
  have high : ((1:ℕ) : ℝ) + n/2 < K := by simpa
  have hi' : (n : ℝ)/2 < K := by rarith [hk]
  obtain ⟨M, _, bM⟩ := hi.sends (SobProd.self hi')
  obtain ⟨m, _, bm⟩ := hi.sends (SobProd.self_right hi'
    (neg_nonpos.mpr (Nat.cast_nonneg K)) (Nat.cast_nonneg K))
  filter_upwards [h.ready hk hp] with d hd cost
  obtain ⟨ε, hε, he⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1/2) (cost*m)
  filter_upwards [hd ε hε] with a ha T hT x hx hx'
  obtain ⟨D, _, solve⟩ := ha.solves
  let L := r.hood d a
  let R y u := r.Keeps y ∧ (crate L K).mem u ∧ r.Keeps u ∧ P.op u = shoot I y
  have C1 {y u} (hu : R y u) := of_crate high hu.2.1
  have close : ∃ u, R (x - T u) u := by
    refine hT.close hi' R (fun hu => ⟨hu.2.1, hu.2.2.1, _, hu.2.2.2⟩) (D := D*M) (e := ε*m)
      ?_ ?_ ?_ ?_ (by rarith [he]) hx hx'
    · exact fun hu hv => ⟨hu.1.sub hv.1, (crate_valid _ _).sub_mem hu.2.1 hv.2.1,
        hu.2.2.1.sub hv.2.2.1, funext fun z => by
          rw [P.op_sub (C1 hu).d (C1 hv).d, hu.2.2.2, hv.2.2.2, map_sub]; rfl⟩
    · rintro y hy ⟨_, hy'⟩
      obtain ⟨u,hu,hr,hg⟩ := solve (hy.shoot I) (bM _ hy')
      exact ⟨_, hy, ⟨_,hg⟩,hr,hu⟩
    · intro y u t hu hy
      obtain ⟨v,hv,hr,hg⟩ := solve (hu.1.shoot I) (bM _ hy)
      rw [ha.unique (C1 hu) (of_crate high ⟨_,hg⟩) hu.2.2.1 hr (hu.2.2.2.trans hv.symm),
        mul_assoc]
      exact hg
    · intro y u t hu hy
      rw [mul_assoc]
      exact ha.low (C1 hu) hu.2.2.1 (by rw [hu.2.2.2]; exact bm _ hy)
  obtain ⟨u, hu⟩ := close
  exact ⟨u,hu.2⟩

end Sys

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
