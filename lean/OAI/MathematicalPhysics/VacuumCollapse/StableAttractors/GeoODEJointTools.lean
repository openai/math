module

public import Mathlib.Topology.ContinuousMap.Compact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIterFix

-- internal

/-!
# Implicit functions and superposition with parameters

* `Joint.inverse`, `Joint.implicit`: local inversion in Banach spaces with
  a continuous parameter (in the sense of `Joint`). Freeze the derivative
  to get a local contraction, yielding the continuous inverse family.
  Then bootstrap the inverse derivative formula in the `Joint` calculus.
  Internal: also postprocess for fixed points, including order k = 0.
* `joint_superposition`, `joint_curry`: pointwise substitution on the
  space of continuous maps out of a compact K. These spaces also have
  the uniform norm if one drops completeness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Filter Function
open scoped Topology

variable {P E F G : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞} {p : P} {x : E}

-- begin internal

open Set

namespace Ode

def Lip (c : ℝ) (f : P → E → E) (p : P) (x : E) : Prop :=
  ∀ᶠ q in 𝓝 (p, x, x),
    dist (f q.1 q.2.1) (f q.1 q.2.2) ≤ c * dist q.2.1 q.2.2

/-- Stability of a local contraction fixed point. -/
theorem contraction_root [CompleteSpace E] {v : P → E → E} (hv : Joint 0 v p x)
    (hx : v p x = x) (hl : Lip (1 / 2) v p x) :
    ∃ g : P → E, (∀ᶠ q in 𝓝 p, ContinuousAt g q ∧ v q (g q) = g q) ∧
      ∀ᶠ z in 𝓝 (p, x), v z.1 z.2 = z.2 → g z.1 = z.2 := by
  obtain ⟨s, hs, h⟩ := iterFix_near hx <| by
    filter_upwards [hl,
      (continuousAt_fst.prodMk continuousAt_snd.fst).eventually (joint_zero_iff.mp hv)] with q h hc
    exact ⟨hc.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl, h⟩
  exact ⟨_, h.mono (fun _ hh => ⟨hh.1, hh.2.eq⟩),
    mem_of_superset (prod_mem_nhds h hs) fun _ hh => hh.1.2.unique hh.2⟩

end Ode

theorem Joint.lip {f : P → E → E}
    {c : ℝ} (hf : Joint 1 f p x) (hc : ‖_root_.fderiv ℝ (f p) x‖ < c) :
    Ode.Lip c f p x := by
  apply eventually_dist_image_le
  filter_upwards [hf.eventually (by simp), hf.continuousAt_fderiv.norm.eventually (ge_mem_nhds hc)]
    with z hz he using ⟨hz.differentiableAt, he⟩

theorem joint_inverse_of_cont [CompleteSpace E] {f : P → E → F} {g : P → F → E}
    {y : F} (hf : Joint k f p (g p y)) (hk : 1 ≤ k)
    (h : (fderiv ℝ (f p) (g p y)).IsInvertible)
    (hc : Joint 0 g p y) (he : ∀ᶠ z in 𝓝 (p, y), f z.1 (g z.1 z.2) = z.2) :
    Joint k g p y := by
  let dg := fun q b => (fderiv ℝ (f q) (g q b)).inverse
  have hgood : ∀ᶠ z in 𝓝 (p, y), HasFDerivAt (g z.1) (dg z.1 z.2) z.2 := by
    have hi : ∀ᶠ z in 𝓝 (p, g p y), (fderiv ℝ (f z.1) z.2).IsInvertible :=
      (hf.of_le hk).continuousAt_fderiv.eventually (ContinuousLinearEquiv.isOpen.mem_nhds h)
    have hp := continuousAt_fst.prodMk hc.continuousAt
    filter_upwards [hp.eventually hi, hp.eventually ((hf.of_le hk).eventually (by simp)),
      hc.eventually (by simp), he.eventually_nhds] with z hi hf hc he
    obtain ⟨A, hA⟩ := hi
    change (A : E →L[ℝ] F) = fderiv ℝ (f z.1) (g z.1 z.2) at hA
    unfold dg
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    apply HasFDerivAt.of_local_left_inverse hc.contDiffAt.continuousAt (f := f z.1)
    · rw [hA]; exact hf.differentiableAt.hasFDerivAt
    · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  rw [joint_iff_forall_nat]
  intro n hn
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    refine joint_succ_iff.mpr ⟨hc, hgood.mono fun _ hh => hh.differentiableAt, ?_⟩
    have jg := ih (le_trans (by simp) hn)
    have : Joint n dg p y :=
      ((hf.fderiv hn).comp jg).post h.contDiffAt_map_inverse
    exact this.congr (hgood.mono fun _ hh => hh.fderiv)

-- end internal

/-- Local inversion with parameters. -/
public theorem Joint.inverse [CompleteSpace E] {f : P → E → F}
    (hf : Joint k f p x) (hk : 1 ≤ k)
    (h : (_root_.fderiv ℝ (f p) x).IsInvertible) :
    ∃ g : P → F → E,
      Joint k g p (f p x) ∧
      (∀ᶠ z in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2) ∧
      ∀ᶠ z in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2 := /-impl-/ by
  obtain ⟨A, hA⟩ := h
  let v (z : P × F) (u : E) := u - A.symm (f z.1 u - z.2)
  have hv : Joint 1 v (p, f p x) x :=
    joint_id.sub ((((hf.of_le hk).param' continuous_fst).sub
      (joint_const_space' continuous_snd)).post' A.symm.contDiff)
  have fixed (z u) : v z u = u ↔ f z.1 u = z.2 := by simp [v, sub_eq_zero]
  have dh : HasFDerivAt (f p) (A : E →L[ℝ] F) x := by
    rw [hA]
    exact (hf.of_le hk).differentiableAt.hasFDerivAt
  have vd : _root_.fderiv ℝ (v (p, f p x)) x = 0 := by
    have := (hasFDerivAt_id x).sub (A.symm.hasFDerivAt.comp x (dh.sub_const (f p x)))
    exact this.fderiv.trans (ContinuousLinearMap.ext (by simp))
  obtain ⟨g, hg, huniq⟩ := Ode.contraction_root (hv.of_le bot_le)
    ((fixed _ _).mpr rfl) (hv.lip (by rw [vd]; norm_num))
  have gx : g (p, f p x) = x := huniq.self_of_nhds ((fixed _ _).mpr rfl)
  have he := hg.mono fun z h => (fixed _ _).mp h.2
  refine ⟨Function.curry g, joint_inverse_of_cont ?_ hk ?_ ?_ he, ?_, he⟩
  · simpa only [Function.curry, gx] using hf
  · exact ⟨A, by simpa only [Function.curry, gx] using hA⟩
  · exact joint_zero_iff.mpr (hg.mono fun _ h => h.1)
  · filter_upwards [((continuousAt_fst.prodMk hf.continuousAt).prodMk continuousAt_snd).eventually
      huniq] with z hz
    exact hz ((fixed _ _).mpr rfl)

/-- Local implicit functions with parameters. -/
public theorem Joint.implicit [CompleteSpace E] [CompleteSpace F]
    {f : P → E × F → G} {y : F}
    (hf : Joint k f p (x, y)) (hk : 1 ≤ k)
    (h0 : f p (x, y) = 0)
    (h : (_root_.fderiv ℝ (fun t => f p (x, t)) y).IsInvertible) :
    ∃ g : P → E → F, g p x = y ∧ Joint k g p x ∧
      (∀ᶠ z in 𝓝 (p, x), f z.1 (z.2, g z.1 z.2) = 0) ∧
      ∀ᶠ z in 𝓝 (p, x, y), f z.1 z.2 = 0 → g z.1 z.2.1 = z.2.2 := /-impl-/ by
  let F₁ q (z : E × F) := (z.1, f q z)
  have j : Joint k F₁ p (x, y) := joint_id.fst.prodMk hf
  have hi : (_root_.fderiv ℝ (F₁ p) (x, y)).IsInvertible := by
    let D := _root_.fderiv ℝ (f p) (x, y)
    have hd : HasFDerivAt (f p) D (x, y) :=
      (hf.of_le hk).differentiableAt.hasFDerivAt
    change (_root_.fderiv ℝ (f p ∘ Prod.mk x) y).IsInvertible at h
    rw [(hd.comp y (hasFDerivAt_prodMk_right x y)).fderiv] at h
    obtain ⟨A, hA⟩ := h
    have de : HasFDerivAt (F₁ p) ((ContinuousLinearMap.fst ℝ E F).prod D) (x, y) :=
      (hasFDerivAt_fst ..).prodMk hd
    rw [de.fderiv]
    refine ⟨(ContinuousLinearEquiv.refl ℝ E).skewProd A (D.comp (.inl ..)), ?_⟩
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => Prod.ext rfl ?_
    change A b + D (a, 0) = D (a, b)
    have : A b = D (0, b) := congrArg (fun L : F →L[ℝ] G => L b) hA
    rw [this, ← map_add]
    simp
  obtain ⟨g, hg, hl, hr⟩ := j.inverse hk hi
  have e : F₁ p (x, y) = (x, 0) := Prod.ext rfl h0
  have eg := hl.self_of_nhds
  change g p (F₁ p (x, y)) = (x, y) at eg
  rw [e] at hg hr eg
  refine ⟨fun q a => (g q (a, 0)).2, congrArg Prod.snd eg, ?_, ?_, ?_⟩
  · exact hg.snd.comp (f := fun _ a => (a, 0)) (joint_id.prodMk joint_const)
  · filter_upwards [(continuousAt_fst.prodMk
      (continuousAt_snd.prodMk continuousAt_const)).eventually hr] with z hz
    have : (z.2, (g z.1 (z.2, 0)).2) = g z.1 (z.2, 0) :=
      Prod.ext (congrArg Prod.fst hz).symm rfl
    rw [this]; exact congrArg Prod.snd hz
  · filter_upwards [hl] with z hz he
    have : (z.2.1, 0) = F₁ z.1 z.2 := Prod.ext rfl he.symm
    rw [this, hz]

-- begin internal

namespace Ode
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : A}

/-- Fixed point with parameters, with both rough (P) and smooth (A) parameters. -/
theorem fixed [CompleteSpace A] [CompleteSpace E]
    {f : P → A × E → E} {x : E}
    (hf : Joint k f p (a, x)) (hx : f p (a, x) = x)
    (hl : Lip (1 / 2) (fun q : P × A => fun y => f q.1 (q.2, y)) (p, a) x) :
    ∃ g : P → A → E, Joint k g p a ∧ g p a = x ∧
      ∀ᶠ q in 𝓝 (p, a), f q.1 (q.2, g q.1 q.2) = g q.1 q.2 := by
  have jf : Joint k (fun q : P × A => fun y => f q.1 (q.2, y)) (p, a) x :=
    (hf.param' (q := (p, a)) continuous_fst).comp (f := fun q y => (q.2, y))
      ((joint_const_space' continuous_snd).prodMk joint_id)
  rcases eq_or_ne k 0 with rfl | hk
  · obtain ⟨g, hg, hu⟩ := contraction_root jf hx hl
    exact ⟨Function.curry g, joint_zero_iff.mpr (hg.mono fun _ => And.left), hu.self_of_nhds hx,
      hg.mono fun _ => And.right⟩
  have hk := Order.one_le_iff_ne_zero.mpr hk
  have hd := (jf.of_le hk).differentiableAt.hasFDerivAt
  let L := fderiv ℝ (fun y => f p (a, y)) x
  have hL : ‖L‖ < 1 := by
    refine (hd.le_of_lip' (C := 1 / 2) (by norm_num) ?_).trans_lt (by norm_num)
    simp only [← dist_eq_norm_sub]
    exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually hl
  have hi : (fderiv ℝ (fun y => y - f p (a, y)) x).IsInvertible := by
    have d : HasFDerivAt (fun y => y - f p (a, y)) (1 - L) x := (hasFDerivAt_id x).sub hd
    rw [d.fderiv]
    exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub L hL), rfl⟩
  obtain ⟨g, hx, hg, he, -⟩ := (joint_id.snd.sub hf).implicit hk (sub_eq_zero.mpr hx.symm) hi
  exact ⟨g, hg, hx, he.mono fun _ h => (sub_eq_zero.mp h).symm⟩

end Ode

-- end internal

/-! ### Superposition

We lift f to a pointwise operation on C(K) and show that it inherits
regularity. Crucial step: the derivative of the lifted map is represented
by the lift of the derivative (`super_deriv`: MVT at each point of K,
uniform by compactness). So we can just lift again on the derivative,
etc. (`super_step`).

No operator-norm continuity of evaluation in K is needed.
-/

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

-- begin internal

namespace Superposition
section

/-- We will first produce Df in a more convenient space; each element g
there describes a derivative by v ↦ B(g,v). -/
theorem joint_succ_of_bilinear {f : P → E → F} {g : P → E → G}
    (hf : Joint 0 f p x) (hg : Joint k g p x)
    {B : G × E → F} (hB : IsBoundedBilinearMap ℝ B)
    (h : ∀ᶠ z in 𝓝 (p, x), (fun y => f z.1 y - f z.1 z.2 - B (g z.1 z.2, y - z.2))
      =o[𝓝 z.2] (fun y => y - z.2)) :
    Joint (k + 1) f p x := by
  let L := hB.toContinuousLinearMap
  have d : ∀ᶠ z in 𝓝 (p, x), HasFDerivAt (f z.1) (L (g z.1 z.2)) z.2 :=
    h.mono fun _ ho => hasFDerivAt_iff_isLittleO.mpr ho
  exact joint_succ_iff.mpr ⟨hf, d.mono fun _ h => h.differentiableAt,
    (hg.post' L.contDiff).congr (d.mono fun _ h => h.fderiv)⟩

def super (f : P × K → E → F) (p : P) (x : C(K, E)) : C(K, F) :=
  Classical.epsilon fun y => ∀ i, y i = f (p, i) (x i)

variable {x : C(K, E)} {f : P × K → E → F}

-- Tube lemma + continuous evaluation.

omit [NormedSpace ℝ E] in
theorem along_eval {S : Set K} (hS : IsCompact S) (Q : (P × K) × E → Prop)
    (h : ∀ i ∈ S, ∀ᶠ z in 𝓝 ((p, i), x i), Q z) :
    ∀ᶠ z in 𝓝 (p, x), ∀ i ∈ S, Q ((z.1, i), z.2 i) := by
  apply hS.eventually_forall_of_forall_eventually
  intro i hi
  have hc : ContinuousAt (fun z : (P × C(K, E)) × K => ((z.1.1, z.2), z.1.2 z.2)) ((p, x), i) := by
    fun_prop
  exact hc.eventually (h i hi)

theorem joint_all (hk : k ≠ ⊤) (hf : ∀ i, Joint k f (p, i) (x i)) :
    ∀ᶠ z in 𝓝 (p, x), ∀ i, Joint k f (z.1, i) (z.2 i) := by
  simpa using along_eval (x := x) isCompact_univ (fun z => Joint k f z.1 z.2)
    (fun i _ => (hf i).eventually hk)

theorem super_eq (hf : ∀ i, Joint k f (p, i) (x i)) :
    ∀ i, super f p x i = f (p, i) (x i) := by
  have hc : Continuous (fun i => f (p, i) (x i)) :=
    continuous_iff_continuousAt.mpr fun i =>
      (hf i).continuousAt.comp_of_eq
        ((continuousAt_const.prodMk continuousAt_id).prodMk x.continuous.continuousAt) rfl
  exact Classical.epsilon_spec (p := fun y : C(K, F) => ∀ i, y i = f (p, i) (x i))
    ⟨⟨_, hc⟩, fun i => rfl⟩

theorem super_continuous (hf : ∀ i, Joint 0 f (p, i) (x i)) :
    ContinuousAt (uncurry (super f)) (p, x) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.mpr fun S hS U hU h => ?_
  have hc (i) (hi : i ∈ S) : ∀ᶠ z in 𝓝 ((p, i), x i), f z.1 z.2 ∈ U :=
    (hf i).continuousAt.eventually (hU.mem_nhds (show f (p, i) (x i) ∈ U from super_eq hf i ▸ h hi))
  filter_upwards [along_eval hS (fun z => f z.1 z.2 ∈ U) hc, joint_all (by simp) hf]
    with z hz hj i hi
  rw [Function.uncurry, super_eq hj]
  exact hz i hi

theorem super_zero (hf : ∀ i, Joint 0 f (p, i) (x i)) : Joint 0 (super f) p x :=
  joint_zero_iff.mpr ((joint_all (by simp) hf).mono fun _ => super_continuous)

def app (a : C(K, E →L[ℝ] F)) (x : C(K, E)) : C(K, F) :=
  ⟨fun i => a i (x i), a.continuous.clm_apply x.continuous⟩

theorem bounded_app : IsBoundedBilinearMap ℝ (uncurry (app (K := K) (E := E) (F := F))) where
  add_left _ _ _ := rfl
  smul_left _ _ _ := rfl
  add_right a _ _ := ContinuousMap.ext fun i => (a i).map_add _ _
  smul_right _ a _ := ContinuousMap.ext fun i => (a i).map_smul _ _
  bound := by
    refine ⟨1, one_pos, fun a x => ?_⟩
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro i
    exact ((a i).le_opNorm (x i)).trans
      (mul_le_mul (a.norm_coe_le_norm i) (x.norm_coe_le_norm i) (norm_nonneg _) (norm_nonneg a))

theorem super_deriv (hf : ∀ i, Joint 1 f (p, i) (x i)) :
    (fun y => super f p y - super f p x - app (super (fun q => fderiv ℝ (f q)) p x) (y - x))
      =o[𝓝 x] (fun y => y - x) := by
  let D := super (fun q => fderiv ℝ (f q)) p x
  have de : ∀ i, D i = fderiv ℝ (f (p, i)) (x i) :=
    super_eq fun i => (hf i).fderiv (j := 0) le_rfl
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h : ∀ᶠ y : C(K, E) in 𝓝 x, ∀ i ∈ univ,
      ‖f (p, i) (y i) - f (p, i) (x i) - D i (y i - x i)‖ ≤ ε * ‖y i - x i‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro i _
    have ht : ContinuousAt (fun z : C(K, E) × K => ((p, z.2), z.1 z.2, x z.2)) (x, i) := by
      fun_prop
    refine ht.eventually (eventually_norm_image_sub_le (p := (p, i)) (x := x i) (f := f)
      (C := ε) (fun q => D q.2) ?_)
    rw [eventually_and]
    refine ⟨((hf i).eventually (by simp)).mono fun _ h => h.differentiableAt, ?_⟩
    have dc : ContinuousAt (fun z : (P × K) × E => D z.1.2) ((p, i), x i) := by fun_prop
    exact ((hf i).continuousAt_fderiv.sub dc).norm.eventually (ge_mem_nhds (by
      simpa only [Pi.sub_apply, de, sub_self, norm_zero] using hε))
  filter_upwards [h, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (joint_all (by simp) hf)] with y hy he
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (y - x)))).mpr ?_
  intro i
  change ‖super f p y i - super f p x i - D i (y i - x i)‖ ≤ _
  rw [super_eq hf, super_eq (x := y) he]
  refine (hy i trivial).trans ?_
  exact mul_le_mul_of_nonneg_left ((y - x).norm_coe_le_norm i) hε.le

theorem super_step (hf : ∀ i, Joint (k + 1) f (p, i) (x i))
    (ih : Joint k (super (fun q => fderiv ℝ (f q))) p x) :
    Joint (k + 1) (super f) p x := by
  have h := joint_all (k := 1) (by simp) fun i => (hf i).of_le (by simp)
  exact joint_succ_of_bilinear (super_zero fun i => (hf i).of_le bot_le) ih bounded_app
    (h.mono fun _ => super_deriv)

end

-- The target universe stabilizes after taking one derivative.

universe u v

theorem super_nat {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : C(K, E)} {n : ℕ} {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × K → E → F} (hf : ∀ i, Joint n f (p, i) (x i)) :
    Joint n (super f) p x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero] at *
    exact super_zero hf
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    exact super_step hf (ih fun i => (hf i).fderiv le_rfl)

end Superposition
open Superposition

-- end internal

/-- Pointwise operations on continuous maps over a compact space. -/
public theorem joint_superposition {f : P × K → E → F} {x : C(K, E)}
    (hf : ∀ i, Joint k f (p, i) (x i)) :
    ∃ g : P → C(K, E) → C(K, F),
      Joint k g p x ∧
      ∀ᶠ z in 𝓝 (p, x), ∀ i, g z.1 z.2 i = f (z.1, i) (z.2 i) := /-impl-/ by
  have hz (i) : Joint 0 f (p, i) (x i) := (hf i).of_le bot_le
  refine ⟨super f, joint_iff_forall_nat.mpr ?_,
    (joint_all (by simp) hz).mono fun _ h => super_eq h⟩
  rintro (_ | n) hn
  · rw [Nat.cast_zero]
    exact super_zero hz
  rw [Nat.cast_succ] at hn ⊢
  exact super_step (fun i => (hf i).of_le hn) (super_nat fun i => (hf i).fderiv hn)

/-- Bundle the compact parameter into the normed target. -/
public theorem joint_curry {f : P × K → E → F}
    (hf : ∀ i, Joint k f (p, i) x) :
    ∃ g : P → E → C(K, F),
      Joint k g p x ∧
      ∀ᶠ z in 𝓝 (p, x), ∀ i, g z.1 z.2 i = f (z.1, i) z.2 := /-impl-/ by
  let L : E →L[ℝ] C(K, E) := ContinuousLinearMap.const ℝ K
  obtain ⟨g, hg, he⟩ := joint_superposition (x := L x) hf
  have ht : Tendsto (fun z => (z.1, L z.2)) (𝓝 (p, x)) (𝓝 (p, L x)) :=
    continuousAt_fst.prodMk (L.continuous.continuousAt.comp continuousAt_snd)
  exact ⟨_, hg.comp (joint_const_param L.contDiff.contDiffAt),
    ht.eventually he⟩

/-- A sufficient condition to be `Joint` into `C(K,F)` (not claiming necessity). -/
public theorem joint_curry_of_eval {f : P → E → C(K, F)}
    (hf : ∀ i, Joint k (fun r y => f r.1 y r.2) (p, i) x) :
    Joint k f p x := /-impl-/ by
  obtain ⟨g, hg, he⟩ := joint_curry hf
  exact hg.congr <| he.mono fun _ h => (ContinuousMap.ext h).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
