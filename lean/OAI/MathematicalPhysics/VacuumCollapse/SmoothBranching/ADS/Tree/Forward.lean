module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIForward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Operators with forward kernel

Provider of `ForwardAPI`. Part of the formalization's variant approach to
ADS's discussion in qquartic (recovering the distribution and determining
the coefficients).

Write J = K − a • M − b • L. A pair operator with forward-supported kernel.
We analyze this class of operators by a principal symbol calculus, following
the spirit of qquartic. We avoid general microlocal theory and keep differentiations
first-order, working with a finite filtration defined using moments (commutators).
Calibration (limits along anisotropic packets) determines the symbol inductively.
The last two levels, below calibration's resolution, instead use shear covariance,
again read out on packets.

## Pointwise splitting

For regular input pair C, sign flips s, D=flips s C, consider branch functional
`T f := J(χ f)(D)`. Here χ is any rapid phase-invariant cutoff
`Cut C χ`: locally 1 at C, locally zero at the other possible forward
preimages of D (up to phases). Such cutoffs exist via the proper phase-invariant
tag (tang and rad of each leg): tags of the finitely many flipped and swapped
centers are distinct by regularity. One can choose so the same cutoff works
at nearby C and at any rephasing of C.

T, a continuous complex-linear functional on rapid functions, is independent
of the cutoff. Indeed by kernel support, J(·)(D) vanishes on inputs zero near
all forward preimages (for compact input, tile test with output near D;
then use rapid compact approximation with same support restriction). Hence
T supported at the phase orbit of C. Invariant on twisting input by phases
(so factors through projectCh), and zero on inputs multiplied by a total momentum
component minus value at C, by chirp covariance.

## Branch filtration

Write q(x) = tang x.1 − tang C.1. For ℓ: V 3, write Qℓ = q · ℓ.
Branch order ≤ k means T satisfying conditions above plus T(Qℓ^(k+1) f)=0.
By support and a seminorm bound for J, finite order exists uniformly in s,C
(DistAPI; multiplying by cutoff costs zero derivatives). Abbreviate "order k".
Differentiation in ℓ ⇒ T(Qℓ^k Qm f)=0. Hence top moment f↦T(Qℓ^k f) has order zero.

Order zero implies T f = u projectCh(f)(C) for a scalar u. Indeed, fix a symmetric
rapid charged z nowhere-zero at regular pairs (each leg: first complex conjugate
spinor component to fourth power times Gaussian). Locally projectCh(f)/z has form
h(tang₁,total), h smooth via submersion push-forward and phase orbit
characterization nearby. (On a sheet determined by signs of rad, the fibers
are phase orbits. Multiply ratio by a test cutoff whose push-forward is 1 locally.)
Thus if vanishing at C then expressible near orbit as
sum of terms with factors qᵢ and total offsets, via secant
(`SmoothBranching.PDE.Secant`). Coefficients can be extended with compact cutoff.
So T f zero as desired.

Symbol:
```
σ_k(ℓ) = i^k/k! * T(Qℓ^k z) / z(C)
```
Continuous in ℓ. If zero identically implies lower order.

## Inductive decomposition

Let T be any functional of branch order k>0. For j:Fin 3 choose compact smooth
equivariant vector fields Vj near orbit lifting q-derivatives eⱼ with total fixed
(`liftTang`, cutoff). Set
```
Tⱼ f = T(qⱼ f)
T' f = T f − (1/k) ∑ Tⱼ(Vj f)
```
All have order k−1. Moment gain for Tⱼ as above. For T', expanding Vj(Qℓ^k f)
inside Tⱼ only k ℓⱼ Qℓ^(k-1) f contributes, and summing cancels exactly.

## Packet pairing

Fix C,s,D as above and ℓ with ξ=act(symM ℓ) C.1 of nonzero rad. Let P be a
continuous complex-linear rapid operator whose evaluation near D has branch
order k (at corresponding flipped preimage). For raw packets (p≥2) F,G at
C,ξ and flipped centers respectively, both at Scale, with S = probeScale, we have
```
form P F G / S^k → σ_k(ℓ) * a_F * conj a_G.
```
In `Germ.read` the outputs are already flipped, and tester taken unflipped.
k=0 via order-zero formula, localizing output tester by cutoff near D,
absorbing conjugate multiplier (symbol smooth in output point),
flip, packet inner product limit.

k>0: inductive decomposition gives corresponding operators Pⱼ,P' at lower
order (using fixed Vj). So P' contributes zero to limit. For remaining terms,
Vj F / S is raw of amplitude i ℓⱼ a_F by lift property and Packet.Raw.diff.
Conclude by induction and summing, since
`i/k ∑ ℓⱼ σ_{k-1}(Tⱼ) = σ_k(T)`.

Therefore also for J itself assuming uniform branch order k, by localization of
input via χ. Specializing F,G to probe raws yields
`probeEval quartic(J) / S^k → σ_k` via projection and dilation invariance.
Also by shear covariance (F,G and sheared raws), symbol unchanged when moving
C.1 to C.1 + act H ξ (H symmetric), keeping regularity and same ξ (changing ℓ
accordingly).

## Elimination

Calibration hypotheses for ProbeOK (dense ℓ): along suitable p/filter, twice
probeEval for J/S² is
```
(q − a) f * δ + o(1) − b log S * (2(rx² + ry²) δ + o(1)),
```
f classical kernel, δ noFlips indicator.
* k>2: hence symbol zero, descend.
* k=2: finiteness ⇒ b=0. Now 2σ₂=(q−a) f δ. But f admits no continuous
  extension at some C (`exists_no_probe_extension`). Thus a=q; descend.
* k=1: shear from C.1 to −C.1 (`shear_neg`), changing ℓ→−ℓ.
  But symbol even under this position change alone, by phase covariance of
  output and z (phases cancel for no flips, and also any flips for π).
  Odd in ℓ, hence zero (dense). Descend.
* k=0: symbol independent of C.1 by shear (`shear_move`). Also invariant under
  swapping positions and signs simultaneously (exchange symmetries), hence
  independent of C entirely. Phase covariance kills all except no flips.
  For symmetric charged input at regular D, J evaluation reconstructed as
  twice sum of branch evaluations (swapped counterparts equal). Thus J equals
  twice σ₀(no flips) times project (all rapid input, extend in D by continuity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Forward

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume FastComplex

sb_fix_matrix

attribute [local irreducible] spn

variable {f g : PairFn} {C D X : Pr} {J : PairOp} {s : Signs}

/-! ## Tags -/

abbrev Tags := (V 3 × ℝ) × (V 3 × ℝ)

def tag (C : Pr) : Tags := ((tang C.1, rad C.1), (tang C.2, rad C.2))

theorem qua_tag : Qua tag :=
  ((qua_tang.prod qua_rad).pre Lin.fst).prod ((qua_tang.prod qua_rad).pre Lin.snd)

theorem tag_phases (t : ℝ × ℝ) (C : Pr) : tag (phases t C) = tag C := by
  simp only [tag, phases, tang_phase, rad_phase]

theorem tag_eq (h : tag X = tag C) : ∃ t, X = phases t C := by
  simp only [tag, Prod.mk.injEq, ← phase_orbit] at h
  obtain ⟨⟨t, ht⟩, u, hu⟩ := h
  exact ⟨(t,u), Prod.ext ht hu⟩

theorem proper_tag : IsProperMap tag := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨qua_tag.continuous, fun K hK ↦ ?_⟩
  let r (t : Tags) := √(-2 * (t.1.1 0 + t.2.1 0))
  obtain ⟨B, hB⟩ := (hK.image (show Continuous r by unfold r; fun_prop)).bddAbove
  have hc := (euclid Pr).toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall 0 B)
  refine hc.of_isClosed_subset (hK.isClosed.preimage qua_tag.continuous) (fun x hx ↦ ?_)
  change euclid Pr x ∈ Metric.closedBall 0 B
  rw [Metric.mem_closedBall, dist_zero_right, norm_euclid]
  have : pairing x x = -2 * ((tag x).1.1 0 + (tag x).2.1 0) := by
    simp only [tag, pairing_prod, pairing_pi, tang_energy]
    ring
  rw [this]
  exact hB ⟨_, hx, rfl⟩

abbrev Label := Signs × Bool

def base : Label := (noFlips, false)

def lift (l : Label) (D : Pr) := if l.2 then (flips l.1 D).swap else flips l.1 D

theorem lift_base (D : Pr) : lift base D = D := flips_noFlips D

theorem lift_continuous (l : Label) : Continuous (lift l) := by
  obtain ⟨s,_|_⟩ := l
  · exact (lin_flips s).continuous
  · exact continuous_swap.comp (lin_flips s).continuous

theorem lift_forward (l : Label) (D : Pr) : IsForward D (lift l D) := by
  obtain ⟨s,_|_⟩ := l
  · exact isForward_flips ..
  · exact (isForward_flips D s).trans (isForward_swap _)

theorem exists_lift (h : IsForward D X) : ∃ l, tag X = tag (lift l D) := by
  rcases h with h|h
  · obtain ⟨t,s,rfl⟩ := (pair_tang_orbit _ _).mpr h
    exact ⟨(s,false), tag_phases _ _⟩
  · obtain ⟨t,s,hs⟩ := (pair_tang_orbit D X.swap).mpr h
    refine ⟨(s,true), ?_⟩
    have : X = phases t.swap (lift (s,true) D) := by
      rw [show lift (s,true) D = _ from (rfl : _ = (flips s D).swap), phases_swap,
        Prod.swap_swap, ← hs, Prod.swap_swap]
    rw [this, tag_phases]

theorem inj_rad {v : V 4} (h : rad v ≠ 0) : Injective (fun b ↦ rad (mirror b v)) := by
  rintro (_|_) (_|_) e <;> try rfl
  all_goals simp only [mirror_false, rad_mirror_true] at e; exfalso; apply h; linarith

theorem inj_tag (hD : RegPair D) : Injective (fun l ↦ tag (lift l D)) := by
  rintro ⟨s,_|_⟩ ⟨t,_|_⟩ e <;>
    simp only [lift, Bool.false_eq_true, ↓reduceIte, tag, flips, Prod.fst_swap, Prod.snd_swap,
      tang_mirror, Prod.mk.injEq] at e
  · rw [show s = t from Prod.ext (inj_rad hD.fst e.1.2) (inj_rad hD.snd e.2.2)]
  · exact (hD.ne e.1.1).elim
  · exact (hD.ne e.2.1).elim
  · rw [show s = t from Prod.ext (inj_rad hD.fst e.2.2) (inj_rad hD.snd e.1.2)]

/-! ## Cutoffs -/

theorem test_tag {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set Tags}
    {f : Tags → F} (hf : Test U f) : Test (tag ⁻¹' U) (f ∘ tag) :=
  let h := tsupport_comp_subset_preimage f qua_tag.continuous
  ⟨hf.smooth.comp qua_tag.contDiff, (proper_tag.isCompact_preimage hf.compact).of_isClosed_subset
    (isClosed_tsupport _) h, h.trans (Set.preimage_mono hf.sub)⟩

structure Cut (C : Pr) (χ : PairFn) : Prop where
  rapid : Rapid χ
  invariant (t : ℝ × ℝ) (X : Pr) : χ (phases t X) = χ X
  near {X : Pr} : tag X = tag C → χ =ᶠ[𝓝 X] 1
  away {X : Pr} : IsForward C X → tag X ≠ tag C → χ =ᶠ[𝓝 X] 0

variable {χ : PairFn}

theorem complex_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {x : E} (hU : U ∈ 𝓝 x) :
    ∃ φ : E → ℂ, Test U φ ∧ φ =ᶠ[𝓝 x] 1 := by
  obtain ⟨φ,hφ,_,he⟩ := test_cutoff isCompact_singleton isOpen_interior
    (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU))
  refine ⟨_, (hφ.mono interior_subset).post Complex.ofRealCLM, ?_⟩
  filter_upwards [he x rfl] with y hy
  simp only [Complex.ofRealCLM_apply, hy, Pi.one_apply, Complex.ofReal_one]

theorem exists_cut (hC : RegPair C) : ∃ χ, ∀ᶠ Y in 𝓝 C, Cut Y χ := by
  let F := Set.range fun l : {l // l ≠ base} ↦ tag (lift l.val C)
  have h : tag C ∉ F := by
    rintro ⟨l,e⟩
    exact l.property (inj_tag hC (e.trans (congrArg tag (lift_base _)).symm))
  have hc : IsClosed F := (Set.finite_range _).isClosed
  obtain ⟨φ,hφ,he⟩ := complex_cutoff (hc.isOpen_compl.mem_nhds h)
  have he' : ∀ᶠ Y in 𝓝 C, ∀ l : {l // l ≠ base}, φ =ᶠ[𝓝 (tag (lift l.val Y))] 0 := by
    refine eventually_all.mpr fun l ↦
      ((qua_tag.continuous.comp (lift_continuous l.val)).tendsto C).eventually
        (hφ.eventually_out (not_not.mpr ⟨l, rfl⟩)).eventuallyEq_nhds
  refine ⟨φ ∘ tag, ?_⟩
  filter_upwards [(qua_tag.continuous.tendsto C).eventually he.eventuallyEq_nhds, he'] with Y hy h'
  have ht := test_tag hφ
  refine ⟨rapid_of_compact ht.smooth ht.compact, fun _ _ ↦ congrArg φ (tag_phases ..), ?_, ?_⟩
  · intro X e
    rw [← e] at hy
    exact hy.comp_tendsto (qua_tag.continuous.tendsto X)
  · intro X hf hn
    obtain ⟨l,e⟩ := exists_lift hf
    have : l ≠ base := by rintro rfl; rw [lift_base] at e; exact hn e
    have ha : φ =ᶠ[𝓝 (tag X)] 0 := e ▸ h' ⟨l,this⟩
    exact ha.comp_tendsto (qua_tag.continuous.tendsto X)

def cutoff (C : Pr) : PairFn := Classical.epsilon (Cut C)

theorem cut_cutoff (hC : RegPair C) : Cut C (cutoff C) := by
  obtain ⟨χ,h⟩ := exists_cut hC
  exact Classical.epsilon_spec ⟨χ,h.self_of_nhds⟩

theorem Cut.rephase (h : Cut C χ) (t : ℝ × ℝ) : Cut (phases t C) χ where
  rapid := h.rapid
  invariant := h.invariant
  near he := h.near (he.trans (tag_phases ..))
  away hf hn := h.away ((isForward_phases ..).trans hf) (by simpa only [tag_phases] using hn)

theorem tag_swap (C : Pr) : tag C.swap = (tag C).swap := rfl

variable [SchAPI]

theorem Cut.swap (h : Cut C χ) : Cut C.swap (exchange χ) where
  rapid := rapid_exchange h.rapid
  invariant t X := by
    unfold exchange
    exact h.invariant t.swap X.swap
  near {X} he :=
    (h.near (show tag X.swap = tag C by rw [tag_swap, he, tag_swap, Prod.swap_swap])).comp_tendsto
      (continuous_swap.tendsto X)
  away {X} hf hn := by
    have : tag X.swap ≠ tag C := fun he ↦ hn (by rw [tag_swap, ← he, tag_swap, Prod.swap_swap])
    exact (h.away ((isForward_swap _).trans (hf.trans (isForward_swap _))) this).comp_tendsto
      (continuous_swap.tendsto X)

/-! ## Pointwise kernel support -/

structure FW (J : PairOp) : Prop extends IsPairOp J where
  support : SameOn forwardᶜ (kernel J) 0

theorem FW.zero_compact (h : FW J) (hf : Rapid f) (hc : HasCompactSupport f)
    (hd : ∀ X, IsForward D X → X ∉ tsupport f) : J f D = 0 := by
  have hs : tsupport f ×ˢ {D} ⊆ forwardᶜ := by
    rintro ⟨X,Y⟩ ⟨hx, rfl : Y = D⟩ (he : IsForward X Y)
    exact hd X he.symm hx
  obtain ⟨U,V,_,hv,hU,hV,hUV⟩ :=
    generalized_tube_lemma hc isCompact_singleton isClosed_forward.isOpen_compl hs
  obtain ⟨φ,hφ,he⟩ := complex_cutoff (hv.mem_nhds (hV (show D ∈ {D} from rfl)))
  have ht : Test U f := ⟨hf.smooth,hc,hU⟩
  have e : φ * J f = 0 := by
    apply ip2_ext ((rapid_of_compact hφ.smooth hφ.compact).mul (h.rapid hf)) rapid_zero
    intro g hg
    let a := (fun x ↦ conj (φ x)) * g
    have ha : Test V a := hφ.conj.mul_right fun _ _ ↦ hg.smooth.contDiffAt
    calc
      _ = form J f a := by
        simp only [form, ip2, a, Pi.mul_apply, map_mul, starRingEnd_self_apply]
        congr 1; ext; ring
      _ = kernel J (tile f a) := (h.toCRapOp.kernel_tile hf _).symm
      _ = 0 := h.support (show Test forwardᶜ (tile f a) from (ht.tensor_mul ha.conj).mono hUV)
      _ = _ := by simp [ip2]
  simpa only [Pi.mul_apply, he.self_of_nhds, Pi.one_apply, one_mul, Pi.zero_apply] using congrFun e D

theorem FW.germ (h : FW J) (hf : Rapid f) (hg : Rapid g)
    (hd : ∀ X, IsForward D X → f =ᶠ[𝓝 X] g) : J f D = J g D := by
  obtain ⟨p,hp,hl⟩ := (hf.sub hg).compact_approx
  rw [← sub_eq_zero, ← Pi.sub_apply, ← h.sub hf hg]
  refine tendsto_nhds_unique ((h.lim hl).tendsto_apply D) ?_
  refine tendsto_const_nhds.congr (fun n ↦ (h.zero_compact (hp n).1 (hp n).2.1 ?_).symm)
  intro X hx hx'
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ ((hp n).2.2 hx')
  filter_upwards [hd X hx] with x hx
  exact sub_eq_zero.mpr hx

theorem FW.cut (h : FW J) {φ : PairFn} (hc : Cut C χ) (hp : Cut C φ)
    (hf : Rapid f) (hg : Rapid g) (hd : IsForward C D)
    (he : ∀ X, tag X = tag C → f =ᶠ[𝓝 X] g) : J (χ*f) D = J (φ*g) D := by
  apply h.germ (hc.rapid.mul hf) (hp.rapid.mul hg)
  intro X hx
  by_cases eh : tag X = tag C
  · exact ((hc.near eh).trans (hp.near eh).symm).mul (he X eh)
  · filter_upwards [hc.away (hd.trans hx) eh, hp.away (hd.trans hx) eh] with x h₁ h₂
    simp only [h₁, h₂, Pi.zero_apply, zero_mul]

/-! ## Splitting and reconstruction -/

abbrev Eval := PairFn → ℂ

def branch (J : PairOp) (s : Signs) (C : Pr) : Eval :=
  fun f ↦ J (cutoff C * f) (flips s C)

theorem FW.branch_eq (h : FW J) (hC : RegPair C) (hc : Cut C χ)
    (hf : Rapid f) : branch J s C f = J (χ * f) (flips s C) :=
  h.cut (cut_cutoff hC) hc hf hf (isForward_flips ..) fun _ _ ↦ .refl ..

theorem pmul (hf : Rapid f) (hg : Rapid g) : Rapid (f*g) := hf.mul hg

theorem FW.rephase (h : FW J) (hC : RegPair C) (hf : Rapid f) (t : ℝ × ℝ) :
    branch J s (phases t C) f = conj (character weights (signsAct s t)) * branch J s C f := by
  have hc := cut_cutoff hC
  rw [h.branch_eq (hC.phases t) (hc.rephase t) hf, flips_phases,
    (h.charged (pmul hc.rapid hf)).phases_eq]
  rfl

theorem FW.swap (h : FW J) (hC : RegPair C) (hf : Rapid f) :
    branch J s.swap C.swap (exchange f) = branch J s C f := by
  have hc := cut_cutoff hC
  rw [h.branch_eq hC.swap hc.swap (rapid_exchange hf)]
  change J (exchange (cutoff C*f)) (flips s C).swap = _
  rw [h.apply_exchange (pmul hc.rapid hf)]
  exact congrFun (h.symmetric (pmul hc.rapid hf)) (flips s C)

theorem FW.reconstruct (h : FW J) (hD : RegPair D) (hf : Rapid f)
    (he : exchange f = f) :
    J f D = 2 * ∑ s : Signs, branch J s (flips s D) f := by
  let φ : Label → PairFn := fun (s,b) ↦
    if b then exchange (cutoff (flips s D)) else cutoff (flips s D)
  have hc (l) : Cut (lift l D) (φ l) := by
    obtain ⟨s,_|_⟩ := l
    · exact cut_cutoff (hD.flips s)
    · exact (cut_cutoff (hD.flips s)).swap
  have hr (l) (_ : l ∈ Finset.univ) := pmul (hc l).rapid hf
  trans J (∑ l, φ l * f) D
  · apply h.germ hf (rapid_sum hr)
    intro X hx
    obtain ⟨l,e⟩ := exists_lift hx
    have eg : ∀ᶠ x in 𝓝 X, ∀ i, i ≠ l → φ i x = 0 := eventually_all.mpr fun i ↦
      eventually_imp_distrib_left.mpr fun hn ↦
        (hc i).away ((lift_forward i D).symm.trans hx)
          (fun eq ↦ hn (inj_tag hD (eq.symm.trans e)))
    filter_upwards [eg, (hc l).near e] with x heg hel
    rw [Finset.sum_apply, Fintype.sum_eq_single l, Pi.mul_apply, hel, Pi.one_apply, one_mul]
    exact fun i hn ↦ by rw [Pi.mul_apply, heg i hn, zero_mul]
  · rw [h.sum hr, Finset.sum_apply, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_bool, two_mul, branch, flips_flips]
    refine congrArg₂ (· + ·) ?_ rfl
    conv_lhs => rw [← he]
    exact congrFun (h.apply_exchange (hr (s,false) (Finset.mem_univ _))) D

/-! ## Moment functions -/

variable {k : ℕ} {v : V 3} {T : Eval}

def mom (v : V 3) (X : Pr) : ℂ := ↑(tang X.1 ⬝ᵥ v)

def q (C : Pr) (v : V 3) : PairFn := fun X ↦ ↑((tang X.1 - tang C.1) ⬝ᵥ v)

def tMom (v : V 3) (X : Pr) : ℂ := ↑(total X ⬝ᵥ v)

def tau (C : Pr) (v : V 3) : PairFn := fun X ↦ ↑((total X - total C) ⬝ᵥ v)

omit [SchAPI] in section

theorem q_eq (C : Pr) (v : V 3) (X) : q C v X = mom v X - mom v C := by
  simp only [q, mom, sub_dotProduct, Complex.ofReal_sub]

theorem tau_eq (C : Pr) (v : V 3) (X) : tau C v X = tMom v X - tMom v C := by
  simp only [tau, tMom, sub_dotProduct, Complex.ofReal_sub]

theorem temp_mom (v) : HasTemperateGrowth (mom v) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    ((bil_dot.left v).temp.comp (qua_tang.pre Lin.fst).temp)

theorem temp_q (C v) : HasTemperateGrowth (q C v) := by
  rw [funext (q_eq C v)]
  exact (temp_mom v).sub (HasTemperateGrowth.const _)

theorem temp_tMom (v) : HasTemperateGrowth (tMom v) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp ((bil_dot.left v).temp.comp qua_total.temp)

theorem temp_tau (C v) : HasTemperateGrowth (tau C v) := by
  rw [funext (tau_eq C v)]
  exact (temp_tMom v).sub (.const _)

theorem q_phases (C v t X) : q C v (phases t X) = q C v X := by
  simp only [q, phases, tang_phase]

end

theorem cmul (h : HasTemperateGrowth g) : CRapOp (fun f ↦ g * f) := cRapOp_temp h

theorem rtemp (h : HasTemperateGrowth g) (hf : Rapid f) : Rapid (g*f) := (cmul h).rapid hf

theorem rq (C v) (hf : Rapid f) : Rapid (q C v * f) := rtemp (temp_q ..) hf

theorem rqpow (C v k) (hf : Rapid f) : Rapid (q C v ^ k * f) := rtemp ((temp_q ..).pow _) hf

theorem rtau (C v) (hf : Rapid f) : Rapid (tau C v * f) := rtemp (temp_tau ..) hf

/-! ## Order of branch functionals -/

structure Kind (C : Pr) (T : Eval) : Prop extends CRapObs T where
  invariant ⦃f : PairFn⦄ : Rapid f → ∀ t, T (twist weights t f) = T f
  germ ⦃f g : PairFn⦄ : Rapid f → Rapid g → (∀ X, tag X = tag C → f =ᶠ[𝓝 X] g) → T f = T g
  conserve ⦃f : PairFn⦄ : Rapid f → ∀ v, T (tau C v * f) = 0

structure Order (k : ℕ) (C : Pr) (T : Eval) : Prop extends Kind C T where
  moment ⦃f : PairFn⦄ : Rapid f → ∀ v, T (q C v ^ (k+1) * f) = 0

theorem Kind.project (h : Kind C T) (hf : Rapid f) : T (projectCh f) = T f :=
  (twirl_projectAs weights).obs h.toRapObs hf (h.invariant hf)

theorem Kind.premul (h : Kind C T) (hg : HasTemperateGrowth g)
    (hinv : ∀ t X, g (phases t X) = g X) :
    Kind C (fun f ↦ T (g*f)) where
  toCRapObs := h.toCRapObs.comp (cmul hg)
  invariant {f} hf t := by
    convert h.invariant (rtemp hg hf) t using 2
    ext; simp only [twist, Pi.mul_apply, hinv]; ring
  germ _ _ hf hf' he := h.germ (rtemp hg hf) (rtemp hg hf') fun X e ↦
    (.mul (.refl ..) (he X e))
  conserve {f} hf v := by
    rw [mul_left_comm]
    exact h.conserve (rtemp hg hf) v

omit [SchAPI] in
theorem d_pairChirp (X f v) : fderiv ℝ (fun x ↦ pairChirp x f X) 0 v =
    Complex.I * (tMom v X * f X) := by
  have h := bil_dot.right (total X)
  have hd := ((hasDerivAt_cis _).hasFDerivAt.comp 0 (h.differentiable 0).hasFDerivAt).mul_const (f X)
  refine (congrArg (fun A : V 3 →L[ℝ] ℂ ↦ A v) hd.fderiv).trans ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Complex.real_smul, ContinuousLinearMap.comp_apply, h.d, dotProduct_zero,
    cis_zero, tMom]
  ring

theorem FW.map_tMom (h : FW J) (hf : Rapid f) (v X) :
    J (tMom v * f) X = tMom v X * J f X := by
  have e := ((rapObs_eval X).comp h.toRapOp).fderiv_param (rapAt_pairChirp 0 hf) v
  simp only [h.chirp _ hf, d_pairChirp] at e
  change _ = J (Complex.I • (tMom v * f)) X at e
  rw [h.csmul _ (rtemp (temp_tMom v) hf), Pi.smul_apply, smul_eq_mul] at e
  exact mul_left_cancel₀ Complex.I_ne_zero e.symm

theorem FW.kind (h : FW J) (s) (hC : RegPair C) : Kind C (branch J s C) := by
  have hc := cut_cutoff hC
  refine ⟨(cRapObs_eval (flips s C)).comp (h.toCRapOp.comp
    (cmul hc.rapid.hasTemperateGrowth)), ?_, ?_, ?_⟩
  · intro f hf t
    have e : cutoff C * twist weights t f = twist weights t (cutoff C * f) := by
      ext; simp only [twist, Pi.mul_apply, hc.invariant]; ring
    rw [branch, branch, e, h.apply_twist (pmul hc.rapid hf)]
  · intro f g hf hg he
    exact h.cut hc hc hf hg (isForward_flips ..) he
  · intro f hf v
    have hr := pmul hc.rapid hf
    have e : cutoff C * (tau C v * f) =
        tMom v * (cutoff C * f) - tMom v C • (cutoff C * f) := by
      ext; simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tau_eq]; ring
    rw [branch, e, h.sub (rtemp (temp_tMom v) hr) (hr.smul _), h.csmul _ hr,
      Pi.sub_apply, h.map_tMom hr, Pi.smul_apply, smul_eq_mul]
    simp only [tMom, total_flips, sub_self]

omit [SchAPI] in
theorem rtest {U : Set Pr} (hf : Test U f) : Rapid f := rapid_of_compact hf.smooth hf.compact

theorem Kind.order [DistAPI] (h : Kind C T) {A : ℝ}
    (hb : ∀ ⦃f⦄, Rapid f → ‖T f‖ ≤ A * spn k f) : Order k C T where
  toKind := h
  moment {f} hf v := by
    obtain ⟨φ,hφ,he⟩ := complex_cutoff (univ_mem (f := 𝓝 (tag C)))
    have hu : Test Set.univ ((φ ∘ tag)*f) :=
      (test_tag hφ).mul_right fun _ _ ↦ hf.smooth.contDiffAt
    trans T (q C v ^ (k+1) * ((φ ∘ tag)*f))
    · apply h.germ (rqpow _ _ _ hf) (rqpow _ _ _ (rtest hu))
      intro X e
      rw [← e] at he
      filter_upwards [(qua_tag.continuous.tendsto X).eventually he] with x hx
      simp only [Pi.mul_apply, comp_apply, hx, Pi.one_apply, one_mul]
    · exact rapObs_pow_zero h.toRapObs hb isOpen_univ (by
        intro g hg
        rw [Pi.zero_apply, ← h.zero]
        apply h.germ (rtest hg) rapid_zero
        intro X e
        obtain ⟨t,rfl⟩ := tag_eq e
        exact hg.eventually_out (fun he ↦ he.2 (by rw [q_phases, q_eq, sub_self])))
        (temp_q ..).1.contDiffOn hu

def All (J : PairOp) (k : ℕ) : Prop :=
  ∀ (s : Signs) {C}, RegPair C → Order k C (branch J s C)

theorem FW.finite [DistAPI] (h : FW J) : ∃ k, All J k := by
  obtain ⟨k,B,hB,hb⟩ := h.bound 0
  refine ⟨k, fun s {C} hC ↦ (h.kind s hC).order (A := B * (2^k * spn k (cutoff C))) ?_⟩
  intro f hf
  have hc := (cut_cutoff hC).rapid
  have hr := pmul hc hf
  rw [mul_assoc]
  exact ((h.rapid hr).norm_le 0 _).trans ((hb hr).trans
    (mul_le_mul_of_nonneg_left (hc.spn_mul hf k) hB.le))

/-! ## Polarization -/

omit [SchAPI] in
theorem lin_q (C X) : Lin (fun v ↦ q C v X) :=
  (Lin.of_linear Complex.ofRealCLM.toLinearMap).comp (bil_dot.right (tang X.1 - tang C.1))

theorem param_qpow (C v k) (hf : Rapid f) :
    RapAt (fun w ↦ q C w ^ k * f) v := by
  have h : HasTemperateGrowth (fun p : V 3 × Pr ↦ q C p.1 p.2) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (bil_dot.temp_comp
      (((qua_tang.pre Lin.fst).pre Lin.snd).temp.sub (.const (tang C.1))) Lin.fst.temp)
  exact (RapAt.const hf v).param_temp_mul (h.pow k)

omit [SchAPI] in
theorem d_qpow (C v w k f X) : fderiv ℝ (fun u ↦ (q C u ^ (k+1) * f) X) v w =
    (↑(k+1 : ℕ) : ℂ) * (q C w * (q C v ^ k * f)) X := by
  simp only [Pi.mul_apply, Pi.pow_apply]
  have h := (lin_q C X).differentiable v
  rw [fderiv_mul_const (h.fun_pow _), fderiv_fun_pow _ h, smul_apply, smul_apply, (lin_q C X).d,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

theorem Order.polar (h : Order k C T) (v w) (hf : Rapid f) :
    T (q C w * (q C v ^ k * f)) = 0 := by
  have e := h.toRapObs.fderiv_param (param_qpow C v (k+1) hf) w
  simp only [h.moment hf, d_qpow, fderiv_fun_const] at e
  change 0 = T ((↑(k+1 : ℕ) : ℂ) • (q C w * (q C v ^ k * f))) at e
  rw [h.csmul _ (rq _ _ (rqpow _ _ _ hf)), smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem Order.step (h : Order (k+1) C T) (w) :
    Order k C (fun f ↦ T (q C w * f)) where
  toKind := h.premul (temp_q C w) (q_phases C w)
  moment _ hf v := h.polar v w hf

theorem Order.top (h : Order k C T) (v) :
    Order 0 C (fun f ↦ T (q C v ^ k * f)) where
  toKind := h.premul ((temp_q C v).pow k) (fun _ _ ↦ congrArg (· ^ k) (q_phases ..))
  moment _ hf w := by rw [pow_one, mul_left_comm]; exact h.polar v w hf

/-! ## Charged frame -/

def leaf (x : V 4) : ℂ :=
  conj (Spin.asSpin x 0) ^ 4 * Complex.exp (-1 * ↑(pairing x x))

def z : PairFn := tensor leaf leaf

theorem rapid_leaf : Rapid leaf :=
  (rapid_gaussian (a := 1) (by simp)).temp_mul
    ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
      ((ContinuousLinearMap.proj 0 : CV 2 →L[ℝ] ℂ).hasTemperateGrowth.comp lin_asSpin.temp)).pow 4)

theorem rapid_z : Rapid z := rapid_tensor rapid_leaf rapid_leaf

omit [SchAPI] in section

theorem leaf_ne {x : V 4} (h : rad x ≠ 0) : leaf x ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr ?_)) (Complex.exp_ne_zero _)
  intro e
  apply h
  rw [rad, wedge, ← asSpin_re, ← asSpin_im x 0, e, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_self]

theorem chiral_leaf : Grav.chiral leaf := by
  intro t x
  rw [leaf, leaf, asSpin_phase_cis, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow, pairing_pi,
    Spin.dot_phase, ← Grav.cis_neg_pow_four, ← inv_pow, inv_cis, conj_cis, mul_assoc]
  rfl

theorem z_ne (h : RegPair C) : z C ≠ 0 := mul_ne_zero (leaf_ne h.fst) (leaf_ne h.snd)

theorem z_swap (C : Pr) : z C.swap = z C := mul_comm _ _

theorem charged_z : Charged weights z := charged_tensor chiral_leaf chiral_leaf

end

/-! ## Descent through the momentum submersion -/

abbrev Base := V 3 × V 3

def basePt (X : Pr) : Base := (tang X.1, total X)

def sheet (C : Pr) : Set Pr :=
  {X | RegPair X ∧ 0 < rad C.1 * rad X.1 ∧ 0 < rad C.2 * rad X.2}

omit [SchAPI] in section

theorem qua_base : Qua basePt := (qua_tang.pre Lin.fst).prod qua_total

theorem d_base (X D : Pr) :
    fderiv ℝ basePt X D = (fderiv ℝ tang X.1 D.1, fderiv ℝ total X D) := by
  have e := ((qua_tang.pre Lin.fst).differentiable X).hasFDerivAt.prodMk
    (qua_total.differentiable X).hasFDerivAt
  rw [show fderiv ℝ basePt X = _ from e.fderiv, ← qua_tang.d_pre Lin.fst X D]
  rfl

theorem sheet_sub (C : Pr) : Submerses (sheet C) basePt where
  isOpen := openDense_regPair.isOpen.inter
    ((isOpen_lt continuous_const (continuous_const.mul
      (qua_rad.continuous.comp continuous_fst))).inter
     (isOpen_lt continuous_const (continuous_const.mul
      (qua_rad.continuous.comp continuous_snd))))
  smooth := qua_base.contDiff.contDiffOn
  surj X hx := by
    rintro ⟨a,b⟩
    obtain ⟨u,hu⟩ := surj_tang hx.1.fst a
    obtain ⟨v,hv⟩ := surj_tang hx.1.snd (b-a)
    exact ⟨(u,v), by simp only [d_base, d_total, hu, hv, add_sub_cancel]⟩

theorem sheet_near (hc : RegPair C) (he : tag X = tag C) :
    X ∈ sheet C ∧ basePt X = basePt C := by
  obtain ⟨t,rfl⟩ := tag_eq he
  refine ⟨⟨hc.phases t, ?_, ?_⟩, ?_⟩
  · simpa only [phases, rad_phase] using mul_self_pos.mpr hc.fst
  · simpa only [phases, rad_phase] using mul_self_pos.mpr hc.snd
  · rw [basePt, basePt, total_phases]; simp only [phases, tang_phase]

theorem eq_tag_sheet {Y : Pr} (hx : X ∈ sheet C) (hy : Y ∈ sheet C)
    (e : basePt X = basePt Y) : tag X = tag Y := by
  have aux {x y : V 4} {r : ℝ} (h : tang x = tang y)
      (ha : 0 < r * rad x) (hb : 0 < r * rad y) : rad x = rad y :=
    (abs_eq_abs.mp (abs_rad_eq h)).resolve_right (by intro e; rw [e, mul_neg] at ha; linarith)
  simp only [basePt, total, Prod.mk.injEq] at e
  obtain ⟨h₁,h₂⟩ := e
  rw [h₁, add_right_inj] at h₂
  rw [tag, tag, h₁, h₂, aux h₁ hx.2.1 hy.2.1, aux h₂ hx.2.2 hy.2.2]

end

theorem sheet_image (hc : RegPair C) : basePt '' sheet C ∈ 𝓝 (basePt C) := by
  have hp := sheet_sub C
  obtain ⟨a,ha,he⟩ := hp.exists_push_one isCompact_singleton
    (Set.singleton_subset_iff.mpr ⟨C, (sheet_near hc rfl).1, rfl⟩)
  have ht := hp.test_push ha
  filter_upwards [ht.continuous.continuousAt.eventually_ne
    (show pushD basePt a (basePt C) ≠ 0 by rw [he _ rfl]; exact one_ne_zero)] with y hy
  exact Set.image_mono ha.sub (ht.sub (subset_tsupport _ hy))

omit [SchAPI] in
theorem cdDiv (hf : ContDiffAt ℝ ∞ f X) (hg : ContDiffAt ℝ ∞ g X) (hne : g X ≠ 0) :
    ContDiffAt ℝ ∞ (f / g) X := by
  have : f / g = f * g⁻¹ := by ext; exact div_eq_mul_inv ..
  rw [this]
  exact hf.mul (hg.inv hne)

theorem descend (hc : RegPair C) (hf : Rapid f) (hc' : Charged weights f) :
    ∃ g : Base → ℂ, ContDiff ℝ ∞ g ∧
      ∀ X, tag X = tag C → f =ᶠ[𝓝 X] fun Y ↦ g (basePt Y) * z Y := by
  obtain ⟨χ,hχ,he⟩ := complex_cutoff (sheet_image hc)
  have hp := sheet_sub C
  obtain ⟨a,ha,hpa⟩ := hp.lift_test hχ
  let b := f / z * a
  have hb : Test (sheet C) b := ha.mul_left (fun _ hx ↦
    cdDiv hf.smooth.contDiffAt rapid_z.smooth.contDiffAt (z_ne hx.1))
  refine ⟨_, (hp.test_push hb).smooth, fun X hx ↦ ?_⟩
  obtain ⟨hx',hx''⟩ := sheet_near hc hx
  rw [← hx''] at he
  filter_upwards [(qua_base.continuous.tendsto X).eventually he,
    hp.isOpen.mem_nhds hx'] with Y he' hy
  let L := ContinuousLinearMap.mul ℝ ℂ (f Y / z Y)
  have e (W) (hw : basePt W = basePt Y) : b W = L (a W) := by
    change f W / z W * a W = f Y / z Y * a W
    by_cases hw' : W ∈ sheet C
    · obtain ⟨t,rfl⟩ := tag_eq (eq_tag_sheet hw' hy hw)
      rw [hc'.phases_eq, charged_z.phases_eq, conj_character,
        mul_div_mul_left _ _ (character_ne_zero _ _)]
    · rw [(ha.eventually_out hw').self_of_nhds, Pi.zero_apply, mul_zero, mul_zero]
  rw [hp.push_fiber ha hb L e, hpa, he', Pi.one_apply]
  change f Y = f Y / z Y * 1 * z Y
  rw [mul_one, div_mul_cancel₀ _ (z_ne hy.1)]

def e (i : Fin 3) : V 3 := Pi.single i 1

omit [SchAPI] in section

theorem sum_e (x : V 3) : ∑ i, x i • e i = x := by
  ext i; simp [Finset.sum_apply, e, Pi.single_apply]

theorem base_expand (x : Base) :
    x = ∑ i, (x.1 i • (e i, (0 : V 3)) + x.2 i • (0, e i)) := by
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum_e]

theorem clm_expand (A : Base →L[ℝ] ℂ) (X C : Pr) :
    A (basePt X - basePt C) =
      ∑ i, (q C (e i) X * A (e i,0) + tau C (e i) X * A (0,e i)) := by
  conv_lhs => rw [base_expand (basePt X - basePt C)]
  simp only [map_sum, map_add, map_smul, Complex.real_smul, q, tau, e, dotProduct_single, mul_one]
  rfl

end

theorem Order.eval_charged (h : Order 0 C T) (hc : RegPair C) (hf : Rapid f)
    (hc' : Charged weights f) : T f = T z / z C * f C := by
  obtain ⟨g,hg,he⟩ := descend hc hf hc'
  obtain ⟨S,hS,hsec,_⟩ := PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ
    (Set.subset_univ _) hg.contDiffOn
  obtain ⟨φ,hφ,hφe⟩ := complex_cutoff (univ_mem (f := 𝓝 (tag C)))
  let A (v : Base) : PairFn := (φ ∘ tag) * fun X ↦ S (basePt X, basePt C) v * z X
  have hA (v) : Rapid (A v) := rtest ((test_tag hφ).mul_right fun _ _ ↦
    (((hS.comp (qua_base.contDiff.prodMk contDiff_const)).clm_apply contDiff_const).mul
      rapid_z.smooth).contDiffAt)
  let B (i) := q C (e i) * A (e i,0) + tau C (e i) * A (0,e i)
  have hB (i) (_ : i ∈ Finset.univ) : Rapid (B i) :=
    (rq _ _ (hA _)).add (rtau _ _ (hA _))
  have hzero (i) : T (B i) = 0 := by
    have hx := h.moment (hA (e i,0)) (e i)
    rw [pow_one] at hx
    unfold B
    rw [h.add (rq _ _ (hA _)) (rtau _ _ (hA _)), hx, h.conserve (hA _), add_zero]
  trans g (basePt C) * T z
  · rw [← sub_eq_zero, ← smul_eq_mul, ← h.csmul _ rapid_z, ← h.sub hf (rapid_z.smul _)]
    trans T (∑ i, B i)
    · apply h.germ (hf.sub (rapid_z.smul _)) (rapid_sum hB)
      intro X hx
      rw [← hx] at hφe
      filter_upwards [he X hx, (qua_tag.continuous.tendsto X).eventually hφe] with Y hy hy'
      rw [Pi.sub_apply, hy, Pi.smul_apply, smul_eq_mul, ← sub_mul, hsec _ trivial _ trivial,
        clm_expand, Finset.sum_mul, Finset.sum_apply]
      simp only [B, A, Pi.add_apply, Pi.mul_apply, comp_apply, hy', Pi.one_apply, one_mul,
        add_mul, mul_assoc]
    · rw [h.sum hB]
      simp only [hzero, Finset.sum_const_zero]
  · rw [(he C rfl).self_of_nhds, mul_left_comm (_ / _), div_mul_cancel₀ _ (z_ne hc)]

theorem Order.eval (h : Order 0 C T) (hc : RegPair C) (hf : Rapid f) :
    T f = T z / z C * projectCh f C := by
  rw [← h.project hf]
  exact h.eval_charged hc (rapid_projectCh hf) (charged_projectCh hf.continuous)

/-! ## Symbols -/

def factor (k : ℕ) : ℂ := Complex.I ^ k / (k.factorial : ℂ)

def symbol (k : ℕ) (C : Pr) (T : Eval) (v : V 3) : ℂ :=
  factor k * (T (q C v ^ k * z) / z C)

omit [SchAPI] in section

theorem factor_ne (k) : factor k ≠ 0 :=
  div_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

theorem factor_succ (k) :
    factor (k+1) = (↑(k+1 : ℕ) : ℂ)⁻¹ * Complex.I * factor k := by
  rw [factor, pow_succ, Nat.factorial_succ, Nat.cast_mul, factor,
    div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

theorem symbol_zero (C T v) : symbol 0 C T v = T z / z C := by simp [symbol, factor]

end

theorem Kind.continuous_symbol (h : Kind C T) (k) : Continuous (symbol k C T) :=
  continuous_iff_continuousAt.mpr fun v ↦
    continuousAt_const.mul ((h.toRapObs.smooth_param
      (param_qpow C v k rapid_z)).continuousAt.div_const _)

theorem symbol_congr {U} (he : ∀ ⦃f⦄, Rapid f → T f = U f) (v) :
    symbol k C T v = symbol k C U v := by
  rw [symbol, he (rqpow _ _ _ rapid_z), symbol]

theorem Order.drop (h : Order (k+1) C T) (hc : RegPair C)
    (hz : ∀ v, symbol (k+1) C T v = 0) : Order k C T where
  toKind := h.toKind
  moment {f} hf v := by
    rw [(h.top v).eval hc hf, (mul_eq_zero.mp (hz v)).resolve_left (factor_ne _), zero_mul]

theorem Order.congr {U} (h : Order k C T) (he : ∀ ⦃f⦄, Rapid f → T f = U f) :
    Order k C U where
  toCRapObs := h.toCRapObs.congr he
  invariant _ hf t := by rw [← he hf, ← he (rapid_twist _ hf _), h.invariant hf]
  germ _ _ hf hg e := by rw [← he hf, ← he hg, h.germ hf hg e]
  conserve _ hf v := by rw [← he (rtau _ _ hf), h.conserve hf]
  moment _ hf v := by rw [← he (rqpow _ _ _ hf), h.moment hf]

theorem Kind.sum_q (h : Kind C T) (v) (hf : Rapid f) :
    T (q C v * f) = ∑ i, ↑(v i) * T (q C (e i) * f) := by
  have hx : q C v * f = ∑ i, (v i : ℂ) • (q C (e i) * f) := by
    ext X
    rw [Pi.mul_apply, Finset.sum_apply]
    conv_lhs => rw [← sum_e v]
    let L := (lin_q C X).clm
    change L _ * _ = _
    simp only [map_sum, map_smul, Complex.real_smul, Finset.sum_mul, Pi.smul_apply,
      smul_eq_mul, Pi.mul_apply, mul_assoc]
    rfl
  rw [hx, h.sum (fun i _ ↦ (rq _ _ hf).smul _)]
  exact Finset.sum_congr rfl fun _ _ ↦ h.csmul _ (rq _ _ hf)

def lower (C : Pr) (T : Eval) (i : Fin 3) : Eval := fun f ↦ T (q C (e i) * f)

theorem Kind.symbol_step (h : Kind C T) (k v) :
    symbol (k+1) C T v = (↑(k+1 : ℕ) : ℂ)⁻¹ *
      ∑ i, (Complex.I * ↑(v i)) * symbol k C (lower C T i) v := by
  rw [symbol, factor_succ, pow_succ', mul_assoc (q C v), h.sum_q v (rqpow _ _ _ rapid_z),
    Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [symbol, lower]
  ring

abbrev principal (J : PairOp) (k : ℕ) (s : Signs) (C : Pr) : V 3 → ℂ :=
  symbol k C (branch J s C)

theorem FW.parity (h : FW J) (hc : RegPair C) (s v) :
    principal J 1 s C (-v) = -principal J 1 s C v := by
  have e : q C (-v) = -q C v := funext fun _ ↦ (lin_q ..).map_neg _
  unfold principal symbol
  rw [e, pow_one, pow_one, neg_mul,
    (h.kind s hc).neg (rq _ _ rapid_z), neg_div, mul_neg]

theorem FW.turn (h : FW J) (hc : RegPair C) (k s t v) :
    principal J k s (phases t C) v =
      character (weights - signsAct s weights) t * principal J k s C v := by
  have e : q (phases t C) v = q C v := by
    ext; simp only [q, phases, tang_phase]
  unfold principal symbol
  rw [e, h.rephase hc (rqpow _ _ _ rapid_z),
    charged_z.phases_eq, character_signsAct, sub_eq_add_neg, add_character,
    neg_character, conj_character, conj_character, ← inv_character weights,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem FW.half (h : FW J) (hc : RegPair C) (k s v) :
    principal J k s (-C.1,C.2) v = principal J k s C v := by
  rw [← Spin.phase_pi, ← Spin.phase_zero C.2]
  change principal J k s (phases (π,0) C) _ = _
  rw [h.turn hc, character_eq, cis_pi, cis_zero, one_zpow, mul_one]
  obtain ⟨_|_,b⟩ := s <;> norm_num [signsAct, signAct, weights]

theorem FW.kill (h : FW J) (hc : RegPair C) (k v) (hs : s ≠ noFlips)
    (he : ∀ t, principal J k s (phases t C) v = principal J k s C v) :
    principal J k s C v = 0 := by
  have hn : weights - signsAct s weights ≠ 0 := by
    obtain ⟨_|_,_|_⟩ := s
    · exact (hs rfl).elim
    all_goals decide
  by_contra ha
  have e : character (weights - signsAct s weights) = fun _ ↦ 1 := by
    ext t
    exact mul_right_cancel₀ ha (by rw [← h.turn hc, he, one_mul])
  have hi := integral_character (weights - signsAct s weights)
  rw [ite_eq_right hn, e, integral_const] at hi
  simp at hi

theorem FW.swap_zero (h : FW J) (hc : RegPair C) (s v) :
    principal J 0 s.swap C.swap v = principal J 0 s C v := by
  have he := h.swap (s := s) hc rapid_z
  rw [show exchange z = z from funext z_swap] at he
  unfold principal
  rw [symbol_zero, symbol_zero, z_swap, he]

/-! ## Derivative decomposition -/

abbrev Fields := Fin 3 → Pr → Pr

structure Lift (C : Pr) (R : Fields) : Prop where
  temp (i) : HasTemperateGrowth (R i)
  equiv (i t X) : R i (phases t X) = phases t (R i X)
  lift {X : Pr} : tag X = tag C →
    ∀ᶠ Y in 𝓝 X, ∀ i, fderiv ℝ basePt Y (R i Y) = (e i, 0)

omit [SchAPI] in
theorem exists_lift_fields (hc : RegPair C) : ∃ R, ∀ᶠ X in 𝓝 C, Lift X R := by
  let U : Set Tags := {p | p.1.2 ≠ 0 ∧ p.2.2 ≠ 0}
  have ho : IsOpen U := (isOpen_ne_fun continuous_fst.snd continuous_const).inter
    (isOpen_ne_fun continuous_snd.snd continuous_const)
  obtain ⟨φ,hφ,_,he⟩ := test_cutoff isCompact_singleton ho
    (Set.singleton_subset_iff.mpr (show tag C ∈ U from ⟨hc.fst,hc.snd⟩))
  let r (i) (X : Pr) := (liftTang (e i) X.1, liftTang (-e i) X.2)
  let R (i X) := φ (tag X) • r i X
  have hr (i) : Test (tag ⁻¹' U) (R i) := (test_tag hφ).smul_right fun X hx ↦
    ((contDiffAt_liftTang _ hx.1).comp X contDiffAt_fst).prodMk
      ((contDiffAt_liftTang _ hx.2).comp X contDiffAt_snd)
  refine ⟨R, ?_⟩
  filter_upwards [(qua_tag.continuous.tendsto C).eventually
    (he _ rfl).eventuallyEq_nhds] with D hD
  refine ⟨fun i ↦ (rapid_of_compact (hr i).smooth (hr i).compact).hasTemperateGrowth,
    fun i t X ↦ ?_, fun {X} hx ↦ ?_⟩
  · unfold R
    rw [tag_phases, (lin_phases t).map_smul]
    simp only [r, phases, liftTang_phase]
  · rw [← hx] at hD
    filter_upwards [(qua_tag.continuous.tendsto X).eventually hD] with Y hy i
    change φ (tag Y) = 1 at hy
    have hU : tag Y ∈ U := hφ.sub (subset_tsupport _ (hy.trans_ne one_ne_zero))
    simp only [R, hy, one_smul, d_base, d_total, r, d_liftTang _ hU.1, d_liftTang _ hU.2,
      add_neg_cancel]

variable {R : Fields}

def field (R : Fields) (i : Fin 3) : PairOp :=
  fun f X ↦ fderiv ℝ f X (R i X)

theorem Lift.op (h : Lift C R) (i) : CRapOp (field R i) := cRapOp_field (h.temp i)

omit [SchAPI] in
theorem Lift.twist_field (h : Lift C R) (i t) (hf : Rapid f) :
    field R i (twist weights t f) = twist weights t (field R i f) := by
  ext X
  have hp := lin_phases t
  have hd := ((hf.differentiable _).hasFDerivAt.comp X
    (hp.differentiable X).hasFDerivAt).const_mul (character weights t)
  unfold field
  rw [show fderiv ℝ (twist weights t f) X = _ from hd.fderiv]
  simp only [twist, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hp.d, h.equiv]

omit [SchAPI] in section

theorem d_offset {p : Pr → V 3} (hp : Qua p) (X D C : Pr) (v : V 3) :
    fderiv ℝ (fun Y ↦ (((p Y - p C) ⬝ᵥ v : ℝ) : ℂ)) X D =
    ↑(fderiv ℝ p X D ⬝ᵥ v) := by
  have h := bil_dot.left v
  have hd := Complex.ofRealCLM.hasFDerivAt.comp X ((h.differentiable _).hasFDerivAt.comp X
    ((hp.differentiable X).hasFDerivAt.sub_const (p C)))
  refine (congrArg (fun A : Pr →L[ℝ] ℂ ↦ A D) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, h.d, Complex.ofRealCLM_apply]

theorem base_fst {Y D} {i : Fin 3} (h : fderiv ℝ basePt Y D = (e i, 0)) :
    fderiv ℝ tang Y.1 D.1 = e i := by
  rw [d_base] at h
  exact congrArg Prod.fst h

theorem Lift.phase_pair (h : Lift C R) (i v) :
    pairing (act (symM v) C.1) (R i C).1 = v i := by
  rw [pairing_pi, ← d_tang_dot, base_fst ((h.lift rfl).self_of_nhds i),
    e, single_dotProduct, one_mul]

theorem Lift.tau_field (h : Lift C R) (i v) (hf : Rapid f) (hx : tag X = tag C) :
    field R i (tau C v * f) =ᶠ[𝓝 X] tau C v * field R i f := by
  filter_upwards [h.lift hx] with Y hy
  have he := hy i
  rw [d_base, Prod.mk.injEq] at he
  have e : fderiv ℝ (tau C v) Y (R i Y) = 0 := by
    unfold tau
    rw [d_offset qua_total, he.2, zero_dotProduct, Complex.ofReal_zero]
  rw [Pi.mul_apply, field, fderiv_mul ((temp_tau ..).1.differentiable (by simp) Y)
    (hf.differentiable Y)]
  simp only [add_apply, smul_apply, e, mul_zero, add_zero, field,
    smul_eq_mul]

theorem Lift.qpow_field (h : Lift C R) (i v k) (hf : Rapid f) (hx : tag X = tag C) :
    field R i (q C v ^ (k+1) * f) =ᶠ[𝓝 X]
      q C v ^ (k+1) * field R i f +
        ((↑(k+1 : ℕ) : ℂ) * ↑(v i)) • (q C v ^ k * f) := by
  filter_upwards [h.lift hx] with Y hy
  have e : fderiv ℝ (q C v) Y (R i Y) = ↑(v i) := by
    unfold q
    rw [d_offset (qua_tang.pre Lin.fst), qua_tang.d_pre Lin.fst, base_fst (hy i),
      e, single_dotProduct, one_mul]
  have hd := (temp_q C v).1.differentiable (by simp) Y
  rw [field, fderiv_mul (hd.pow _) (hf.differentiable Y), fderiv_pow _ hd]
  simp only [add_apply, smul_apply, smul_eq_mul, e, nsmul_eq_mul, Nat.add_sub_cancel,
    Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, field]
  ring

end

theorem Kind.via_field (h : Kind C T) (hR : Lift C R) (i) :
    Kind C (fun f ↦ T (field R i f)) where
  toCRapObs := h.toCRapObs.comp (hR.op i)
  invariant _ hf t := by rw [hR.twist_field i t hf, h.invariant ((hR.op i).rapid hf)]
  germ _ _ hf hg he := h.germ ((hR.op i).rapid hf) ((hR.op i).rapid hg) fun X hx ↦ by
    filter_upwards [(he X hx).eventuallyEq_nhds] with Y hy
    simp only [field, hy.fderiv_eq]
  conserve _ hf v := by
    rw [h.germ ((hR.op i).rapid (rtau _ _ hf))
      (rtau _ _ ((hR.op i).rapid hf)) (fun _ ↦ hR.tau_field i v hf),
      h.conserve ((hR.op i).rapid hf)]

theorem Order.moment_field (h : Order k C T) (hR : Lift C R) (i v) (hf : Rapid f) :
    T (field R i (q C v ^ (k+1) * f)) =
      ↑(k+1 : ℕ) * (↑(v i) * T (q C v ^ k * f)) := by
  have ha := rqpow C v (k+1) ((hR.op i).rapid hf)
  have hb := rqpow C v k hf
  rw [h.germ ((hR.op i).rapid (rqpow C v (k+1) hf)) (ha.add (hb.smul _))
      (fun _ ↦ hR.qpow_field i v k hf),
    h.add ha (hb.smul _), h.csmul _ hb,
    h.moment ((hR.op i).rapid hf), zero_add, smul_eq_mul, mul_assoc]

omit [SchAPI] in
theorem Kind.sub_sum (h : Kind C T) {A : Fin 3 → Eval}
    (hA : ∀ i, Kind C (A i)) (c : ℂ) :
    Kind C (fun f ↦ T f - c * ∑ i, A i f) where
  toCRapObs := h.toCRapObs.op_sub
    ((cRapObs_sum (fun i _ ↦ (hA i).toCRapObs)).op_smul c)
  invariant _ hf t := by simp only [h.invariant hf, (hA _).invariant hf]
  germ _ _ hf hg he := by simp only [h.germ hf hg he, (hA _).germ hf hg he]
  conserve _ hf v := by
    simp only [h.conserve hf, (hA _).conserve hf, Finset.sum_const_zero, mul_zero, sub_self]

theorem Order.lower_eval (h : Order (k+1) C T) (i) : Order k C (lower C T i) := h.step _

theorem Order.residual (h : Order (k+1) C T) (hR : Lift C R) :
    Order k C (fun f ↦ T f - (↑(k+1 : ℕ) : ℂ)⁻¹ * ∑ i, lower C T i (field R i f)) where
  toKind := h.sub_sum (fun i ↦ (h.lower_eval i).via_field hR i) _
  moment {f} hf v := by
    simp only [(h.lower_eval _).moment_field hR _ _ hf]
    have hn : (↑(k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn, pow_succ', mul_assoc,
      h.sum_q v (rqpow _ _ _ hf)]
    exact sub_self _

/-! ## Local operators of finite order -/

def eval (J : PairOp) (C : Pr) : Eval := fun f ↦ J f C

structure Germ (J : PairOp) (k : ℕ) (C : Pr) : Prop extends CRapOp J where
  order : ∀ᶠ X in 𝓝 C, Order k X (eval J X)

def localized (J : PairOp) (s : Signs) (χ : PairFn) : PairOp :=
  fun f X ↦ J (χ*f) (flips s X)

theorem FW.localized_germ (h : FW J) (ho : All J k) (hc : RegPair C) (s)
    (hχ : ∀ᶠ X in 𝓝 C, Cut X χ) : Germ (localized J s χ) k C where
  toCRapOp := (ortho_flips s).tame.toCRapOp.comp
    (h.toCRapOp.comp (cmul hχ.self_of_nhds.rapid.hasTemperateGrowth))
  order := by
    filter_upwards [openDense_regPair.isOpen.mem_nhds hc, hχ] with X hx hχ
    exact (ho s hx).congr fun _ hf ↦ h.branch_eq hx hχ hf

def step (J : PairOp) (i : Fin 3) : PairOp :=
  fun f X ↦ lower X (eval J X) i f

def rem (J : PairOp) (R : Fields) (k : ℕ) : PairOp :=
  fun f ↦ J f - (↑(k+1 : ℕ) : ℂ)⁻¹ • (∑ i, step J i (field R i f))

theorem Germ.step_germ (h : Germ J (k+1) C) (i) : Germ (step J i) k C where
  order := h.order.mono fun _ hx ↦ hx.lower_eval i
  toCRapOp := by
    have hm := cmul (temp_mom (e i))
    refine ((h.toCRapOp.comp hm).op_sub (hm.comp h.toCRapOp)).congr fun f hf ↦ ?_
    ext X
    have eq : q X (e i) * f = mom (e i) * f - mom (e i) X • f := by
      ext; simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q_eq, sub_mul]
    rw [step, lower, eval, eq, h.sub (hm.rapid hf) (hf.smul _), h.csmul _ hf]
    rfl

theorem Germ.rem_germ (h : Germ J (k+1) C) (hR : ∀ᶠ X in 𝓝 C, Lift X R) :
    Germ (rem J R k) k C where
  toCRapOp := h.toCRapOp.op_sub ((cRapOp_sum (fun i _ ↦
    (h.step_germ i).toCRapOp.comp (hR.self_of_nhds.op i))).op_smul _)
  order := by
    filter_upwards [h.order, hR] with X hx hR
    apply (hx.residual hR).congr
    intro f _
    conv_rhs =>
      rw [eval, rem, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    rfl

theorem Germ.form_step (h : Germ J (k+1) C) (hR : Lift C R)
    (hf : Rapid f) (hg : Rapid g) :
    form J f g = form (rem J R k) f g +
      (↑(k+1 : ℕ) : ℂ)⁻¹ * ∑ i, form (step J i) (field R i f) g := by
  have hr (i) (_ : i ∈ Finset.univ) := (h.step_germ i).rapid ((hR.op i).rapid hf)
  have hl := cRapObs_ip2 hg
  unfold form
  rw [rem, hl.sub (h.rapid hf) ((rapid_sum hr).smul _), hl.csmul _ (rapid_sum hr),
    hl.sum hr, smul_eq_mul, sub_add_cancel]

/-! ## Reading symbols on packets -/

open Packet

variable {p : ℕ} {ξ : V 4} {L M : ℕ → ℝ} {F G : ℕ → PairFn} {a b : ℂ}

/-- Inverse scale. -/
def hbar (p m : ℕ) : ℂ := (probeScale p m : ℂ)⁻¹

omit [SchAPI] in section

theorem small (p) : Tendsto (hbar p) atTop (𝓝 0) := by
  unfold hbar
  simpa only [Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_zero] using
    (probeScale_tendsto p).inv_tendsto_atTop.ofReal

theorem glue {u v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 a))
    (he : Tendsto (fun m ↦ u m - v m) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 a) := by
  simpa only [sub_add_cancel, zero_add] using he.add hv

theorem temp_one : HasTemperateGrowth (1 : PairFn) := .const 1

end

variable [PacketAPI]

theorem Germ.read_zero (h : Germ J 0 C)
    (hL : Scale p C ξ L) (hM : Scale p C ξ M)
    (hF : Raw p C ξ L F a) (hG : Raw p C ξ M G b) :
    Tendsto (fun m ↦ form J (F m) (G m)) atTop
      (𝓝 (J z C / z C * a * conj b)) := by
  let U := {X | RegPair X ∧ Order 0 X (eval J X)}
  have hu : U ∈ 𝓝 C := inter_mem (openDense_regPair.isOpen.mem_nhds hL.reg) h.order
  obtain ⟨χ,hχ,he⟩ := complex_cutoff hu
  have hl := hF.localize hG hL hM temp_one (.refl ..)
    (rtest hχ).hasTemperateGrowth he h.toRapOp
  simp only [one_mul] at hl
  refine glue ?_ hl
  let w : PairFn := χ * fun X ↦ conj (J z X / z X)
  have hw : Rapid w := rtest (hχ.mul_right fun X hx ↦
    Complex.conjCLE.contDiff.contDiffAt.comp X
      (cdDiv (h.rapid rapid_z).smooth.contDiffAt rapid_z.smooth.contDiffAt (z_ne hx.1)))
  have hm := hF.ip_lim (hG.mul hw.hasTemperateGrowth) hL hM
  have eq : conj (w C * b) * a = J z C / z C * a * conj b := by
    simp only [w, Pi.mul_apply, he.self_of_nhds, Pi.one_apply, one_mul, map_mul,
      starRingEnd_self_apply]
    ring
  rw [← eq]
  apply hm.congr'
  filter_upwards [hF.rapid] with m hf
  unfold form ip2
  congr 1
  ext X
  simp only [w, Pi.mul_apply, map_mul, starRingEnd_self_apply]
  by_cases hx : X ∈ U
  · have hx' := hx.2.eval hx.1 hf
    unfold eval at hx'
    rw [hx']
    ring
  · simp only [(hχ.eventually_out hx).self_of_nhds, Pi.zero_apply, map_zero, zero_mul]

omit [SchAPI] in
theorem field_packet (h : Lift C R) (hp : 2 ≤ p) (hξ : ξ = act (symM v) C.1)
    (hF : Raw p C ξ L F a) (i) :
    Raw p C ξ L (fun m ↦ hbar p m • field R i (F m)) (Complex.I * ↑(v i) * a) := by
  subst ξ
  have hd := hF.diff hp (h.temp i)
  rw [h.phase_pair] at hd
  apply hd.congr
  exact .of_forall fun m ↦ funext fun X ↦ by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    rfl

theorem Germ.read (h : Germ J k C)
    (hL : Scale p C ξ L) (hM : Scale p C ξ M) (hξ : ξ = act (symM v) C.1)
    (hF : Raw p C ξ L F a) (hG : Raw p C ξ M G b) :
    Tendsto (fun m ↦ hbar p m ^ k * form J (F m) (G m)) atTop
      (𝓝 (symbol k C (eval J C) v * a * conj b)) := by
  induction k generalizing J F a with
  | zero =>
    simp only [symbol_zero, pow_zero, one_mul]
    exact h.read_zero hL hM hF hG
  | succ k ih =>
    obtain ⟨R,hR⟩ := exists_lift_fields hL.reg
    have hr := hR.self_of_nhds
    let c := (↑(k+1 : ℕ) : ℂ)⁻¹
    have h₁ := (small p).mul (ih (h.rem_germ hR) hF)
    have h₂ := (tendsto_finsetSum Finset.univ (fun i _ ↦
      ih (h.step_germ i) (field_packet hr hL.hp hξ hF i))).const_mul c
    have hm := h₁.add h₂
    have eq : symbol (k+1) C (eval J C) v * a * conj b =
        c * ∑ i, symbol k C (eval (step J i) C) v * (Complex.I * ↑(v i) * a) * conj b := by
      rw [h.order.self_of_nhds.symbol_step]
      simp only [mul_assoc, Finset.sum_mul]
      refine congrArg (c * ·) (Finset.sum_congr rfl (fun i _ ↦ ?_))
      rw [show eval (step J i) C = lower C (eval J C) i from rfl]
      ring
    rw [zero_mul, zero_add, ← eq] at hm
    apply hm.congr'
    filter_upwards [hF.rapid, hG.rapid] with m hf hg
    rw [h.form_step hr hf hg, mul_add, pow_succ', mul_assoc]
    congr 1
    rw [mul_left_comm (_ * _ ^ k), Finset.mul_sum _ _ (_ * _ ^ k)]
    refine congrArg (c * ·) (Finset.sum_congr rfl (fun i _ ↦ ?_))
    rw [((h.step_germ i).form_left hg).csmul _ ((hr.op i).rapid hf), smul_eq_mul]
    ring

theorem FW.read (h : FW J) (ho : All J k) {s : Signs}
    (hL : Scale p C ξ L) (hM : Scale p (flips s C) (mirror s.1 ξ) M)
    (hξ : ξ = act (symM v) C.1)
    (hF : Raw p C ξ L F 1)
    (hG : Raw p (flips s C) (mirror s.1 ξ) M G 1) :
    Tendsto (fun m ↦ hbar p m ^ k * form J (F m) (G m)) atTop
      (𝓝 (principal J k s C v)) := by
  obtain ⟨χ,hχ⟩ := exists_cut hL.reg
  have hc := hχ.self_of_nhds
  have h₁ := hM.flip s
  have h₂ := hG.flip s
  rw [flips_flips, mirror_mirror] at h₁ h₂
  have ht := (h.localized_germ ho hL.reg s hχ).read hL h₁ hξ hF h₂
  have e : principal J k s C v = symbol k C (eval (localized J s χ) C) v :=
    symbol_congr (fun _ hf ↦ h.branch_eq hL.reg hc hf) _
  rw [map_one, mul_one, mul_one, ← e] at ht
  refine glue ht ?_
  have hl := hF.localize hG hL hM hc.rapid.hasTemperateGrowth (hc.near rfl)
    temp_one (.refl ..) h.toRapOp
  have ha := ((small p).pow k).mul hl
  rw [mul_zero] at ha
  refine ha.congr fun m ↦ ?_
  rw [mul_sub, one_mul]
  congr 2
  exact ((ortho_flips s).ip2_comp (G m) (J (χ * F m))).symm

omit [SchAPI] [PacketAPI] in
theorem probeEval_eq (J C ξ s p m) :
    probeEval (quartic J) C ξ s p m =
      form J (probe C ξ p m) (probe (flips s C) (mirror s.1 ξ) p m) := rfl

omit [PacketAPI] in
theorem FW.project_form (h : FW J) (hf : Rapid f) (hg : Rapid g) :
    form J (projectCh f) (projectCh g) = form J f g := by
  rw [form, h.apply_projectCh hf, ip2_projectCh hg (h.rapid hf),
    (h.charged hf).projectCh_eq]
  rfl

theorem FW.limit [OscAPI] (h : FW J) (ho : All J k)
    (hp : 2 ≤ p) (hc : ProbeOK C ξ) (hξ : ξ = act (symM v) C.1) (s) :
    Tendsto (fun m ↦ hbar p m ^ k * probeEval (quartic J) C ξ s p m)
      atTop (𝓝 (principal J k s C v)) := by
  obtain ⟨L,F,hL,hF,h₁⟩ := (spot hp hc).probe_raw
  obtain ⟨M,G,hM,hG,h₂⟩ := ((spot hp hc).flip s).probe_raw
  apply (h.read ho hL hM hξ hF hG).congr'
  filter_upwards [h₁,h₂,hF.rapid,hG.rapid,eventually_gt_atTop 0] with m e d hf hg hm
  rw [← h.project_form hf hg, e, d, h.form_dilate (by positivity) (rapid_probe ..), probeEval_eq]

theorem FW.move (h : FW J) (ho : All J k) {w} {y} {H : Mat 2 2}
    (hc : RegPair C) (hd : RegPair (y,C.2))
    (hr : rad ξ ≠ 0) (hv : act (symM v) C.1 = ξ) (hw : act (symM w) y = ξ)
    (hs : H.IsSymm) (he : C.1 + act H ξ = y) (s) :
    principal J k s C v = principal J k s (y,C.2) w := by
  have hp : Spot 2 C ξ := ⟨le_rfl,hc,⟨_,hv⟩,hr⟩
  obtain ⟨L,F,hL,hF,_⟩ := hp.probe_raw
  have hG := hF.flip s
  have h₁ := h.read ho hL (hL.flip s) hv.symm hF hG
  have hF' := hF.shear le_rfl hs
  have hG' := hG.shear le_rfl hs
  rw [he] at hF'
  have e : ((flips s C).1 + act H (mirror s.1 ξ), (flips s C).2) =
      flips s (y,C.2) := by simp only [← he, flips, act_mirror, mirror_add]
  rw [e] at hG'
  have hL' := hL.move hd ⟨_,hw⟩
  have h₂ := h.read ho hL' (hL'.flip s) hw.symm hF' hG'
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [hF.rapid,hG.rapid] with m hf hg
  rw [h.form_shear _ hf hg]

/-! ## Shears eliminate lower symbols -/

omit [PacketAPI] in
theorem FW.drop (h : FW J) (ho : All J (k+1))
    (hz : ∀ s C v, ProbeOK C (act (symM v) C.1) → principal J (k+1) s C v = 0) :
    All J k := by
  intro s C hc
  apply (ho s hc).drop hc
  have he : IsClosed {v | principal J (k+1) s C v = 0} := isClosed_eq
    ((h.kind s hc).continuous_symbol (k+1)) continuous_const
  exact fun v ↦ closure_minimal (fun v ↦ hz s C v) he (hc.openDense_probeOK.dense v)

theorem FW.low (h : FW J) (ho : All J 1) : All J 0 := by
  apply h.drop ho
  intro s C v hp
  obtain ⟨H,hs,he⟩ := shear_neg (symM_isSymm v) hp.det_ne C.1
  have hc : RegPair (-C.1,C.2) := by
    simpa only [phases,Spin.phase_pi,Spin.phase_zero] using hp.reg.phases (π,0)
  have hw : act (symM (-v)) (-C.1) = act (symM v) C.1 := by
    rw [lin_symM.map_neg, (bil_act.right _).map_neg]
    simp only [(bil_act.left _).map_neg, neg_neg]
  have hm := h.move ho hp.reg hc hp.rad_ne rfl hw hs he s
  rw [h.half hp.reg, h.parity hp.reg] at hm
  change principal J 1 s C v = 0
  linear_combination hm / 2

theorem FW.first (h : FW J) (ho : All J 0) {y}
    (hc : RegPair C) (hd : RegPair (y,C.2)) (s v) :
    principal J 0 s C v = principal J 0 s (y,C.2) v := by
  obtain ⟨ξ,hr,H,T,U,hs,hT,hU,ht,hu,he⟩ := shear_move hc.fst hd.fst
  have hm := h.move ho hc hd hr (v := unsymM T) (w := unsymM U)
    (by rwa [symM_unsymM hT]) (by rwa [symM_unsymM hU]) hs he s
  simpa only [principal,symbol_zero] using hm

theorem FW.constant (h : FW J) (ho : All J 0)
    (hc : RegPair C) (hd : RegPair D) (s v) :
    principal J 0 s C v = principal J 0 s D v := by
  obtain ⟨x,hx,ha,hb⟩ := (openDense_rad.and ((openDense_tang (tang C.2)).and
    (openDense_tang (tang D.2)))).exists_mem
  have hc' : RegPair (x,C.2) := ⟨hx,hc.snd,ha⟩
  have hd' : RegPair (x,D.2) := ⟨hx,hd.snd,hb⟩
  rw [h.first ho hc hc', h.first ho hd hd', ← h.swap_zero hc', ← h.swap_zero hd']
  exact h.first ho (y := D.2) hc'.swap hd'.swap _ _

theorem FW.scalar (h : FW J) (ho : All J 1) :
    ∃ d : ℂ, ∀ ⦃f⦄, Rapid f → J f = d • project f := by
  have hl := h.low ho
  obtain ⟨C,hc⟩ := openDense_regPair.exists_mem
  let c := principal J 0 noFlips C 0
  refine ⟨2*c, ?_⟩
  intro f hf
  have hr := rapid_project hf
  have he := isClosed_eq (h.rapid hf).continuous (hr.smul (2*c)).continuous
  ext X
  refine closure_minimal ?_ he (openDense_regPair.dense X)
  intro D hd
  change J f D = 2 * c * project f D
  have hb (s) {Y} (hy : RegPair Y) :
      branch J s Y (project f) = principal J 0 s Y 0 * project f Y := by
    rw [principal, symbol_zero]
    exact (hl s hy).eval_charged hy hr (charged_project hf.continuous)
  rw [← h.project_in hf, h.reconstruct hd hr (exchange_project _),
    Fintype.sum_eq_single noFlips, flips_noFlips, hb _ hd,
    h.constant hl hd hc, ← mul_assoc]
  intro s hs
  have hy := (show RegPair D from hd).flips s
  rw [hb _ hy, h.kill hy _ _ hs (fun _ ↦ h.constant hl (hy.phases _) hy _ _), zero_mul]

/-! ## Calibration eliminates higher symbols -/

def runLog (p m : ℕ) : ℂ := Real.log (probeScale p m)

def normProbe (J : PairOp) (C : Pr) (ξ : V 4) (s : Signs) (p m : ℕ) : ℂ :=
  2 * probeEval (quartic J) C ξ s p m / (probeScale p m : ℂ)^2

def classicalValue (C : Pr) (ξ : V 4) (s : Signs) : ℝ :=
  if s = noFlips then Pack.Bessel.f (rx C ξ) (ry C ξ) else 0

def anomaly (C : Pr) (ξ : V 4) (s : Signs) : ℂ :=
  if s = noFlips then ((2 * ((rx C ξ)^2 + (ry C ξ)^2) : ℝ) : ℂ) else 0

structure Cal (J : PairOp) (c b : ℂ) : Prop extends FW J where
  test (C : Pr) (ξ : V 4) : ProbeOK C ξ → ∀ s, ∃ p, 2 ≤ p ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    Tendsto (fun m ↦ normProbe J C ξ s p m / runLog p m) l (𝓝 (-(b * anomaly C ξ s))) ∧
    (b = 0 → Tendsto (normProbe J C ξ s p) l (𝓝 (c * classicalValue C ξ s)))

omit [SchAPI] [PacketAPI] in section

theorem logTop (p) : Tendsto (fun m ↦ Real.log (probeScale p m)) atTop atTop :=
  Real.tendsto_log_atTop.comp (probeScale_tendsto p)

theorem slow (p) :
    Tendsto (fun m ↦ runLog p m * hbar p m) atTop (𝓝 0) := by
  simpa only [runLog, hbar, comp_apply, id_eq, Complex.ofReal_mul, Complex.ofReal_inv,
    div_eq_mul_inv,
    Complex.ofReal_zero] using
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (probeScale_tendsto p)).ofReal

theorem div_log {f : ℕ → ℂ} {l : Filter ℕ} (p) (hl : l ≤ atTop)
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun m ↦ f m / runLog p m) l (𝓝 0) := by
  simpa only [runLog, div_eq_mul_inv, Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using hf.mul ((logTop p).inv_tendsto_atTop.ofReal.mono_left hl)

theorem calibrated_lim {r : ℝ} {l} (h : ProbeLimit (quartic J) r C ξ s p l) :
    Tendsto (normProbe J C ξ s p) l (𝓝 ((r : ℂ) * classicalValue C ξ s)) := by
  unfold classicalValue normProbe
  unfold ProbeLimit at h
  split <;> rename_i e <;> simpa [e] using h

end

variable [OscAPI] {c : ℂ}

omit [PacketAPI] in section

theorem normProbe_sub {K : PairOp} (hJ : IsPairOp J) (hK : IsPairOp K)
    (b C ξ s p m) :
    normProbe (J - b • K) C ξ s p m = normProbe J C ξ s p m - b * normProbe K C ξ s p m := by
  unfold normProbe
  rw [probeEval_eq, probeEval_eq, probeEval_eq,
    form_sub hJ.toCRapOp (hK.op_smul b).toCRapOp (rapid_probe ..) (rapid_probe ..),
    form_smul]
  ring

theorem cal_of {K M L : PairOp} {r : ℝ}
    (hK : IsPairOp K) (hM : IsPairOp M) (hL : IsPairOp L)
    (hcK : IsCalibrated (quartic K) r)
    (hcM : IsCalibratedAll (quartic M) 1)
    (hcL : HasLogGrowth (quartic L))
    (hs : SameOn forwardᶜ (kernel (K - a • M - b • L)) 0) :
    Cal (K - a • M - b • L) ((r : ℂ) - a) b := by
  have hI := hK.op_sub (hM.op_smul a)
  refine ⟨⟨hI.op_sub (hL.op_smul b), hs⟩, ?_⟩
  intro C ξ hc s
  obtain ⟨p,hp,l,hn,hl,he⟩ := hcK _ _ hc s
  have he' := calibrated_lim (hcM _ _ hc s p hp)
  rw [Complex.ofReal_one, one_mul] at he'
  have ht : Tendsto (normProbe (K - a • M) C ξ s p) l
      (𝓝 (((r : ℂ) - a) * classicalValue C ξ s)) := by
    rw [sub_mul]
    exact ((calibrated_lim he).sub ((he'.mono_left hl).const_mul a)).congr
      (fun _ ↦ (normProbe_sub hK hM ..).symm)
  have ht' : Tendsto (fun m ↦ normProbe L C ξ s p m / runLog p m) l (𝓝 (anomaly C ξ s)) :=
    (hcL _ _ hc s p hp).mono_left hl
  refine ⟨p,hp,l,hn,hl,?_,?_⟩
  · rw [← zero_sub]
    exact ((div_log p hl ht).sub (ht'.const_mul b)).congr fun m ↦ by
      rw [normProbe_sub hI hL, sub_div, mul_div_assoc]
  · rintro rfl
    rw [zero_smul, sub_zero]
    exact ht

end

theorem Cal.high (h : Cal J c b) (ho : All J (k+3)) : All J (k+2) := by
  apply h.drop ho
  intro s C v hc
  obtain ⟨p,hp,l,hn,hl,he,_⟩ := h.test _ _ hc s
  have h₁ := ((h.limit ho hp hc rfl s).mono_left hl).const_mul 2
  have h₂ := (he.mul ((slow p).mono_left hl)).mul (((small p).pow k).mono_left hl)
  rw [mul_zero, zero_mul] at h₂
  suffices 2 * principal J (k+3) s C v = 0 from (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [((logTop p).mono_left hl).eventually (eventually_gt_atTop 0)] with m hm
  have hn : runLog p m ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [← mul_assoc (_ / _), div_mul_cancel₀ _ hn, normProbe, div_eq_mul_inv, ← inv_pow]
  unfold hbar
  ring

theorem FW.limit_two (h : FW J) (ho : All J 2) (hp : 2 ≤ p) {v}
    (hc : ProbeOK C (act (symM v) C.1)) (s) :
    Tendsto (normProbe J C (act (symM v) C.1) s p) atTop
      (𝓝 (2 * principal J 2 s C v)) :=
  ((h.limit ho hp hc rfl s).const_mul 2).congr fun _ ↦ by
    rw [normProbe, div_eq_mul_inv, ← inv_pow, hbar]
    ring

theorem Cal.noLog (h : Cal J c b) (ho : All J 2) : b = 0 := by
  obtain ⟨C,hc⟩ := openDense_regPair.exists_mem
  obtain ⟨v,hv⟩ := hc.openDense_probeOK.exists_mem
  obtain ⟨p,hp,l,hn,hl,he,_⟩ := h.test _ _ hv noFlips
  have e := tendsto_nhds_unique he (div_log p hl ((h.limit_two ho hp hv _).mono_left hl))
  rw [neg_eq_zero, anomaly, ite_eq_left rfl] at e
  have hx := hv.xpos
  exact (mul_eq_zero.mp e).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity))

theorem Cal.classical_eq (h : Cal J c b) (ho : All J 2) (s C v)
    (hv : ProbeOK C (act (symM v) C.1)) :
    2 * principal J 2 s C v = c * classicalValue C (act (symM v) C.1) s := by
  obtain ⟨p,hp,l,hn,hl,_,he⟩ := h.test _ _ hv s
  exact tendsto_nhds_unique ((h.limit_two ho hp hv _).mono_left hl) (he (h.noLog ho))

theorem Cal.two (h : Cal J c b) (ho : All J 2) : c = 0 ∧ b = 0 ∧ All J 1 := by
  obtain ⟨C,hc,hne⟩ := exists_no_probe_extension
  have hz : c = 0 := by
    by_contra hn
    have ht : Continuous (principal J 2 noFlips C) := (h.kind _ hc).continuous_symbol _
    refine hne ⟨fun v ↦ (2 * principal J 2 noFlips C v / c).re,
      Complex.continuous_re.comp ((continuous_const.mul ht).div_const _), ?_⟩
    intro v hv
    dsimp only
    rw [h.classical_eq ho _ _ _ hv, mul_comm c, mul_div_cancel_right₀ _ hn, classicalValue,
      ite_eq_left rfl, Complex.ofReal_re]
  refine ⟨hz, h.noLog ho, h.drop ho (fun s D v hv ↦ ?_)⟩
  have e := h.classical_eq ho s D v hv
  rw [hz, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

omit [PacketAPI] [OscAPI] in
theorem All.raise (ho : All J k) : All J (k+1) := by
  intro s C hc
  refine ⟨(ho s hc).toKind, ?_⟩
  intro f hf v
  rw [pow_succ, mul_assoc]
  exact (ho s hc).moment (rq _ _ hf) _

theorem Cal.trim (h : Cal J c b) (k : ℕ) (ho : All J (k+2)) : All J 2 := by
  induction k with
  | zero => exact ho
  | succ k ih => exact ih (h.high ho)

/-- The forward-kernel reduction. -/
public theorem forwardAPI [DistAPI] : ForwardAPI where
  conclude {K M L r a b} hK hM hL hcK hcM hcL hs := by
    have h := cal_of hK hM hL hcK hcM hcL hs
    obtain ⟨k,hk⟩ := h.finite
    obtain ⟨ha,hb,ho⟩ := h.two (h.trim k hk.raise.raise)
    obtain ⟨d,he⟩ := h.scalar ho
    have e := (sub_eq_zero.mp ha).symm
    refine ⟨e,hb,d,fun f hf ↦ ?_⟩
    have hh := he hf
    rw [e, hb, zero_smul, sub_zero, Pi.sub_apply, Pi.smul_apply] at hh
    rw [← hh, add_sub_cancel]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Forward.forwardAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Forward
