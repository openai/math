module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Short
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Glue

/-!
# Synthesis and pricing of nonlinear layers

Assemble a physical history from solutions on overlapping open sets.
Where convenient, one can verify overlap agreement from agreement at
a single time, by providing coarse prices on the tiny overlap. No
large-time uniqueness needed; see `Evolving.local_unique`.

`Price` controls the snapshot, through stress variations;
we deduce estimates on the induced velocity and its variation.
`priceBaseDirs` gives the directions when stress is fixed.

Finally `Historic.read` obtains a full linearized history and
we verify velocity readings at a fixed stress in the first jet.
See Paper II A19.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Vortex

open Analysis.AsymptoticField Set Metric Filter Topology
open scoped FastCol

section

variable [Scale]
variable {B U : Set (𝓡 × 𝓡)} {H H' : 𝓡 × 𝓡 → AsymptoticVector3 → AsymptoticVector3} {τ τ' : 𝓡 × 𝓡 → 𝓡}
  {L L' : Vortex}
variable {p : 𝓡 × 𝓡} {s : 𝓡} {A D : ℝ}

namespace Evolving

/-! ## Locality -/

theorem mono (h : Evolving B H τ L) (ho : IsOpen U) (hs : U ⊆ B) :
    Evolving U H τ L where
  isOpen := ho
  reg := h.reg.mono (prod_mono hs Subset.rfl)
  limited := h.limited.imp fun _ a _ hp => a _ (hs hp)
  safe := h.safe.imp fun _ a => ⟨a.1, fun _ hp => a.2 _ (hs hp)⟩
  div _ hp := h.div _ (hs hp)
  ambient := h.ambient.mono (prod_mono hs Subset.rfl)
  harmonic _ hp := h.harmonic _ (hs hp)
  shader _ hp := h.shader _ (hs hp)

theorem congr (h : Evolving B H τ L)
    (hv : EqOn H H' B) (ht : EqOn τ τ' B) (hl : EqOn L L' B) :
    Evolving B H' τ' L' where
  isOpen := h.isOpen
  reg := h.reg.congr fun _ hq => congrFun (hl hq.1).symm _
  limited := h.limited.imp fun _ hb p hp => by rw [← hl hp]; exact hb p hp
  safe := h.safe.imp fun _ hr => ⟨hr.1, fun p hp => by rw [← hl hp]; exact hr.2 p hp⟩
  div p hp := by rw [← hl hp]; exact h.div p hp
  ambient := h.ambient.congr fun _ hq => congrFun (hv hq.1).symm _
  harmonic p hp := by rw [← hl hp, ← hv hp]; exact h.harmonic p hp
  shader p hp := by
    rw [← hv hp, ← ht hp]
    apply (h.shader p hp).congr
    have hc : ContinuousAt (fun s => (s, p.2)) p.1 :=
      continuousAt_id.prodMk_nhds continuousAt_const
    exact (hl.symm.eventuallyEq_of_mem (h.isOpen.mem_nhds hp)).comp_tendsto hc

theorem union (h : Evolving B H τ L) (i : Evolving U H τ L)
    (hb : OpenRep B) (hu : OpenRep U) : Evolving (B ∪ U) H τ L where
  isOpen := h.isOpen.union i.isOpen
  reg := by
    rw [union_prod]
    exact h.reg.union i.reg (hb.prod .univ) (hu.prod .univ)
  limited := by
    obtain ⟨a, ha⟩ := h.limited
    obtain ⟨b, hb⟩ := i.limited
    refine ⟨max a b, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact (ha p hp).trans (closedBall_subset_closedBall (le_max_left ..))
    · exact (hb p hp).trans (closedBall_subset_closedBall (le_max_right ..))
  safe := by
    obtain ⟨a, a0, ha⟩ := h.safe
    obtain ⟨b, b0, hb⟩ := i.safe
    refine ⟨min a b, lt_min a0 b0, fun p hp x hx => ?_⟩
    rcases hp with hp | hp
    · exact (min_le_left ..).trans (ha p hp x hx)
    · exact (min_le_right ..).trans (hb p hp x hx)
  div p hp := hp.elim (h.div p) (i.div p)
  ambient := by
    rw [union_prod]
    exact h.ambient.union i.ambient (hb.prod .univ) (hu.prod .univ)
  harmonic p hp := hp.elim (h.harmonic p) (i.harmonic p)
  shader p hp := hp.elim (h.shader p) (i.shader p)

end Evolving

/-! ## Freezing parameters -/

namespace Proof

abbrev Joint := (𝓡 × 𝓡) × AsymptoticVector3
abbrev Slice := 𝓡 × AsymptoticVector3

def freezeAt (σ : 𝓡) (z : Slice) : Joint := ((z.1, σ), z.2)

theorem restrictBase {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : Joint → Y} (hf : RegularOn f (B ×ˢ univ)) {σ} :
    RegularOn (f ∘ freezeAt σ) ({s | (s, σ) ∈ B} ×ˢ univ) :=
  hf.comp (.prod (.prod RegularOn.id.fst (.const σ)) RegularOn.id.snd)
    fun _ hz => ⟨hz.1, trivial⟩

private theorem restrictStress {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : Joint → Y} (hf : RegularOn f (B ×ˢ univ)) :
    RegularOn (fun p => f ((s, p.1), p.2)) ({σ | (s, σ) ∈ B} ×ˢ univ) :=
  hf.comp (.prod (.prod (.const s) RegularOn.id.fst) RegularOn.id.snd)
    fun _ hz => ⟨hz.1, trivial⟩

private theorem openStress (ho : IsOpen B) : IsOpen {σ | (s, σ) ∈ B} :=
  ho.preimage (continuous_const.prodMk continuous_id)

private theorem zeroDirs (ha : 0 < A) (hd : 0 ≤ D) : (0 : Joint) ∈ priceDirs A D :=
  ⟨⟨mem_closedBall_self (div_nonneg hd ha.le), mem_closedBall_self (inv_pos.mpr ha).le⟩,
    mem_closedBall_self (inv_pos.mpr ha).le⟩

end Proof

open Proof

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {C : ℝ} {x : AsymptoticVector3}
variable [ModelVectorSpace X X₀]

theorem fix_temperature {u : (𝓡 × 𝓡) × AsymptoticVector3 → X} {σ}
    (j : JetBound (priceDirs A D) u ((s, σ), x) C)
    (ha : 0 < A) (hd : 0 ≤ D) :
    JetBound (priceBaseDirs A D) (fun p => u ((p.1, σ), p.2)) (s, x) C :=
  let z := zeroDirs ha hd
  j.comp (f := freezeAt σ) <|
    .prod (.prod (positiveOrderJetBound_fst z.1.1 fun _ h => h.1) (.const σ z.1.2))
      (positiveOrderJetBound_snd z.2 fun _ h => h.2)

end

/-! ## Price and local uniqueness -/

theorem Price.price_congr (h : Price A D L p) (heq : L =ᶠ[𝓝 p] L') : Price A D L' p where
  large := h.large
  support := heq.eq_of_nhds ▸ h.support
  safe := heq.eq_of_nhds ▸ h.safe
  jet x := (h.jet x).congr <|
    (heq.symm.comp_tendsto (show ContinuousAt Prod.fst (p, x) from continuousAt_fst)).mono
      fun _ hy => congrFun hy _

private theorem Price.timeJet {σ : 𝓡} (i : Price A D L (s, σ)) (hD : 0 ≤ D) (x) :
    JetBound (closedBall 0 (D / A)) (fun t => L (t, σ) x) s A :=
  (fix_temperature (i.jet x) i.pos hD).left fun _ ht => ⟨ht, (zeroDirs i.pos hD).2⟩

namespace Evolving

theorem window (h : Evolving B H τ L) (hp : p ∈ B) (hD : 0 ≤ D) (i : Price A D L p) :
    Raw.Window A (L p) where
  large := i.large
  reg := h.reg.holdLeft hp
  support := i.support
  safe := i.safe
  div := h.div p hp
  jetNorm x := (i.jet x).right fun _ hm => ⟨(zeroDirs i.pos hD).1, hm⟩

private theorem picture (h : Evolving B H τ L) (hD : 0 ≤ D)
    (i : ∀ p ∈ B, Price A D L p) (σ) :
    Raw.Picture {t | (t, σ) ∈ B} (fun t => H (t, σ)) (fun _ => 1)
      (fun t => τ (t, σ)) A (fun t => L (t, σ)) where
  reg := restrictBase h.reg
  window t ht := window h ht hD (i (t, σ) ht)
  eqn t ht := h.shader (t, σ) ht

/-- Agreement persists on very short overlaps. -/
theorem local_unique [NearlyInternal.ColKernelTheory] (h : Evolving B H τ L) (h' : Evolving B H τ L')
    (ht : NearlyInternalOn τ B) (hp : ∀ p ∈ B, L.Price A D p) (hp' : ∀ p ∈ B, L'.Price A D p)
    {s t σ} (hs : ∀ u ∈ uIcc s t, (u, σ) ∈ B) (hst : ‖t - s‖ < D / A)
    (heq : L (s, σ) = L' (s, σ)) : L (t, σ) = L' (t, σ) := by
  have hA : 0 < A := (hp _ (hs _ left_mem_uIcc)).pos
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hA.le |>.trans ((lt_div_iff₀ hA).mp hst).le
  have ho : IsOpen {t | (t, σ) ∈ B} :=
    h.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine Raw.Proof.local_unique ho ?_ (.const 1) ?_
    (picture h hD hp σ) (picture h' hD hp' σ)
    (fun x _ hq => (hp _ hq).timeJet hD x) (fun x _ hq => (hp' _ hq).timeJet hD x)
    (fun _ hu => hs _ hu) hst heq
  · exact restrictBase h.ambient
  · exact ht.comp (.prod .id (.const σ)) fun _ hq => hq

end Evolving

/-! ## Variations -/

namespace Proof

-- Take the derivative at stress zero, now as a spacetime field.
private def axis : Joint := ((0, 1), 0)

private def var (f : Joint → AsymptoticVector3) (z : Slice) : AsymptoticVector3 :=
  dirDerivWithin univ 1 (fun σ => f ((z.1, σ), z.2)) 0

variable {f : Joint → AsymptoticVector3} {z : Slice}

private theorem var_eq (hf : RegularAt f (freezeAt 0 z)) :
    var f z = dirDerivWithin univ axis f (freezeAt 0 z) :=
  (hf.holdRight.dirDerivWithin_right _).trans (hf.dirDerivWithin_left _)

private theorem regVar (ho : IsOpen B) (hf : RegularOn f (B ×ˢ univ)) :
    RegularOn (var f) ({s | (s, 0) ∈ B} ×ˢ univ) :=
  let o := ho.prod (isOpen_univ (X := AsymptoticVector3))
  (restrictBase (hf.cds_univ o [axis])).congr
    fun _ hz => var_eq <| hf.regAt <| o.mem_nhds ⟨hz.1, trivial⟩

private theorem jetVar (hA : 0 < A) (hD : 0 ≤ D) {C}
    (hf : JetBound (priceDirs A D) f (freezeAt 0 z) C) :
    JetBound (priceBaseDirs A D) (var f) z (C * A) := by
  have cz := zeroDirs hA hD
  have hm (c : 𝓡) (hc : ‖c‖ = A⁻¹) : c • axis ∈ priceDirs A D := by
    simp only [axis, Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero, mul_one]
    exact ⟨⟨cz.1.1, mem_closedBall_zero_iff.mpr hc.le⟩, cz.2⟩
  have hc : ContinuousAt (freezeAt 0) z :=
    (continuousAt_fst.prodMk_nhds continuousAt_const).prodMk_nhds continuousAt_snd
  exact (fix_temperature (hf.dirDerivWithin_of_cost axis hA hm) hA hD).congr
    ((hc.eventually hf.reg.eventually).mono fun _ => var_eq)

end Proof

theorem Price.jet_omega1 (i : Price A D L (s, 0)) (hD : 0 ≤ D) (x) :
    JetBound (priceBaseDirs A D) (Function.uncurry L.omega1) (s, x) (A ^ 2) := by
  rw [pow_two]
  exact jetVar (z := (s, x)) i.pos hD (i.jet x).fst

namespace Evolving

open Raw.Proof

theorem reg_omega1 (h : Evolving B H τ L) :
    RegularOn (Function.uncurry L.omega1) ({s | (s, 0) ∈ B} ×ˢ univ) :=
  regVar h.isOpen h.reg.fst

/-! ## Force and induced velocity -/

theorem reg_force (h : Evolving B H τ L) :
    RegularOn (fun q => (L q.1).force q.2) (B ×ˢ univ) := by
  obtain ⟨_, hr, hs⟩ := h.safe
  exact regularOn_force h.isOpen h.reg hr hs

private theorem bounded_ω (h : Evolving B H τ L) (hp : p ∈ B) :
    BoundedSupport (L p).ω :=
  h.limited.elim fun _ w => bounded (wsupport (w p hp))

variable [NearlyInternal.ColKernelTheory]

theorem reg_b (h : Evolving B H τ L) :
    RegularOn (Function.uncurry L.b) (B ×ˢ univ) :=
  h.limited.elim fun _ w => Raw.regularOn_b h.isOpen h.reg w

theorem cdiv_b (h : Evolving B H τ L) (hp : p ∈ B) :
    cdiv univ (L.b p) = 0 :=
  NearlyInternal.cdiv_cBs (h.reg.holdLeft hp).fst (h.bounded_ω hp)

theorem ccurl_b (h : Evolving B H τ L) (hp : p ∈ B) :
    ccurl univ (L.b p) = (L p).ω :=
  let r : Regular (L p).ω := (h.reg.holdLeft hp).fst
  let s := h.bounded_ω hp
  (NearlyInternal.ccurl_cBs r s).trans (NearlyInternal.cLeray_of_cdiv_zero r s (funext (h.div p hp)))

theorem reg_b1 (h : Evolving B H τ L) :
    RegularOn (Function.uncurry L.b1) ({s | (s, 0) ∈ B} ×ˢ univ) :=
  regVar h.isOpen h.reg_b

theorem induced (h : Evolving B H τ L) (hs : (s, 0) ∈ B) :
    L.b1 s = NearlyInternal.cBs (L.omega1 s) := by
  obtain ⟨_, w⟩ := h.limited
  exact funext (NearlyInternal.cBs_op.dirDerivWithin_param
    (openStress (s := s) h.isOpen) (restrictStress h.reg.fst)
    (Raw.uniOmega fun σ hσ => w (s, σ) hσ) hs 1)

/-- Price the induced velocity via the kernel with parameters.
The coarse support bound is needed nearby too. -/
theorem jet_b (h : Evolving B H τ L) (hp : p ∈ B)
    (hi : Price A D L p)
    (hs : ∀ᶠ q in 𝓝 p, Function.support (L q) ⊆ closedBall 0 A)
    (x : AsymptoticVector3) :
    JetBound (priceDirs A D) (Function.uncurry L.b) (p, x) (A ^ 2) := by
  obtain ⟨_, w⟩ := h.limited
  simpa only [Real.rpow_one, pow_two] using!
    NearlyInternal.cBs_op.cjet_param_of_support h.isOpen h.reg.fst (Raw.uniOmega w) hp hi.pos
      (hs.mono fun _ => wsupport) (fun y => (hi.jet y).fst) x (.inl (by norm_num))

theorem jet_b1 (h : Evolving B H τ L) (hp : (s, 0) ∈ B) (hD : 0 ≤ D)
    (i : Price A D L (s, 0))
    (hs : ∀ᶠ q in 𝓝 (s, 0), Function.support (L q) ⊆ closedBall 0 A) (x) :
    JetBound (priceBaseDirs A D) (Function.uncurry L.b1) (s, x) (A ^ 3) := by
  rw [pow_succ]
  exact jetVar (z := (s, x)) i.pos hD (h.jet_b hp i hs x)

end Evolving

/-!
## Reading the linearized equation

Take the variation at fixed time of the nonlinear curl identity.
Only differentiation of already regular fields is needed. Even the
stress appears just through the force itself on the unstressed
solution. Harmonicity of the incident velocity on the layer also
holds on this variation's support, since the velocity prescribed at
each instant is the *same* for every parameter.

Finally combine value and variation of induced velocity.
See Paper II A19.
-/

open scoped Matrix
variable {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {γ : 𝓡 → 𝓡}

namespace Proof

private lemma freeze {f : Joint → AsymptoticVector3} (ho : IsOpen B) (hf : RegularOn f (B ×ˢ univ))
    {s : 𝓡} (hs : (s, 0) ∈ B) (x : AsymptoticVector3) :
    RegularAt (fun p => f ((s, p.1), p.2)) (0, x) :=
  (restrictStress hf).regAt (((openStress ho).prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)

section
variable (h : Evolving B H τ L) (hs : (s, 0) ∈ B)
include h hs

private lemma atSigma : ∀ᶠ σ in 𝓝 0, (s, σ) ∈ B :=
  (openStress h.isOpen).mem_nhds hs

lemma divδ (x : AsymptoticVector3) : cdiv univ (L.omega1 s) x = 0 := by
  have hr : RegularAt (Function.uncurry (fun σ => (L (s, σ)).ω)) (0, x) :=
    freeze h.isOpen h.reg.fst hs x
  have he : (fun σ => cdiv univ (L (s, σ)).ω x) =ᶠ[𝓝 0] fun _ => 0 :=
    (atSigma h hs).mono fun _ hi => h.div _ hi x
  exact (hr.cdat_cdiv 1).eqn.symm.trans (cds_zero_near he [1])

/-- Detection at a fixed point, by varying the stress.
Useful to get support bounds and harmonicity on the infinitesimal support. -/
lemma frequent {x : AsymptoticVector3} (hx : L.base s x ≠ 0 ∨ L.omega1 s x ≠ 0) :
    ∃ᶠ σ in 𝓝 0, (s, σ) ∈ B ∧ L (s, σ) x ≠ 0 := by
  intro hn
  have hz : ∀ᶠ σ in 𝓝 0, L (s, σ) x = 0 :=
    ((atSigma h hs).and hn).mono fun _ ht => not_ne_iff.mp fun hne => ht.2 ⟨ht.1, hne⟩
  rcases hx with hx | hx
  · exact hx hz.self_of_nhds
  · have he : (fun σ => (L (s, σ)).ω x) =ᶠ[𝓝 0] fun _ => 0 :=
      hz.mono fun _ h => congrArg Prod.fst h
    exact hx (cds_zero_near he [1])

private lemma commute (x : AsymptoticVector3) :
    dirDerivWithin univ 1 (fun t => L.omega1 t x) s =
      dirDerivWithin univ 1 (fun σ => dirDerivWithin univ 1 (fun t => (L (t, σ)).ω x) s) 0 := by
  have hr := (h.reg.fst.regAt (x := ((s, 0), x))
    ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).holdRight
  exact hr.dirDerivWithin_swap 1 1

end

/-! ## Infinitesimal dynamics -/

private def flux (L : Vortex) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (γ : 𝓡 → 𝓡) (s σ : 𝓡) (y : AsymptoticVector3) :=
  ((L (s, σ)).vel (v s) 1 y ⨯₃ (L (s, σ)).ω y) +
    (1 * (σ * γ s)) • (L (s, σ)).force y

/-- Flux in the linearized equation. -/
def fluxVar (L : Vortex) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (γ : 𝓡 → 𝓡) (s : 𝓡) (y : AsymptoticVector3) :=
  ((L.base s).vel (v s) 1 y ⨯₃ L.omega1 s y) +
    (L.b1 s y ⨯₃ (L.base s).ω y) + γ s • (L.base s).force y

abbrev Evolves (B : Set (𝓡 × 𝓡)) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (γ : 𝓡 → 𝓡) (L : Vortex) :=
  L.Evolving B (fun p => v p.1) (fun p => p.2 * γ p.1)

variable (h : Evolves B v γ L) (hs : (s, 0) ∈ B)
include h hs

lemma shaderBase : Raw.Shader (v s) 1 0 s L.base := by
  rw [← zero_mul (γ s)]
  exact h.shader _ hs

variable [NearlyInternal.ColKernelTheory]

private lemma fluxReg (x : AsymptoticVector3) : RegularAt (Function.uncurry (flux L v γ s)) (0, x) :=
  let hvel := (freeze h.isOpen h.ambient hs x).add <|
    (RegularAt.const (1 : 𝓡)).smul (freeze h.isOpen h.reg_b hs x)
  (hvel.cross (freeze h.isOpen h.reg.fst hs x)).add <|
    ((RegularAt.const 1).mul (RegularAt.id.fst.mul (.const (γ s)))).smul
      (freeze h.isOpen h.reg_force hs x)

private lemma fluxDelta :
    (fun y => dirDerivWithin univ 1 (fun σ => flux L v γ s σ y) 0) = fluxVar L v γ s := by
  funext y
  have hb : HasRegularDerivAlongAt 0 1 (fun σ => L.b (s, σ) y) (L.b1 s y) :=
    (freeze h.isOpen h.reg_b hs y).holdRight.cdat _
  have hv : HasRegularDerivAlongAt 0 1 (fun σ => (L (s, σ)).vel (v s) 1 y) (L.b1 s y) :=
    ((HasRegularDerivAlongAt.const (v s y)).add
      ((HasRegularDerivAlongAt.const (1 : 𝓡)).smul hb)).of_eq (by simp)
  have hw : HasRegularDerivAlongAt 0 1 (fun σ => (L (s, σ)).ω y) (L.omega1 s y) :=
    (freeze h.isOpen h.reg.fst hs y).holdRight.cdat _
  have hc : HasRegularDerivAlongAt 0 1 (fun σ => 1 * (σ * γ s)) (γ s) :=
    ((HasRegularDerivAlongAt.const 1).mul
      (HasRegularDerivAlongAt.id.mul (.const (γ s)))).of_eq (by simp)
  have hf : HasRegularDerivAlongAt 0 1 (fun σ => (1 * (σ * γ s)) • (L (s, σ)).force y)
      (γ s • (L (s, 0)).force y) :=
    (hc.smul ((freeze h.isOpen h.reg_force hs y).holdRight.cdat _)).of_eq (by simp)
  exact ((hv.cross hw).add hf).eqn.trans (congrArg (· + _) (add_comm ..))

lemma variation (x : AsymptoticVector3) :
    dirDerivWithin univ 1 (fun t => L.omega1 t x) s = ccurl univ (fluxVar L v γ s) x := by
  rw [commute h hs, ← fluxDelta h hs]
  refine Eq.trans ?_ ((fluxReg h hs x).cdat_ccurl 1).eqn
  exact dirDerivWithin_congr_near ((atSigma h hs).mono fun _ ht => (h.shader _ ht).vort x) _

end Proof

variable [NearlyInternal.ColKernelTheory]

/-- From a nonlinear history we can read out the variation on the
zero-stress slot. -/
theorem Historic.read
    (hh : L.Historic B (fun p => v p.1) (fun p => p.2 * γ p.1)) :
    FirstVariation {s | (s, 0) ∈ B} v γ L.base L.omega1 L.b1 :=
  let h := hh.toEvolving
  { isOpen := h.isOpen.preimage (continuous_id.prodMk continuous_const)
    reg := restrictBase h.reg
    regB := restrictBase h.reg_b
    regForce := restrictBase h.reg_force
    ambient := restrictBase h.ambient
    regδω := h.reg_omega1
    regδb := h.reg_b1
    limited := by
      obtain ⟨R, hr⟩ := h.limited
      refine ⟨R, fun _ hs x hx => ?_⟩
      obtain ⟨_, hp, hn⟩ := (frequent h hs hx).exists
      exact hr _ hp hn
    harmonic := by
      intro s hs x hx
      obtain ⟨_, hp, hn⟩ := (frequent h hs hx).exists
      exact h.harmonic _ hp x hn
    div := fun _ hs => h.div _ hs
    frame := fun _ hs => hh.frame _ hs rfl
    safe := h.safe.imp fun _ hi => ⟨hi.1, fun _ hs => hi.2 _ hs⟩
    base := fun _ hs => shaderBase h hs
    divδ := fun _ hs => divδ h hs
    induced := fun _ hs => h.induced hs
    var := fun _ hs => variation h hs }

/-! ## Combining for layer velocity -/

namespace Evolving

variable (h : Evolving B H τ L)
include h

theorem delta_laws (hs : (s, 0) ∈ B) (x) :
    cdiv univ (L.b1 s) x = 0 ∧ ccurl univ (L.b1 s) x = L.omega1 s x := by
  have g := atSigma h hs
  have r := freeze h.isOpen h.reg_b hs x
  constructor
  · exact (r.cdat_cdiv 1).eqn.symm.trans (cds_zero_near
      (g.mono fun _ hp => congrFun (h.cdiv_b hp) x) [1])
  · exact (r.cdat_ccurl 1).eqn.symm.trans
      (dirDerivWithin_congr_near (g.mono fun _ hp => congrFun (h.ccurl_b hp) x) 1)

variable [Params] [Slot.Stress]

theorem reg_combined :
    RegularOn (Function.uncurry L.combined) ({s | (s, 0) ∈ B} ×ˢ univ) :=
  (restrictBase h.reg_b).add ((RegularOn.const Slot.tau).smul h.reg_b1)

private theorem div_curl (hs : (s, 0) ∈ B) (x) :
    cdiv univ (L.combined s) x = 0 ∧
      ccurl univ (L.combined s) x = (L.base s).ω x + Slot.tau • L.omega1 s x := by
  have base : RegularAt (L.b (s, 0)) x := (h.reg_b.holdLeft hs).regAt univ_mem
  have first : RegularAt (L.b1 s) x := (h.reg_b1.holdLeft hs).regAt univ_mem
  have second := (RegularAt.const Slot.tau).smul first
  constructor
  · refine (base.cdiv_add second).trans ?_
    rw [h.cdiv_b hs, Pi.zero_apply, zero_add, cdiv_smul_post, (h.delta_laws hs x).1, smul_zero]
  · refine (base.ccurl_add second).trans ?_
    rw [h.ccurl_b hs, ccurl_smul_post, (h.delta_laws hs x).2]
    rfl

theorem div_combined (hs : (s, 0) ∈ B) (x) :
    cdiv univ (L.combined s) x = 0 :=
  (h.div_curl hs x).1

theorem curl_combined (hs : (s, 0) ∈ B) (x) :
    ccurl univ (L.combined s) x = (L.base s).ω x + Slot.tau • L.omega1 s x :=
  (h.div_curl hs x).2

end Evolving
end

end HarmonicTransfer.Vortex

end

end OAI.MathematicalPhysics.NavierStokes
