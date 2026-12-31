module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs

/-!
# Physical realization of inward operators

We transport the operators on Fourier arrays to vector spaces in physical space.
For instance, the paraproduct on E-to-F coefficients `c.phys` is built from scalar
operators entrywise. It obeys naturality (in particular, is basis independent)
and intertwines with the matrix paraproduct.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Matrix FastInstances FastInstances.Normed
open Finset

section Definitions
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {n : ℕ}

/-- Smoother on real vector-valued physical fields. -/
def Stencil.smoothPhys (st : Stencil n) (k : ℕ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  Physical.lift (st.ssmooth k)

/-- Averaged smoother. -/
def Stencil.avgSmoothPhys (st : Stencil n) (k len : ℕ) : (V n → E) →ₗ[ℝ] (V n → E) :=
  Physical.lift (st.sAvgSmooth k len)

/-- Extension on real vector-valued physical fields. -/
def Stencil.extendPhys (st : Stencil n) (O : Set (V n)) : (V n → E) →ₗ[ℝ] (V n → E) :=
  Physical.lift (st.sextend O)

def ParaCfg.sphys (c : ParaCfg n) :
    (V n → ℂ) →ₗ[ℂ] (V n → ℂ) →ₗ[ℂ] (V n → ℂ) where
  toFun a := synth ∘ₗ c.spmul a ∘ₗ analyze
  map_add' _ _ := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

/-- Paraproduct on physical fields with operator-valued coefficients. -/
def ParaCfg.phys (c : ParaCfg n) :
    (V n → E →L[ℝ] F) →ₗ[ℝ] (V n → E) →ₗ[ℝ] (V n → F) :=
  Physical.contract c.sphys

end Definitions

/-! ## Physical-space interface

Work at high spatial regularity to use function values rather than distributions.
For smoothers and extension, naturality and projection follow also from the
general `Physical.lift` API.
-/

/-- Physical-space API. For bounds like `st.bd_phys`, set the implicit
codomains `E`, `F` when needed. -/
class ParaPhysAPI : Prop where
  -- Smoothing and extension
  bd_smoothPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {s t : ℝ} (hl : n + 2 ≤ t) (hle : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (st.smoothPhys k f) (C * dyad k ^ (t - s) * A)

  bd_sub_smoothPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {s t : ℝ} (hl : n + 2 ≤ s) (hle : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (f - st.smoothPhys k f) (C * dyad k ^ (t - s) * A)

  support_smoothPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples O U) (k : ℕ) {f : V n → E}
    (hp : TPer f) (hc : Continuous f) (hz : EqOn f 0 O) :
    tsupport (st.smoothPhys k f) ⊆ Uᶜ

  tendsto_smoothPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {s : ℝ} (hs : n + 2 ≤ s)
    {f : V n → E} (hf : (torGauge (sob s)).mem f) :
    (torGauge (sob s)).Tendsto (fun k => st.smoothPhys k f) atTop f

  bd_extendPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {s : ℝ} (hs : n + 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → ∀ {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob s) (st.extendPhys O f) (C * A)

  extendPhys_zero {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {st : Stencil n} {O : Set (V n)} (h : st.Inward O)
    {f : V n → E} (hp : TPer f) (hc : Continuous f) (hz : EqOn f 0 O) :
    st.extendPhys O f = 0

  eqOn_extendPhys {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {st : Stencil n} {O : Set (V n)} (h : st.Inward O)
    {s : ℝ} (hs : n + 2 ≤ s) {f : V n → E} (hf : (torGauge (sob s)).mem f) :
    EqOn (st.extendPhys O f) f O

  extendPhys_eq {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {st : Stencil n} {O U : Set (V n)} (h : st.Samples U Oᶜ)
    {s : ℝ} (hs : n + 2 ≤ s) {f : V n → E}
    (hf : (torGauge (sob s)).mem f) (hz : EqOn f 0 U) :
    st.extendPhys O f = f

  extendPhys_intrinsic {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil n) {k : ℕ} (hk : n + 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {f : V n → E}, TPer (O.indicator f) →
      ContDiffOn ℝ k f O → ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ O, ‖f x‖ ≤ A) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ k f x‖ ≤ A) →
      let g := st.extendPhys O (O.indicator f)
      TorBall (sob (k - 1 : ℝ)) g (C * A) ∧ EqOn g f O

  extendPhys_indicator {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {st : Stencil n} {O : Set (V n)} (h : st.Inward O)
    {f : V n → E} (hp : TPer f) (hc : Continuous f) :
    st.extendPhys O (O.indicator f) = st.extendPhys O f

  -- Paraproduct
  phys_natural {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : ParaCfg n)
    {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (a : V n → E →L[ℝ] F) (a' : V n → E' →L[ℝ] F')
    (p : E →L[ℝ] E') (q : F →L[ℝ] F')
    (h : ∀ x e, q (a x e) = a' x (p e)) (f : V n → E) :
    q ∘ c.phys a f = c.phys a' (p ∘ f)

  /-- Exact intertwining with matrix para-multiplication. -/
  phys_intertwine {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : ParaCfg n)
    {I J : Type} [Fintype I] [Fintype J]
    (a : V n → E →L[ℝ] F) (M : V n → Matrix J I ℂ)
    (p : E →L[ℝ] I → ℂ) (q : F →L[ℝ] J → ℂ)
    (h : ∀ x e, q (a x e) = M x *ᵥ p e) (f : V n → E) :
    q ∘ c.phys a f = vsynth (c.pmul M (vanalyze (p ∘ f)))

  phys_const {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : ParaCfg n) (hc : c.coarse) (p : E →L[ℝ] F)
    {s : ℝ} (hs : n + 2 ≤ s) {f : V n → E} (hf : (torGauge (sob s)).mem f) :
    c.phys (fun _ => p) f = p ∘ f

  bd_phys {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (st : Stencil n) {r s : ℝ} (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B →
      TorBall (sob s) (c.phys a f) (C * c.scale ^ s * A * B)

  bd_sub_phys {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ) (hs : n + 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B →
      TorBall (sob t) (fun x => a x (f x) - c.phys a f x) (C * c.scale ^ (-σ) * A * B)

  bd_change_phys {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (st : Stencil n) {r s : ℝ} (hr : n + 3 ≤ r) (hs : n + 2 ≤ s) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ (c d : ParaCfg n), c.stencil = st → d.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B →
      TorBall (sob t) (c.phys a f - d.phys a f) (C * (c.scale + d.scale)^p * A * B)

  phys_local {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : ParaCfg n) {O U : Set (V n)}
    (h : c.stencil.Samples O U) (hU : TorOpen U)
    {r s : ℝ} (hr : n + 3 ≤ r) (hs : n + 2 ≤ s)
    {a : V n → E →L[ℝ] F} (ha : (torGauge (sob r)).mem a)
    {f : V n → E} (hf : (torGauge (sob s)).mem f)
    (hz : EqOn a 0 O ∨ EqOn f 0 O) : EqOn (c.phys a f) 0 U

namespace Stencil

export ParaPhysAPI (bd_smoothPhys bd_sub_smoothPhys tendsto_smoothPhys bd_extendPhys
  extendPhys_intrinsic bd_phys bd_sub_phys bd_change_phys)

namespace Samples

export ParaPhysAPI (support_smoothPhys extendPhys_zero eqOn_extendPhys
  extendPhys_eq extendPhys_indicator)

variable [ParaPhysAPI] {n : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {st : Stencil n} {O : Set (V n)}

theorem extendPhys_congr (h : st.Inward O)
    {f g : V n → E} (hpf : TPer f) (hcf : Continuous f)
    (hpg : TPer g) (hcg : Continuous g) (he : EqOn f g O) :
    st.extendPhys O f = st.extendPhys O g :=
  (map_sub _ f g).symm.trans (h.extendPhys_zero (hpf.sub hpg) (hcf.sub hcg) (fun x hx =>
    show f x - g x = 0 from sub_eq_zero.mpr (he hx))) |> sub_eq_zero.mp

theorem extendPhys_extendPhys (h : st.Inward O)
    {s : ℝ} (hs : n + 2 ≤ s) {f : V n → E} (hf : (torGauge (sob s)).mem f) :
    st.extendPhys O (st.extendPhys O f) = st.extendPhys O f := by
  obtain ⟨_, _, hb⟩ := st.bd_extendPhys (E := E) hs
  have he := h.eqOn_extendPhys hs hf
  obtain ⟨_, hf : TorBall _ _ _⟩ := hf
  have hg := hb h.torOpen.isOpen hf
  exact h.extendPhys_congr hg.per hg.continuous hf.per hf.continuous he

end Samples
end Stencil

namespace ParaCfg

export ParaPhysAPI (phys_natural phys_intertwine phys_const phys_local)

variable [ParaPhysAPI] {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem phys_comp_right (c : ParaCfg n)
    (a : V n → E →L[ℝ] F) (p : G →L[ℝ] E) (f : V n → G) :
    c.phys (fun x => (a x).comp p) f = c.phys a (p ∘ f) :=
  c.phys_natural _ a p (ContinuousLinearMap.id _ _) (fun _ _ => rfl) f

theorem phys_comp_left (c : ParaCfg n)
    (a : V n → E →L[ℝ] F) (q : F →L[ℝ] G) (f : V n → E) :
    c.phys (fun x => q.comp (a x)) f = q ∘ c.phys a f :=
  (c.phys_natural a _ (ContinuousLinearMap.id _ _) q (fun _ _ => rfl) f).symm

end ParaCfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
