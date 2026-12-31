module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI

/-!
# Variable-energy stability for the first order systems

Proof of `VarSymAPI` from `SymAPI` (constant-energy stability) and
`GalerkinAPI` (in particular, homogeneous energy uniqueness).
This is an analytic building block; we give a proof rather than invoke
standard local theory.

## Roadmap

1. `block`: a block construction preserving symmetry.
2. `Curl.uniqueness`: propagating constraints by covariant curl.
3. `Frame`: a smooth change of frame for the state space, turning
   the energy form into a fixed one (Cholesky).
4. `Frame.lift`: enlarge the hyperbolic system by derivatives of
   the state field, *measured in this frame*. Constant energy.
5. `Frame.descend`, `Frame.ascend`: prove the systems are equivalent for
   suitably related data on a periodic strip.
6. `Fixed.solve`: pass from Sobolev stability for fixed energy
   to high regularity classical stability.
7. `Frame.solve`: use this on the enlarged system. Finally add forcing.

## Idea of the reduction

Write the system, in a parameter field p, for the unknown s:

  ∂₀ s = ∑ Aⱼ ∂ⱼ s + F.

We use a frame R applied to **first derivatives**. (Just applying R
to s wouldn't work: R itself depends on s; we don't assume our
energy metric is flat.) If the q-components stand for R ∂ₐ s, then

  q₀ = ∑ Cⱼ qⱼ + G,

with Cⱼ := R Aⱼ R⁻¹ symmetric for a *fixed* form, G := R F.
The enlarged system for (s, spatial q) consists of:

* ∂₀ s = R⁻¹ q₀
* The equation for ∂₀ qᵢ obtained from ∂ᵢ q₀, correcting by the
  (expected) curl of q to express ∂₀ qᵢ through ∂ᵢ q₀ and to trade ∂ᵢ qⱼ
  for ∂ⱼ qᵢ. Here, crucially, **pretend** R ∂ₐ s = qₐ when differentiating
  Cⱼ and G and computing the curl corrections.

Thus ∂₀ qᵢ = ∑ Cⱼ ∂ⱼ qᵢ + lower order, as desired.

This computation of course works on lifted solutions of the original
system. Conversely we need to propagate vanishing of the defect
fₐ := R ∂ₐ s - qₐ for solutions of this enlarged system.

We have f₀ = 0 by the first equation. We'll see the second equation is

  K₀ᵢ = -∑ Cⱼ Kᵢⱼ

where K is a **covariant** (negative) curl of f. See below for how
to set up the connection. Thus ∂₀ f is controlled by f and spatial K.
And the cyclic curl identity (up to lower order terms in f, K) gives

  ∂₀ Kᵢⱼ ≈ ∂ᵢ K₀ⱼ - ∂ⱼ K₀ᵢ ≈ ∑ Cₖ ∂ₖ Kᵢⱼ.

Hence we have a symmetric system propagating vanishing of f and
spatial K. No need for flatness, as curvature only contributes to
the lower order terms.

In this discussion i,j,k denote spatial indices, a,b spacetime indices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSym

set_option autoImplicit false
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff
open ContinuousLinearMap
open scoped FastInstances FastInstances.Normed

open SmoothBranching.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Also prioritize getting topology from the normed structure, e.g. on matrices.

@[reducible] local instance (priority := 1011) normedTopo (E : Type)
    [NormedAddCommGroup E] : TopologicalSpace E := by infer_instance

/-! ## Block systems -/

def toCLM [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) : E →L[ℝ] F :=
  A.toContinuousLinearMap

variable (E) in
abbrev Form := E →L[ℝ] E →L[ℝ] ℝ

def prodEnergy (B : Form E) (B' : Form F) :
    Form (E × F) :=
  B.bilinearComp (fst ..) (fst ..) + B'.bilinearComp (snd ..) (snd ..)

lemma prodEnergy_apply (B : Form E) (B' : Form F)
    (v w : E × F) : prodEnergy B B' v w = B v.1 w.1 + B' v.2 w.2 := rfl

lemma isEnergy_prod {B : Form E} {B' : Form F}
    (h : IsEnergy B) (h' : IsEnergy B') : IsEnergy (prodEnergy B B') := by
  simp only [IsEnergy, prodEnergy_apply]
  refine ⟨fun v w => congrArg₂ _ (h.1 _ _) (h'.1 _ _), fun v hv => ?_⟩
  by_cases hv₁ : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (h.nonneg _) (h'.2 _ fun h₂ => hv (Prod.ext hv₁ h₂))
  · exact add_pos_of_pos_of_nonneg (h.2 _ hv₁) (h'.nonneg _)

section
variable [FiniteDimensional ℝ E]
variable (F) (ι : Type) [Fintype ι]

def block : (E →L[ℝ] E) →L[ℝ] (F × (ι → E)) →L[ℝ] (F × (ι → E)) :=
  toCLM {
    toFun := fun C => ContinuousLinearMap.prod 0 <| ContinuousLinearMap.pi fun i =>
      C.comp <| (proj i).comp (snd ..)
    map_add' := by
      intros
      exact ContinuousLinearMap.ext fun _ => Prod.ext (add_zero (0 : F)).symm rfl
    map_smul' := by
      intro r _
      exact ContinuousLinearMap.ext fun _ => Prod.ext (smul_zero r : r • (0 : F) = 0).symm rfl }

lemma block_apply (C : E →L[ℝ] E) (v : F × (ι → E)) :
    block F ι C v = (0, fun i => C (v.2 i)) := rfl

lemma isSym_block {B : Form E} {B' : Form F}
    {C : E →L[ℝ] E} (h : IsSym B C) :
    IsSym (prodEnergy B' (piEnergy ι B)) (block F ι C) := by
  intro v w
  simp only [prodEnergy_apply, piEnergy_apply, block_apply, map_zero, zero_apply, zero_add]
  exact Finset.sum_congr rfl fun _ _ => h _ _

end

/-! ## Covariant curl -/

namespace Curl

variable (f : Fin 4 → V 4 → E) (Γ : Fin 4 → V 4 → E →L[ℝ] E)

/-- Negative covariant curl. -/
def K (a b : Fin 4) (y : V 4) :=
  (pd b (f a) y + Γ b y (f a y)) - (pd a (f b) y + Γ a y (f b y))

lemma clm_est {X : Type} [Norm X] {w : V 4 → X} {g : V 4 → E} {G : V 4 → E →L[ℝ] E} {y : V 4}
    (hG : ContinuousAt G y) (hg : g =O[𝓝 y] w) : (fun z => G z (g z)) =O[𝓝 y] w := by
  refine IsBigO.trans ?_ hg
  rw [isBigO_iff]
  obtain ⟨r, hr⟩ := exists_gt ‖G y‖
  refine ⟨r, ?_⟩
  filter_upwards [hG.norm.eventually (gt_mem_nhds hr)] with z hz
  exact ((G z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))

variable {f Γ}

lemma kDiff {y : V 4} (hf : ∀ a, ContDiffAt ℝ 2 (f a) y)
    (hΓ : ∀ a, ContDiffAt ℝ 1 (Γ a) y) (a b : Fin 4) : ContDiffAt ℝ 1 (K f Γ a b) y := by
  have h i j := ((hf i).pd (m := 1) j le_rfl).add
    ((hΓ j).clm_apply ((hf i).of_le (by decide)))
  exact (h a b).sub (h b a)

lemma pd_K {y : V 4} (hf : ∀ a, ContDiffAt ℝ 2 (f a) y)
    (hΓ : ∀ a, ContDiffAt ℝ 1 (Γ a) y) (a b c : Fin 4) :
    pd a (K f Γ b c) y =
      (pd a (pd c (f b)) y + (pd a (Γ c) y (f b y) + Γ c y (pd a (f b) y))) -
      (pd a (pd b (f c)) y + (pd a (Γ b) y (f c y) + Γ b y (pd a (f c) y))) := by
  have h i := (hf i).differentiableAt (by decide)
  have h' i := (hΓ i).differentiableAt one_ne_zero
  have u i j := ((hf i).pd (m := 1) j le_rfl).differentiableAt one_ne_zero
  have v i j := (h' j).clm_apply (h i)
  unfold K
  rw [pd_fun_sub ((u b c).fun_add (v b c)) ((u c b).fun_add (v c b)),
      pd_fun_add (u b c) (v b c), pd_fun_add (u c b) (v c b),
      pd_clm_apply (h' c) (h b), pd_clm_apply (h' b) (h c)]

/-- The cyclic sum of derivatives of K is lower order in (f,K). -/
lemma cyclic {X : Type} [Norm X] {w : V 4 → X} {y : V 4}
    (hr : ∀ᶠ z in 𝓝 y, (∀ a, ContDiffAt ℝ 2 (f a) z) ∧ ∀ a, ContDiffAt ℝ 1 (Γ a) z)
    (hf : ∀ a, f a =O[𝓝 y] w) {a b c : Fin 4}
    (hab : K f Γ a b =O[𝓝 y] w) (hac : K f Γ a c =O[𝓝 y] w)
    (hbc : K f Γ b c =O[𝓝 y] w) :
    (fun z => pd a (K f Γ b c) z - pd b (K f Γ a c) z + pd c (K f Γ a b) z)
      =O[𝓝 y] w := by
  have r := hr.self_of_nhds.2
  have v i := (r i).continuousAt
  have plain {i j} (h : K f Γ i j =O[𝓝 y] w) :
      (fun z => pd i (f j) z - pd j (f i) z) =O[𝓝 y] w := by
    refine (((clm_est (v j) (hf i)).sub (clm_est (v i) (hf j))).sub h).congr' ?_ .rfl
    exact Eventually.of_forall fun z => by dsimp [K]; abel
  have err i j k := clm_est ((r k).pd (m := 0) i (by simp)).continuousAt (hf j)
  have low i j k := (err i j k).sub (err i k j)
  have h₁ := ((low a b c).sub (low b a c)).add (low c a b)
  have h₂ := ((clm_est (v c) (plain hab)).sub (clm_est (v b) (plain hac))).add
    (clm_est (v a) (plain hbc))
  refine (h₁.add h₂).congr' ?_ .rfl
  filter_upwards [hr] with z hz
  simp only [map_sub, pd_K hz.1 hz.2]
  rw [pd_comm (hz.1 b) a c, pd_comm (hz.1 c) a b, pd_comm (hz.1 a) b c]
  abel

variable {C : Fin 3 → V 4 → E →L[ℝ] E}

/-- Under the mixed-curl equation, compute symmetric principal part for spatial curl. -/
lemma residual {X : Type} [Norm X] {w : V 4 → X} {y : V 4}
    (hr : ∀ᶠ z in 𝓝 y, (∀ a, ContDiffAt ℝ 2 (f a) z) ∧ ∀ a, ContDiffAt ℝ 1 (Γ a) z)
    (hc : ∀ᶠ z in 𝓝 y, ∀ k, ContDiffAt ℝ 1 (C k) z)
    (he : ∀ᶠ z in 𝓝 y, ∀ i : Fin 3, K f Γ 0 i.succ z =
      -∑ k, C k z (K f Γ i.succ k.succ z))
    (hf : ∀ a, f a =O[𝓝 y] w) (hK : ∀ i j : Fin 3, K f Γ i.succ j.succ =O[𝓝 y] w)
    (h0 : ∀ i : Fin 3, K f Γ 0 i.succ =O[𝓝 y] w) (i j : Fin 3) :
    (fun z => pd 0 (K f Γ i.succ j.succ) z -
      ∑ k, C k z (pd k.succ (K f Γ i.succ j.succ) z)) =O[𝓝 y] w := by
  have dk i j : (fun z => pd (Fin.succ i) (K f Γ 0 (Fin.succ j)) z +
      ∑ k, C k z (pd i.succ (K f Γ j.succ k.succ) z)) =O[𝓝 y] w := by
    have h k := clm_est
      ((hc.self_of_nhds k).pd (m := 0) i.succ (by simp)).continuousAt (hK j k)
    refine (IsBigO.fun_sum (s := Finset.univ) fun k _ => h k).neg_left.congr' ?_ .rfl
    filter_upwards [hr, hc, eventually_eventually_nhds.mpr he] with z hz hz' hz''
    have e : K f Γ 0 j.succ =ᶠ[𝓝 z] _ := hz''.mono fun _ h => h j
    have d k := (hz' k).differentiableAt one_ne_zero
    have v k := (kDiff hz.1 hz.2 j.succ (Fin.succ k)).differentiableAt one_ne_zero
    dsimp
    rw [e.pd_eq, pd_fun_neg, pd_fun_sum (fun k _ => (d k).clm_apply (v k))]
    simp only [pd_clm_apply (d _) (v _), Finset.sum_add_distrib]
    abel
  have h₁ := cyclic hr hf (h0 i) (h0 j) (hK i j)
  have h₂ := IsBigO.fun_sum (s := Finset.univ) fun k _ =>
    clm_est (hc.self_of_nhds k).continuousAt (cyclic hr hf (hK i j) (hK i k) (hK j k))
  refine ((h₁.add ((dk i j).sub (dk j i))).sub h₂).congr' ?_ .rfl
  exact Eventually.of_forall fun z => by
    simp only [map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

variable (f Γ) in
def pair (y : V 4) : (Fin 4 → E) × (Fin 3 × Fin 3 → E) :=
  (fun a => f a y, fun ij => K f Γ ij.1.succ ij.2.succ y)

variable [FiniteDimensional ℝ E]

lemma pair_est {y : V 4}
    (hr : ∀ᶠ z in 𝓝 y, (∀ a, ContDiffAt ℝ 2 (f a) z) ∧ ∀ a, ContDiffAt ℝ 1 (Γ a) z)
    (hc : ∀ᶠ z in 𝓝 y, ∀ k, ContDiffAt ℝ 1 (C k) z) (hf0 : f 0 =ᶠ[𝓝 y] 0)
    (he : ∀ᶠ z in 𝓝 y, ∀ i : Fin 3, K f Γ 0 i.succ z =
      -∑ k, C k z (K f Γ i.succ k.succ z)) :
    (fun z => pd 0 (pair f Γ) z -
      ∑ k, block (Fin 4 → E) (Fin 3 × Fin 3) (C k z) (pd k.succ (pair f Γ) z))
      =O[𝓝 y] pair f Γ := by
  obtain ⟨hf, hk⟩ := isBigO_prod_left.mp (isBigO_refl (pair f Γ) (𝓝 y))
  replace hf := isBigO_pi.mp hf
  have hK (i j : Fin 3) : K f Γ i.succ j.succ =O[𝓝 y] pair f Γ := isBigO_pi.mp hk (i, j)
  have h0 (i : Fin 3) : K f Γ 0 i.succ =O[𝓝 y] pair f Γ :=
    (IsBigO.fun_sum (s := Finset.univ) fun k _ =>
      clm_est (hc.self_of_nhds k).continuousAt (hK i k)).neg_left.congr'
        (he.mono fun _ h => (h i).symm) .rfl
  have p (a : Fin 4) : pd a (f 0) =ᶠ[𝓝 y] 0 :=
    (hf0.pd ..).mono fun _ h => h.trans pd_zero
  have d (a : Fin 4) : pd 0 (f a) =O[𝓝 y] pair f Γ := by
    cases a using Fin.cases with
    | zero =>
      exact (isBigO_zero _ _).congr' (p 0).symm .rfl
    | succ i =>
      have h := clm_est (hr.self_of_nhds.2 0).continuousAt (hf i.succ)
      refine ((h0 i).add h).neg_left.congr' ?_ .rfl
      filter_upwards [hf0, p i.succ] with z h h'
      simp [K, h, h']
  have d₁ : (fun z a => pd 0 (f a) z) =O[𝓝 y] pair f Γ := isBigO_pi.mpr d
  have d₂ := residual hr hc he hf hK h0
  let g (i : Fin 3 × Fin 3) := K f Γ i.1.succ i.2.succ
  have d₃ : (fun z i => pd 0 (g i) z - ∑ k, C k z (pd k.succ (g i) z)) =O[𝓝 y] pair f Γ :=
    isBigO_pi.mpr fun i => d₂ i.1 i.2
  refine (d₁.prod_left d₃).congr' ?_ .rfl
  filter_upwards [hr] with z hz
  have ef a := (hz.1 a).differentiableAt (by decide)
  have eg i : DifferentiableAt ℝ (g i) z := (kDiff hz.1 hz.2 _ _).differentiableAt one_ne_zero
  have e a : pd a (pair f Γ) z = (fun b => pd a (f b) z, fun i => pd a (g i) z) :=
    (pd_prodMk (differentiableAt_pi.mpr ef) (differentiableAt_pi.mpr eg)).trans
      (congrArg₂ _ (pd_pi ef) (pd_pi eg))
  simp only [block_apply, e]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {a b τ : ℝ}

/-- Let f be a spatial one-form (extended by zero in the time direction).
Suppose its mixed curl is controlled by its spatial curl, with symmetric coefficients C,
as below. Then if f vanishes initially, it must vanish on the development.

Proof: Differentiating the mixed curl equation and using the cyclic identity
gives a first-order symmetric system for (f, spatial curl f). -/
theorem uniqueness [GalerkinAPI]
    (hτ : τ ∈ Ioo a b) {B : Form E} (hB : IsEnergy B)
    (hf : ∀ y ∈ slab (Ioo a b), ∀ i, ContDiffAt ℝ 2 (f i) y)
    (hΓ : ∀ y ∈ slab (Ioo a b), ∀ i, ContDiffAt ℝ 1 (Γ i) y)
    (hc : ∀ y ∈ slab (Ioo a b), ∀ i, ContDiffAt ℝ 1 (C i) y)
    (pf : ∀ i, PerOn (Ioo a b) (f i))
    (pΓ : ∀ i, PerOn (Ioo a b) (Γ i))
    (pc : ∀ i, PerOn (Ioo a b) (C i))
    (hs : ∀ y ∈ slab (Ioo a b), ∀ i, IsSym B (C i y))
    (hf0 : ∀ y ∈ slab (Ioo a b), f 0 y = 0)
    (he : ∀ y ∈ slab (Ioo a b), ∀ i : Fin 3, K f Γ 0 i.succ y = -∑ k, C k y (K f Γ i.succ k.succ y))
    (hd : ∀ i, slice (f i) τ = 0) :
    ∀ y ∈ slab (Ioo a b), ∀ i, f i y = 0 := by
  suffices h : EqOn (pair f Γ) 0 (slab (Ioo a b)) from
    fun y hy i => congrArg (fun v : (Fin 4 → E) × (Fin 3 × Fin 3 → E) => v.1 i) (h hy)
  refine GalerkinAPI.zero_of_energy hτ _ (isEnergy_prod (hB.pi _) (hB.pi _))
    (fun i y => block (Fin 4 → E) (Fin 3 × Fin 3) (C i y)) (pair f Γ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i y hy
    exact ((block (E := E) (Fin 4 → E) (Fin 3 × Fin 3)).contDiff.contDiffAt.comp y
      (hc _ hy i)).contDiffWithinAt
  · intro y hy
    exact ((contDiffAt_pi.mpr fun i => (hf _ hy i).of_le (by decide)).prodMk
      (contDiffAt_pi.mpr fun ij : Fin 3 × Fin 3 =>
        kDiff (hf _ hy) (hΓ _ hy) ij.1.succ ij.2.succ)).contDiffWithinAt
  · exact fun t ht i => (pc i).comp (block _ _) t ht
  · have p i j := ((pf i).pd isOpen_Ioo j).add ((pΓ j).comp₂ (pf i) (fun A v => A v))
    have pk i j : PerOn (Ioo a b) (K f Γ i j) := (p i j).sub (p j i)
    exact (PerOn.pi pf).prodMk (PerOn.pi fun ij => pk ij.1.succ ij.2.succ)
  · exact fun y hy i => isSym_block _ _ (hs y hy i)
  · intro y hy
    have hyn : ∀ᶠ z in 𝓝 y, z ∈ slab (Ioo a b) := (isOpen_slab isOpen_Ioo).eventually_mem hy
    exact isBigO_iff.mp <| pair_est (hyn.mono fun z hz => ⟨hf z hz, hΓ z hz⟩)
      (hyn.mono hc) (hyn.mono hf0) (hyn.mono he)
  · funext x
    have e i : f i (tx τ x) = 0 := congrFun (hd i) x
    have ep (i : Fin 3) j : pd i.succ (f j) (tx τ x) = 0 := by
      have hf' := (hf _ ((tx_mem_slab τ x).mpr hτ) j).differentiableAt (by decide)
      rw [← pd_tx_right hf']
      change pd i (slice (f j) τ) x = 0
      rw [hd, pd_zero]
    refine Prod.ext (funext e) (funext fun ij => ?_)
    change K f Γ ij.1.succ ij.2.succ (tx τ x) = 0
    simp [K, e, ep]

end Curl

/-! ## Energy frames -/

set_option genSizeOf false in
set_option genInjectivity false in
structure Frame (S : VarSymSystem F E) where
  B : Form E
  energy : IsEnergy B
  R : F × E → E →L[ℝ] E
  L : F × E → E →L[ℝ] E
  cdR : ∀ z ∈ S.dom, ContDiffAt ℝ ∞ R z
  cdL : ∀ z ∈ S.dom, ContDiffAt ℝ ∞ L z
  LR : ∀ {z}, z ∈ S.dom → ∀ v, L z (R z v) = v
  RL : ∀ {z}, z ∈ S.dom → ∀ v, R z (L z v) = v
  iso : ∀ {z}, z ∈ S.dom → ∀ v w, B (R z v) (R z w) = S.B z v w

namespace Frame
open Matrix
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

variable [FiniteDimensional ℝ E] {n : ℕ} (e : E ≃L[ℝ] (Fin n → ℝ))

def gram : Form E →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  toCLM {
    toFun := fun B => of fun i j =>
      B (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma gram_eq (B : Form E) (x y : Fin n → ℝ) :
    x ⬝ᵥ gram e B *ᵥ y = B (e.symm x) (e.symm y) := by
  have h (x : Fin n → ℝ) : e.symm x = ∑ i, x i • e.symm (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  rw [h x, map_sum, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, _root_.smul_apply, smul_eq_mul, h y, map_sum]
  congr 1
  change ∑ j, gram e B i j * y j = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma gram_pos {B : Form E} (h : IsEnergy B) : (gram e B).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    rw [conjTranspose_apply, star_trivial]
    exact h.1 _ _
  · intro x hx
    rw [star_trivial, gram_eq]
    exact h.2 _ ((map_ne_zero_iff _ e.symm.injective).mpr hx)

def act : Matrix (Fin n) (Fin n) ℝ →L[ℝ] E →L[ℝ] E :=
  toCLM {
    toFun := fun A => e.symm.toContinuousLinearMap.comp <|
      (toCLM A.mulVecLin).comp e.toContinuousLinearMap
    map_add' := fun A B => ContinuousLinearMap.ext fun v => by
      change e.symm ((A + B) *ᵥ e v) = _
      rw [add_mulVec, map_add]
      rfl
    map_smul' := fun r A => ContinuousLinearMap.ext fun v => by
      change e.symm ((r • A) *ᵥ e v) = _
      rw [smul_mulVec, map_smul]
      rfl }

include e in
lemma existence_aux (S : VarSymSystem F E) : Nonempty (Frame S) := by
  let b : Form ℝ := smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hb : IsEnergy b := ⟨fun v w => mul_comm v w, fun v h => mul_self_pos.2 h⟩
  let B := (piEnergy (Fin n) b).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  have hB : IsEnergy B := (hb.pi _).comp e.injective
  let R z := act e (cholesky (gram e (S.B z)))
  have hr z (hz : z ∈ S.dom) : ContDiffAt ℝ ∞ R z := by
    have h := S.smooth_B.contDiffAt (S.open_dom.mem_nhds hz)
    have j := (gram e).contDiff.contDiffAt.comp z h
    have k := (contDiffAt_cholesky (gram_pos e (S.energy z hz))).comp z j
    exact (act e).contDiff.contDiffAt.comp z k
  have eq z (hz : z ∈ S.dom) (v w : E) : B (R z v) (R z w) = S.B z v w := by
    change piEnergy (Fin n) b (e (R z v)) (e (R z w)) = _
    rw [piEnergy_apply]
    change e (e.symm (cholesky (gram e (S.B z)) *ᵥ e v)) ⬝ᵥ
      e (e.symm (cholesky (gram e (S.B z)) *ᵥ e w)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, ← vecMul_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, cholesky_spec (gram_pos e (S.energy z hz)), gram_eq,
      e.symm_apply_apply, e.symm_apply_apply]
  have inv z (hz : z ∈ S.dom) : ∃ r : E ≃L[ℝ] E, R z = r := by
    have hi : Function.Injective (R z).toLinearMap := by
      refine (injective_iff_map_eq_zero (R z)).mpr fun v hv => ?_
      by_contra h
      have h' := (S.energy z hz).2 v h
      rw [← eq z hz, hv, map_zero] at h'
      exact lt_irrefl _ h'
    exact ⟨(LinearEquiv.ofBijective _ ⟨hi,
      LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩
  refine ⟨B, hB, R, inverse ∘ R, hr, ?_, ?_, ?_, fun {z} => eq z⟩
  · intro z hz
    obtain ⟨r, h⟩ := inv z hz
    refine ContDiffAt.comp z ?_ (hr z hz)
    rw [h]
    exact contDiffAt_map_inverse r
  · intro z hz v
    obtain ⟨r, h⟩ := inv z hz
    simp [h]
  · intro z hz v
    obtain ⟨r, h⟩ := inv z hz
    simp [h]

lemma existence (S : VarSymSystem F E) : Nonempty (Frame S) :=
  existence_aux (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv S

end Frame

/-! ## The prolonged, framed system -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {S : VarSymSystem P E} (e : Frame S)

local notation "V₀" => (P × E)
local notation "W" => (E × (Fin 3 → E))
local notation "P'" => (P × (Fin 4 → P))
local notation "V'" => (P' × W)

namespace Frame

def z (w : V') : V₀ := (w.1.1, w.2.1)

def C (i : Fin 3) (v : V₀) : E →L[ℝ] E := (e.R v).comp ((S.A i v).comp (e.L v))

def G (v : V₀) : E := e.R v (S.F v)

/-- Spatial q is part of the enlarged state. Eliminate temporal q by
the original system. All are first derivatives in the frame,
i.e. are supposed to equal R applied to the derivative of u. -/
def q (a : Fin 4) (w : V') : E :=
  Fin.cases ((∑ i, e.C i (z w) (w.2.2 i)) + e.G (z w)) w.2.2 a

/-- z-derivative of the expression for temporal q (holding spatial q fixed). -/
def D (w : V') : V₀ →L[ℝ] E :=
  (∑ i : Fin 3, (fderiv ℝ (e.C i) (z w)).flip (w.2.2 i)) + fderiv ℝ e.G (z w)

def H (a : Fin 4) (w : V') : E := e.L (z w) (e.q a w)

def Z (a : Fin 4) (w : V') : V₀ := (w.1.2 a, e.H a w)

/-- Expected antisymmetric derivative of q (as a function of enlarged state). -/
def T (a b : Fin 4) (w : V') : E :=
  fderiv ℝ e.R (z w) (e.Z a w) (e.H b w) - fderiv ℝ e.R (z w) (e.Z b w) (e.H a w)

def source (w : V') : W :=
  (e.H 0 w, fun i => (∑ j, e.C j (z w) (e.T i.succ j.succ w)) +
    e.D w (e.Z i.succ w) + e.T 0 i.succ w)

lemma sym_C (i : Fin 3) {v} (h : v ∈ S.dom) : IsSym e.B (e.C i v) := by
  intro x y
  obtain ⟨v₁, rfl⟩ : ∃ v₁, e.R v v₁ = x := ⟨_, e.RL h _⟩
  obtain ⟨v₂, rfl⟩ : ∃ v₂, e.R v v₂ = y := ⟨_, e.RL h _⟩
  simp only [C, comp_apply, e.LR h, e.iso h]
  exact S.sym i v h _ _

lemma cd_C (i : Fin 3) {v} (h : v ∈ S.dom) : ContDiffAt ℝ ∞ (e.C i) v :=
  (e.cdR v h).clm_comp
    (((S.smooth_A i).contDiffAt (S.open_dom.mem_nhds h)).clm_comp (e.cdL v h))

lemma cd_G {v} (h : v ∈ S.dom) : ContDiffAt ℝ ∞ e.G v :=
  (e.cdR v h).clm_apply (S.smooth_F.contDiffAt (S.open_dom.mem_nhds h))

lemma cd_z {w : V'} : ContDiffAt ℝ ∞ z w :=
  contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd.fst

variable {w : (P × (Fin 4 → P)) × E × (Fin 3 → E)}

lemma cd_q' (i : Fin 3) : ContDiffAt ℝ ∞ (fun w : V' => w.2.2 i) w :=
  contDiffAt_pi.mp contDiffAt_id.snd.snd i

lemma cd_q (h : z w ∈ S.dom) (a : Fin 4) : ContDiffAt ℝ ∞ (e.q a) w := by
  cases a using Fin.cases with
  | zero =>
    exact (ContDiffAt.sum fun i _ =>
      ((e.cd_C i h).comp w cd_z).clm_apply (cd_q' i)).add ((e.cd_G h).comp w cd_z)
  | succ i => exact cd_q' i

lemma cd_flip {n : ℕ∞ω} {f : F → P →L[ℝ] E →L[ℝ] E} {x : F}
    (h : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun x => (f x).flip) x :=
  (flipₗᵢ ℝ P E E).contDiff.contDiffAt.comp x h

lemma cd_D (h : z w ∈ S.dom) : ContDiffAt ℝ ∞ e.D w := by
  have hh : ∞ + 1 ≤ ∞ := by simp
  exact (ContDiffAt.sum fun i _ =>
    (cd_flip (((e.cd_C i h).fderiv_right hh).comp w cd_z)).clm_apply (cd_q' i)).add
      (((e.cd_G h).fderiv_right hh).comp w cd_z)

lemma cd_H (h : z w ∈ S.dom) (a : Fin 4) : ContDiffAt ℝ ∞ (e.H a) w :=
  ((e.cdL _ h).comp w cd_z).clm_apply (e.cd_q h a)

lemma cd_source (h : z w ∈ S.dom) : ContDiffAt ℝ ∞ e.source w := by
  have hZ a : ContDiffAt ℝ ∞ (e.Z a) w :=
    (contDiffAt_pi.mp contDiffAt_id.fst.snd a).prodMk (e.cd_H h a)
  have hd := ((e.cdR _ h).fderiv_right (m := ∞) (by simp)).comp w cd_z
  have ht a b := (hd.clm_apply (hZ a)).clm_apply (e.cd_H h b)
  have hT a b : ContDiffAt ℝ ∞ (e.T a b) w := (ht a b).sub (ht b a)
  exact (e.cd_H h 0).prodMk (contDiffAt_pi.mpr fun i =>
    ((ContDiffAt.sum fun j _ =>
      ((e.cd_C j h).comp w cd_z).clm_apply (hT i.succ j.succ)).add
        ((e.cd_D h).clm_apply (hZ i.succ))).add (hT 0 i.succ))

def lift [FiniteDimensional ℝ E] : SymSystem P' W where
  dom := z ⁻¹' S.dom
  A i w := block E (Fin 3) (e.C i (z w))
  F := e.source
  open_dom := S.open_dom.preimage (continuous_iff_continuousAt.mpr fun _ => cd_z.continuousAt)
  smooth_A i w h :=
    ((block (E := E) E (Fin 3)).contDiff.contDiffAt.comp w
      ((e.cd_C i h).comp w cd_z)).contDiffWithinAt
  smooth_F _ h := (e.cd_source h).contDiffWithinAt
  sym := ⟨_, isEnergy_prod e.energy (e.energy.pi _),
    fun i _ h => isSym_block _ _ (e.sym_C i h)⟩

/-! ## Constraint identity

Here is the design of the connection Γ (in the code `coeff`).
Let w be the enlarged state including the parameter jet.
It induces z = (p,s), q, and

* Hₐ := R⁻¹ qₐ, Zₐ := (∂ₐ p, Hₐ), so ∂ₐ z = Zₐ + V fₐ for
  V v := (0, R⁻¹ v).
* Tₐᵦ := dR(Zₐ) Hᵦ - dR(Zᵦ) Hₐ.

These stand for ∂ₐ s, ∂ₐ z and ∂ₐ qᵦ - ∂ᵦ qₐ.
So writing D for the z-derivative of q₀ at fixed spatial q,
the lift imposes

  ∂₀ qᵢ = ∑ Cⱼ (∂ⱼ qᵢ + Tᵢⱼ) + D Zᵢ + T₀ᵢ.

Temporarily let
  Γₐ v := dR(V v) Hₐ - dR(∂ₐ z) (R⁻¹ v).

Then (∂ₐ + Γₐ) fᵦ is dR(Zₐ) Hᵦ - ∂ₐ qᵦ up to terms
symmetric in a,b. So Kₐᵦ is simply the actual curl of q
minus Tₐᵦ. Thus

  K₀ᵢ = ∂₀ qᵢ - (∑ Cⱼ ∂ᵢ qⱼ + D Zᵢ + D V fᵢ) - T₀ᵢ.

So the lift equation gives K₀ᵢ + D V fᵢ = - ∑ Cⱼ Kᵢⱼ,
and conversely. In fact we include the correction -D V
in Γ₀ right away, so this identity reads simply
K₀ᵢ = - ∑ Cⱼ Kᵢⱼ.
-/

def jet (p : V 4 → P) (y : V 4) : P' := (p y, fun a => pd a p y)

section
variable (p : V 4 → P) (u : V 4 → E × (Fin 3 → E))
def state (y : V 4) : V' := (jet p y, u y)

local notation "w'" => state p u
local notation "σ" => fun y => z (w' y)
local notation "s" => fun y => Prod.fst (u y)

/-- The discrepancy between framed derivatives and q. -/
def defect (a : Fin 4) (y : V 4) : E :=
  e.R (σ y) (pd a s y) - e.q a (w' y)

def vertical (v : V₀) : E →L[ℝ] V₀ :=
  ContinuousLinearMap.prod 0 (e.L v)

def correction (a : Fin 4) (w : V') : V₀ →L[ℝ] E :=
  Fin.cases (e.D w) (fun _ => 0) a

def connection (a : Fin 4) (w : V') (δ : V₀) : E →L[ℝ] E :=
  (((fderiv ℝ e.R (z w)).flip (e.H a w) - e.correction a w).comp (e.vertical (z w))) -
    (fderiv ℝ e.R (z w) δ).comp (e.L (z w))

def coeff (a : Fin 4) (y : V 4) : E →L[ℝ] E :=
  e.connection a (w' y) (pd a σ y)

local notation "f" => e.defect p u
local notation "Γ" => e.coeff p u
local notation "K" => Curl.K f Γ

variable {p u} {y : V 4}

lemma pd_state (hw : DifferentiableAt ℝ w' y) (h : σ y ∈ S.dom) (a : Fin 4) :
    pd a σ y = e.Z a (w' y) + e.vertical (σ y) (f a y) := by
  have hp : DifferentiableAt ℝ p y := hw.fst.fst
  have hs : DifferentiableAt ℝ s y := hw.snd.fst
  refine (pd_prodMk hp hs).trans (Prod.ext (add_zero _).symm ?_)
  change pd a s y = e.L _ (e.q a (w' y)) + e.L _ (f a y)
  rw [defect, map_sub, e.LR h]
  abel

lemma pd_defect (hw : ContDiffAt ℝ 2 w' y) (h : σ y ∈ S.dom) (a b : Fin 4) :
    pd a (f b) y + Γ a y (f b y) =
      fderiv ℝ e.R (σ y) (e.Z a (w' y)) (e.H b (w' y)) -
        pd a (e.q b ∘ w') y -
        e.correction a (w' y) (e.vertical (σ y) (f b y)) +
        (e.R (σ y) (pd a (pd b s) y) +
         fderiv ℝ e.R (σ y) (e.vertical (σ y) (f a y)) (e.H b (w' y)) +
         fderiv ℝ e.R (σ y) (e.vertical (σ y) (f b y)) (e.H a (w' y))) := by
  have dw := hw.differentiableAt (by decide)
  have hs : ContDiffAt ℝ 2 s y := hw.snd.fst
  have db := (hs.pd (m := 1) b le_rfl).differentiableAt one_ne_zero
  have σd : DifferentiableAt ℝ σ y := dw.fst.fst.prodMk dw.snd.fst
  have dr := (e.cdR _ h).differentiableAt (by decide)
  have d := dr.comp y σd
  have dq := ((e.cd_q h b).differentiableAt (by decide)).comp y dw
  have eb : pd b s y = e.H b (w' y) + e.L (σ y) (f b y) := by
    rw [defect, map_sub, e.LR h, H]
    abel
  have eb' := pd_fun_sub (i := a) (d.clm_apply db) dq
  change pd a (f b) y = _ at eb'
  rw [eb', pd_clm_apply d db, pd_comp dr σd, eb, coeff, connection, e.pd_state dw h]
  simp only [Function.comp_apply, sub_apply, comp_apply, flip_apply, map_add, add_apply]
  abel

lemma curl_eq (hw : ContDiffAt ℝ 2 w' y) (h : σ y ∈ S.dom) (a b : Fin 4) :
    K a b y = pd a (e.q b ∘ w') y - pd b (e.q a ∘ w') y - e.T a b (w' y) +
      (e.correction a (w' y) (e.vertical (σ y) (f b y)) -
        e.correction b (w' y) (e.vertical (σ y) (f a y))) := by
  have hs : ContDiffAt ℝ 2 s y := hw.snd.fst
  rw [Curl.K, e.pd_defect hw h, e.pd_defect hw h, pd_comm hs a b, T]
  abel

lemma pd_zeroComp (dw : DifferentiableAt ℝ w' y) (h : σ y ∈ S.dom) (a : Fin 4) :
    pd a (e.q 0 ∘ w') y =
      (∑ j, e.C j (σ y) (pd a (e.q j.succ ∘ w') y)) + e.D (w' y) (pd a σ y) := by
  have dz : DifferentiableAt ℝ σ y := dw.fst.fst.prodMk dw.snd.fst
  have dc j := (e.cd_C j h).differentiableAt (by decide)
  have dg := (e.cd_G h).differentiableAt (by decide)
  have dq (j : Fin 3) := ((e.cd_q h j.succ).differentiableAt (by decide)).comp y dw
  have d j := ((dc j).comp y dz).clm_apply (dq j)
  have eq := pd_fun_add (i := a)
    (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => d j) (dg.comp y dz)
  change pd a (e.q 0 ∘ w') y = _ at eq
  rw [eq, pd_fun_sum (fun j _ => d j), pd_comp dg dz]
  simp only [pd_clm_apply ((dc _).comp y dz) (dq _), pd_comp (dc _) dz,
    D, add_apply, sum_apply, flip_apply, Finset.sum_add_distrib]
  rw [add_comm (∑ _ : Fin 3, _) (∑ _ : Fin 3, _), add_assoc]
  rfl

lemma constraint (hw : ContDiffAt ℝ 2 w' y) (h : σ y ∈ S.dom) (i : Fin 3) :
    K 0 i.succ y + (∑ j, e.C j (σ y) (K i.succ j.succ y)) =
      pd 0 (e.q i.succ ∘ w') y -
        (∑ j, e.C j (σ y) (pd j.succ (e.q i.succ ∘ w') y)) -
        (e.source (w' y)).2 i := by
  have dw := hw.differentiableAt (by decide)
  simp only [e.curl_eq hw h, correction, Fin.cases_zero, Fin.cases_succ, zero_apply,
    sub_zero, add_zero]
  rw [e.pd_zeroComp dw h, e.pd_state dw h, source]
  simp only [map_add, map_sub, Finset.sum_sub_distrib]
  abel

lemma injective {v} (h : v ∈ S.dom) : Function.Injective (e.R v) :=
  Function.LeftInverse.injective (e.LR h)

lemma lift_iff [FiniteDimensional ℝ E]
    (hw : ContDiffAt ℝ 2 w' y) (h : σ y ∈ S.dom) :
    e.lift.resid (jet p) u y = 0 ↔ f 0 y = 0 ∧
      ∀ i : Fin 3, K 0 i.succ y = -∑ j, e.C j (σ y) (K i.succ j.succ y) := by
  have du : DifferentiableAt ℝ u y := (hw.differentiableAt (by decide)).snd
  change (pd 0 u y - ∑ j, block E (Fin 3) (e.C j (σ y)) (pd j.succ u y))
    - e.source (w' y) = 0 ↔ _
  rw [Prod.ext_iff]
  refine and_congr ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_sum, block_apply, Finset.sum_const_zero, sub_zero]
    change _ - e.H 0 (w' y) = 0 ↔ _
    rw [← pd_fst du, ← (e.injective h).eq_iff, map_sub, H, e.RL h, map_zero, defect]
  · rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [← add_eq_zero_iff_eq_neg, e.constraint hw h]
    have ep a : pd a (e.q i.succ ∘ w') y = (pd a u y).2 i := by
      rw [← pd_snd du]
      exact pd_apply du.snd i
    simp only [Prod.snd_sub, Pi.sub_apply, Prod.snd_sum, Finset.sum_apply, block_apply, ep]
    rfl

lemma orig_iff (h : σ y ∈ S.dom) (hf : ∀ i : Fin 3, f i.succ y = 0) :
    S.resid p s y = 0 ↔ f 0 y = 0 := by
  have hh (i : Fin 3) : (w' y).2.2 i = e.R (σ y) (pd i.succ s y) :=
    (sub_eq_zero.mp (hf i)).symm
  change pd 0 s y - (∑ i, S.A i (σ y) (pd i.succ s y)) - S.F (σ y) = 0 ↔ _
  rw [sub_sub, ← (e.injective h).eq_iff, map_zero, map_sub, map_add, map_sum, defect, q,
    Fin.cases_zero]
  simp only [hh, C, comp_apply, e.LR h]
  rfl

lemma cd_defect (hw : ContDiffAt ℝ 3 w' y) (h : σ y ∈ S.dom) (a : Fin 4) :
    ContDiffAt ℝ 2 (f a) y := by
  have hs : ContDiffAt ℝ 3 s y := hw.snd.fst
  have hw₂ := hw.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have hz : ContDiffAt ℝ 2 σ y := hw₂.fst.fst.prodMk hw₂.snd.fst
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := by decide
  exact ((((e.cdR _ h).of_le h₂).comp y hz).clm_apply (hs.pd a le_rfl)).sub
    (((e.cd_q h a).of_le h₂).comp y hw₂)

lemma cd_coeff (hw : ContDiffAt ℝ 2 w' y) (h : σ y ∈ S.dom) (a : Fin 4) :
    ContDiffAt ℝ 1 (Γ a) y := by
  have h₁ : (1 : ℕ∞ω) ≤ ∞ := by decide
  have h₂ : (1 : ℕ∞ω) ≤ 2 := by decide
  have hz : ContDiffAt ℝ 2 σ y := hw.fst.fst.prodMk hw.snd.fst
  have hd := ((e.cdR _ h).fderiv_right (m := 1) (by decide)).comp y (hz.of_le h₂)
  have hh := ((e.cd_H h a).of_le h₁).comp y (hw.of_le h₂)
  have hc : ContDiffAt ℝ ∞ (e.correction a) (w' y) := by
    cases a using Fin.cases with
    | zero => exact e.cd_D h
    | succ _ => exact contDiffAt_const
  have hc' := (hc.of_le h₁).comp y (hw.of_le h₂)
  have hl := ((e.cdL _ h).of_le h₁).comp y (hz.of_le h₂)
  have hv : ContDiffAt ℝ 1 (fun y => e.vertical (σ y)) y :=
    (contDiffAt_const (c := inr ℝ P E)).clm_comp hl
  exact ((((cd_flip hd).clm_apply hh).sub hc').clm_comp hv).sub
    ((hd.clm_apply (hz.pd a le_rfl)).clm_comp hl)

variable [FiniteDimensional ℝ E]

lemma descend [GalerkinAPI] {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hw : ∀ y ∈ slab (Ioo a b), ContDiffAt ℝ 3 w' y)
    (h : ∀ y ∈ slab (Ioo a b), σ y ∈ S.dom)
    (hp : PerOn (Ioo a b) w')
    (hu : EqOn (e.lift.resid (jet p) u) 0 (slab (Ioo a b)))
    (hd : ∀ i : Fin 3, slice (f i.succ) τ = 0) :
    EqOn (S.resid p s) 0 (slab (Ioo a b)) := by
  have hw₂ y hy := (hw y hy).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have h' y hy := (e.lift_iff (hw₂ y hy) (h y hy)).mp (hu hy)
  have hz : PerOn (Ioo a b) σ := hp.comp z
  have hs : PerOn (Ioo a b) s := hp.comp fun w => w.2.1
  suffices hf : ∀ y ∈ slab (Ioo a b), ∀ i, f i y = 0 from
    fun y hy => (e.orig_iff (h y hy) (fun i => hf y hy i.succ)).mpr (hf y hy 0)
  refine Curl.uniqueness (C := fun i => e.C i ∘ σ) hτ e.energy
    (fun y hy => e.cd_defect (hw y hy) (h y hy))
    (fun y hy => e.cd_coeff (hw₂ y hy) (h y hy)) ?_ ?_ ?_ (fun i => hz.comp (e.C i))
    (fun y hy i => e.sym_C i (h y hy)) (fun y hy => (h' y hy).1)
    (fun y hy => (h' y hy).2) ?_
  · intro y hy i
    have hh := (hw y hy).of_le (show (1 : ℕ∞ω) ≤ 3 by decide)
    exact ((e.cd_C i (h y hy)).of_le (by decide)).comp y (hh.fst.fst.prodMk hh.snd.fst)
  · exact fun i => (hz.comp₂ (hs.pd isOpen_Ioo i) (fun v => e.R v)).sub (hp.comp (e.q i))
  · exact fun i => hp.comp₂ (hz.pd isOpen_Ioo i) (e.connection i)
  · intro i
    cases i using Fin.cases with
    | zero => exact funext fun x => (h' _ ((tx_mem_slab _ x).mpr hτ)).1
    | succ j => exact hd j

lemma ascend (hw : ContDiffAt ℝ 2 w' y)
    (h : ∀ᶠ y in 𝓝 y, σ y ∈ S.dom ∧ S.resid p s y = 0 ∧ ∀ i : Fin 3, f i.succ y = 0) :
    e.lift.resid (jet p) u y = 0 := by
  have hf (a : Fin 4) : f a =ᶠ[𝓝 y] 0 := by
    filter_upwards [h] with x hx
    cases a using Fin.cases with
    | zero => exact (e.orig_iff hx.1 hx.2.2).mp hx.2.1
    | succ i => exact hx.2.2 i
  have hK a b : K a b y = 0 := by
    rw [Curl.K, (hf _).pd_eq, (hf a).eq_of_nhds, (hf b).pd_eq, (hf b).eq_of_nhds]
    simp [pd_zero]
  exact (e.lift_iff hw h.self_of_nhds.1).mpr ⟨(hf _).eq_of_nhds, fun _ => by simp [hK]⟩

end
end Frame

/-! ## Finite-order stability from the fixed energy theorem -/

namespace Fixed

variable {I : Set ℝ} {ι : Type} {l : Filter ι}

open Metric

lemma range_compact [FiniteDimensional ℝ E] {n : ℕ∞ω} {u : ι → V 4 → E} {u₀ : V 4 → E}
    (hu : TendsCOn n l u u₀ (slab I))
    (hper : ∀ᶠ i in l, PerOn I (u i)) (hI : IsCompact I)
    {D : Set E} (hD : IsOpen D) (hm : ∀ y ∈ slab I, u₀ y ∈ D) :
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ᶠ i in l, ∀ y ∈ slab I, u i y ∈ K := by
  have hr := isCompact_slabReps hI
  have hc := hr.image_of_continuousOn (hu.contDiffOn.continuousOn.mono inter_subset_left)
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hD
    (image_subset_iff.mpr fun y hy => hm y hy.1)
  let K := cthickening δ (u₀ '' slabReps I)
  have he : ∀ᶠ i in l, ∀ y ∈ slabReps I, u i y ∈ K := by
    refine hr.eventually_forall_within fun y hy => ?_
    filter_upwards [((hu y hy.1).tendsto.mono_left
      (prod_mono le_rfl nhdsWithin_le_nhds)).eventually (ball_mem_nhds _ hδ)] with z hz
    exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hy) hz.le
  refine ⟨K, hc.cthickening, hsub, ?_⟩
  filter_upwards [he, hper] with i hi hp y hy
  rw [← hp.reduce4 hy]
  exact hi _ (reduce4_mem_slabReps hy)

lemma periodic_resid (R : SymSystem P E) {p : V 4 → P} {v : V 4 → E}
    (hI : IsOpen I) (hp : PerOn I p) (hv : PerOn I v) :
    PerOn I (R.resid p v) := by
  have t := hp.prodMk hv
  exact ((hv.pd hI 0).sub (PerOn.sum fun i _ =>
    t.comp₂ (hv.pd hI i.succ) (fun w => R.A i w))).sub (t.comp R.F)

lemma tends_resid (R : SymSystem P E) {p : ι → V 4 → P} {p₀ : V 4 → P} {v : V 4 → E}
    {y : V 4} {m : ℕ} (hp : TendsCAt m l p p₀ y) (hv : ContDiffAt ℝ (m + 1) v y)
    (h : (p₀ y, v y) ∈ R.dom) :
    TendsCAt m l (fun i => R.resid (p i) v) (R.resid p₀ v) y := by
  have t := hp.prodMk (hv.of_le le_self_add).tendsCAt
  have d a := (hv.pd a le_rfl).tendsCAt (l := l)
  have hn := R.open_dom.mem_nhds h
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (m : ℕ∞) ≤ ⊤ from le_top)
  have ta i := t.post (((R.smooth_A i).contDiffAt hn).of_le hm)
  exact ((d 0).sub (TendsCAt.sum fun i _ => (ta i).clm_apply (d i.succ))).sub
    (t.post ((R.smooth_F.contDiffAt hn).of_le hm))

variable {k m : ℕ} {a b τ : ℝ}

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem solve [SymAPI] (R : SymSystem P E) (hm : 10 ≤ m) (hk : k + 6 ≤ m)
    (hI : IsOpen I) (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {v : V 4 → E} (hv : ContDiffOn ℝ (m + 1) v (slab I)) (hpv : PerOn I v)
    {p₀ : V 4 → P} {p : ι → V 4 → P} {d : ι → V 3 → E}
    (hvD : ∀ y ∈ slab I, (p₀ y, v y) ∈ R.dom)
    (hve : EqOn (R.resid p₀ v) 0 (slab I))
    (hp : TendsCOn m l p p₀ (slab I)) (hd : TendsCOn m l d (slice v τ) univ)
    (hpp : ∀ᶠ i in l, PerOn I (p i)) (hpd : ∀ᶠ i in l, IsPeriodic (d i)) :
    ∃ u, TendsCOn k l u v (slab (Ioo a b)) ∧ ∀ᶠ i in l,
      PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ k (u i) (slab (Ioo a b)) ∧
      ContDiffOn ℝ k (p i) (slab (Ioo a b)) ∧
      (∀ y ∈ slab (Ioo a b), (p i y, u i y) ∈ R.dom) ∧
      slice (u i) τ = d i ∧ EqOn (R.resid (p i) (u i)) 0 (slab (Ioo a b)) ∧
      (ContDiffOn ℝ ∞ (p i) (slab (Ioo a b)) → ContDiff ℝ ∞ (d i) →
       ContDiffOn ℝ ∞ (u i) (slab (Ioo a b))) := by
  have hs : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  have va y hy := hv.contDiffAt ((isOpen_slab hI).mem_nhds (x := y) hy)
  have tv : TendsCOn (m + 1) l (fun _ => v) v (slab I) := fun y hy => (va y hy).tendsCAt
  have t : TendsCOn m l (fun i y => (p i y, v y)) (fun y => (p₀ y, v y)) (slab I) :=
    fun y hy => (hp y hy).prodMk ((tv y hy).of_le le_self_add)
  obtain ⟨K, hK, hKD, hKz⟩ := range_compact (t.mono (slab_mono hsub))
    (hpp.mono fun i hi => (hi.prodMk hpv).mono hsub) isCompact_Icc R.open_dom
    (fun y hy => hvD y (hsub hy))
  have tr : TendsCOn m l (fun i => R.resid (p i) v) (R.resid p₀ v) (slab I) :=
    fun y hy => tends_resid R (hp y hy) (va y hy) (hvD y hy)
  have tr' : TendsCOn m l (fun i => R.resid (p i) v) 0 (slab I) :=
    tr.congr (fun _ _ => Eventually.of_forall fun _ => rfl)
      (fun y hy => hve.eventuallyEq_of_mem ((isOpen_slab hI).mem_nhds hy))
  have sr := tr'.shrinks_hFull le_rfl
    (hpp.mono fun _ hi => (periodic_resid R hI hi hpv).mono hs)
    isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hsub
  have sr' : Shrinks (HFull m (Ioo a b)) l (fun i => 0 - R.resid (p i) v) := by
    simpa only [zero_sub] using sr.neg
  obtain ⟨δ, hδ, od, or'⟩ := (hd.shrinks_hBall_sub le_rfl hpd).exists_tendsto_ok₂ sr'
  have gp := hp.good_hFull le_rfl (hpp.mono fun _ hi => hi.mono hs)
    isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hsub
  have gv := tv.good_hFull (m := m + 1) (by simp)
    (Eventually.of_forall fun _ => hpv.mono hs) isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hsub
  obtain ⟨u, ou, hu⟩ := SymAPI.solve R hm hτ hK hKD gp gv
    (hKz.mono fun _ hi y hy => hi y (Ioo_subset_Icc_self hy)) hδ od or'
  have su := ou.shrinks hδ
  have hkm : (k : ℕ∞ω) ≤ m + 1 :=
    (Nat.cast_le (α := ℕ∞ω) |>.mpr (show k ≤ m by omega)).trans le_self_add
  refine ⟨u, (su.hFull_tendsCOn isOpen_Ioo hk).of_sub
    ((tv.of_le hkm).mono (slab_mono hs)), ?_⟩
  obtain ⟨_, _, pu⟩ := good_iff.mp gp
  obtain ⟨_, _, vu⟩ := good_iff.mp gv
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open R.open_dom hKD
  filter_upwards [hu, pu, vu, su 1 one_pos, su.f_cBall isOpen_Ioo hk r hr, hKz]
    with i hi hpi hvi hsi hc hKi
  have hmD (y) (hy : y ∈ slab (Ioo a b)) : (p i y, u i y) ∈ R.dom := by
    apply hrD
    refine mem_cthickening_of_dist_le _ _ _ _ (hKi y (Ioo_subset_Icc_self hy)) ?_
    rw [Prod.dist_eq]
    exact max_le (by simpa using hr.le) (by rw [dist_eq_norm]; exact hc.norm_le hy)
  have hui := hsi.add (hvi.lower (Nat.le_succ _))
  rw [sub_add_cancel] at hui
  refine ⟨hui.perOn, HFull.contDiffOn hui isOpen_Ioo hk,
    hpi.contDiffOn isOpen_Ioo hk, hmD, hi.1, hi.2, fun hps hds => ?_⟩
  refine SymAPI.smooth R hm hτ hpi hui hmD hps (hi.1.symm ▸ hds) ?_
  exact contDiffOn_const.congr hi.2

end Fixed

/-! ## Passing to the prolonged system -/

namespace Frame

variable {ι : Type} {l : Filter ι} {n m : ℕ∞ω}

lemma tends_pd {N : ℕ} {g : ι → V N → E} {g₀ : V N → E} {x : V N}
    (h : TendsCAt n l g g₀ x) (j : Fin N) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => pd j (g i)) (pd j g₀) x :=
  (h.fderiv_right hm).clm_apply (contDiffAt_const.tendsCAt)

lemma cd_jet {p : V 4 → P} {y} (h : ContDiffAt ℝ n p y) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (jet p) y :=
  (h.of_le (le_self_add.trans hm)).prodMk (contDiffAt_pi.mpr fun j => h.pd j hm)

lemma tends_jet {p : ι → V 4 → P} {p₀ : V 4 → P} {y}
    (h : TendsCAt n l p p₀ y) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => jet (p i)) (jet p₀) y := by
  unfold jet
  exact (h.of_le (le_self_add.trans hm)).prodMk (.pi fun j => tends_pd h j hm)

lemma perOn_jet {p : V 4 → P} {I} (h : PerOn I p) (hI : IsOpen I) :
    PerOn I (jet p) :=
  h.prodMk (PerOn.pi fun j => h.pd hI j)

def initial (p : V 3 → P) (d : V 3 → E) (x : V 3) : W :=
  (d x, fun i => e.R (p x, d x) (pd i d x))

lemma periodic_initial {p : V 3 → P} {d : V 3 → E} (hp : IsPeriodic p) (hd : IsPeriodic d) :
    IsPeriodic (e.initial p d) := by
  intro x k
  simp only [initial, hp x k, hd x k, hd.pd _ x k]

lemma smooth_initial {p : V 3 → P} {d : V 3 → E} {x}
    (hp : ContDiffAt ℝ ∞ p x) (hd : ContDiffAt ℝ ∞ d x) (h : (p x, d x) ∈ S.dom) :
    ContDiffAt ℝ ∞ (e.initial p d) x :=
  hd.prodMk (contDiffAt_pi.mpr fun j =>
    ((e.cdR _ h).comp x (hp.prodMk hd)).clm_apply (hd.pd j (by simp)))

lemma tends_initial {p : ι → V 3 → P} {p₀ : V 3 → P} {d : ι → V 3 → E} {d₀ : V 3 → E} {x}
    (hp : TendsCAt m l p p₀ x) (hd : TendsCAt n l d d₀ x) (h : (p₀ x, d₀ x) ∈ S.dom)
    (hm : m + 1 ≤ n) (hm' : m ≤ ∞) :
    TendsCAt m l (fun i => e.initial (p i) (d i)) (e.initial p₀ d₀) x := by
  have ht := hd.of_le (le_self_add.trans hm)
  have hr := (hp.prodMk ht).post ((e.cdR _ h).of_le hm')
  unfold initial
  exact ht.prodMk (.pi fun j => hr.clm_apply (tends_pd hd j hm))

def prolong (p : V 4 → P) (v : V 4 → E) (y : V 4) : W :=
  (v y, fun j => e.R (p y, v y) (pd j.succ v y))

lemma cd_prolong {p : V 4 → P} {v : V 4 → E} {y}
    (hp : ContDiffAt ℝ n p y) (hv : ContDiffAt ℝ n v y) (h : (p y, v y) ∈ S.dom)
    (hm : m + 1 ≤ n) (hm' : m ≤ ∞) :
    ContDiffAt ℝ m (e.prolong p v) y := by
  have h₀ := le_self_add.trans hm
  have hr := ((e.cdR _ h).of_le hm').comp y ((hp.prodMk hv).of_le h₀)
  exact (hv.of_le h₀).prodMk (contDiffAt_pi.mpr fun j =>
    hr.clm_apply (hv.pd j.succ hm))

lemma perOn_prolong {p : V 4 → P} {v : V 4 → E} {I} (hI : IsOpen I)
    (hp : PerOn I p) (hv : PerOn I v) : PerOn I (e.prolong p v) :=
  hv.prodMk (PerOn.pi fun j => (hp.prodMk hv).comp₂ (hv.pd hI j.succ) (fun s => e.R s))

lemma slice_prolong {p : V 4 → P} {v : V 4 → E} {τ}
    (hv : ∀ x, DifferentiableAt ℝ v (tx τ x)) :
    slice (e.prolong p v) τ = e.initial (slice p τ) (slice v τ) := by
  funext x
  unfold slice prolong initial
  simp only [pd_tx_right (hv x)]

lemma slice_defect {p : V 4 → P} {u : V 4 → W} {τ} {d : V 3 → E}
    (hu : ∀ x, DifferentiableAt ℝ u (tx τ x))
    (hd : slice u τ = e.initial (slice p τ) d) :
    slice (fun y => (u y).1) τ = d ∧
      ∀ j : Fin 3, slice (e.defect p u j.succ) τ = 0 := by
  have h : slice (fun y => (u y).1) τ = d :=
    funext fun x => congrArg Prod.fst (congrFun hd x)
  rw [← h, ← e.slice_prolong (fun x => (hu x).fst)] at hd
  refine ⟨h, fun j => funext fun x => sub_eq_zero.mpr ?_⟩
  exact congrArg (fun w => w.2 j) (congrFun hd x).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
variable {a b τ : ℝ} {I : Set ℝ}

include e in
theorem solve [SymAPI] [GalerkinAPI]
    {k N : ℕ} (hk : 6 ≤ k) (hN : k + 8 ≤ N)
    (hI : IsOpen I) (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {p₀ : V 4 → P} {v : V 4 → E} (hv : ContDiffOn ℝ N v (slab I))
    (hD : ∀ y ∈ slab I, (p₀ y, v y) ∈ S.dom)
    (he : EqOn (S.resid p₀ v) 0 (slab I))
    (hp₀ : PerOn I p₀) (hpv : PerOn I v)
    {p : ι → V 4 → P} {d : ι → V 3 → E}
    (hp : TendsCOn N l p p₀ (slab I)) (hd : TendsCOn N l d (slice v τ) univ)
    (hper : ∀ᶠ i in l, PerOn I (p i) ∧ IsPeriodic (d i)) :
    ∃ u, TendsCOn k l u v (slab (Ioo a b)) ∧ ∀ᶠ i in l,
      PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ k (u i) (slab (Ioo a b)) ∧
      (∀ y ∈ slab (Ioo a b), (p i y, u i y) ∈ S.dom) ∧
      slice (u i) τ = d i ∧ EqOn (S.resid (p i) (u i)) 0 (slab (Ioo a b)) ∧
      (ContDiffOn ℝ ∞ (p i) (slab I) → ContDiff ℝ ∞ (d i) →
       ContDiffOn ℝ ∞ (u i) (slab (Ioo a b))) := by
  have hs : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hyτ x := (tx_mem_slab τ x).mpr (hs hτ)
  have va y hy := hv.contDiffAt ((isOpen_slab hI).mem_nhds (x := y) hy)
  let M := k + 6
  have h₁ : (M : ℕ∞ω) + 1 + 1 ≤ N := by exact_mod_cast hN
  have h₂ := le_self_add.trans h₁
  have h₃ := le_self_add.trans h₂
  have h₄ : 2 ≤ (M : ℕ∞ω) + 1 := by exact_mod_cast show 2 ≤ M + 1 by omega
  have htop : (N : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (N : ℕ∞) ≤ ⊤ from le_top)
  have ca y hy := e.cd_prolong (hp y hy).1 (va y hy) (hD y hy) h₁ (h₂.trans htop)
  have ce : EqOn (e.lift.resid (jet p₀) (e.prolong p₀ v)) 0 (slab I) := by
    intro y hy
    refine e.ascend (((cd_jet (hp y hy).1 h₁).prodMk (ca y hy)).of_le h₄) ?_
    filter_upwards [(isOpen_slab hI).eventually_mem hy] with y' hy'
    exact ⟨hD y' hy', he hy', fun _ => sub_self _⟩
  have tj : TendsCOn M l (fun i => jet (p i)) (jet p₀) (slab I) :=
    fun y hy => tends_jet (hp y hy) h₂
  have ti : TendsCOn M l (fun i => e.initial (slice (p i) τ) (d i))
      (slice (e.prolong p₀ v) τ) univ := by
    rw [e.slice_prolong]
    · intro x hx
      have txc : ContDiffAt ℝ (M : ℕ∞ω) (tx τ) x := contDiffAt_const.tx contDiffAt_id
      exact e.tends_initial (txc.tendsCAt.andThen ((hp _ (hyτ x)).of_le h₃))
        (hd x hx) (hD _ (hyτ x)) h₂ (h₃.trans htop)
    · have hpos : (0 : ℕ∞ω) < N := by exact_mod_cast show 0 < N by omega
      exact fun x => (va _ (hyτ x)).differentiableAt hpos.ne'
  obtain ⟨U, tu, hu⟩ := Fixed.solve (k := k) (m := M) e.lift (by omega) le_rfl hI hsub hτ
    (p₀ := jet p₀)
    (fun y hy => (ca y hy).contDiffWithinAt) (e.perOn_prolong hI hp₀ hpv)
    (fun y hy => hD y hy) ce tj ti
    (hper.mono fun _ h => perOn_jet h.1 hI)
    (hper.mono fun _ h => e.periodic_initial (h.1 τ (hs hτ)) h.2)
  refine ⟨fun i y => (U i y).1, fun y hy => (tu y hy).fst, ?_⟩
  filter_upwards [hu, hper] with i hi pi
  obtain ⟨hpU, hc, hcj, hD', hd', he', hup⟩ := hi
  have hk' : 3 ≤ (k : ℕ∞ω) := by exact_mod_cast show 3 ≤ k by omega
  have hw : ∀ y ∈ slab (Ioo a b), ContDiffAt ℝ 3 (state (p i) (U i)) y :=
    fun y hy => ((hcj.prodMk hc).contDiffAt
      ((isOpen_slab isOpen_Ioo).mem_nhds hy)).of_le hk'
  have hxτ x := (tx_mem_slab τ x).mpr hτ
  obtain ⟨hd₁, hd₂⟩ := e.slice_defect
    (fun x => (hw _ (hxτ x)).snd.differentiableAt (by decide)) hd'
  refine ⟨hpU.comp Prod.fst, hc.fst, hD', hd₁,
    e.descend hτ hw hD' (((perOn_jet pi.1 hI).mono hs).prodMk hpU) he' hd₂, ?_⟩
  intro ps ds
  refine (hup ?_ ?_).fst
  · intro y hy
    exact (cd_jet (ps.contDiffAt ((isOpen_slab hI).mem_nhds (hs hy))) (by simp)).contDiffWithinAt
  · refine contDiff_iff_contDiffAt.mpr fun x =>
      e.smooth_initial ?_ ds.contDiffAt ?_
    · exact (ps.contDiffAt ((isOpen_slab hI).mem_nhds (hyτ x))).comp x
        (contDiffAt_const.tx contDiffAt_id)
    · rw [← hd₁]
      exact hD' _ (hxτ x)

end Frame

/-! ## Absorbing the forcing -/

def forced (S : VarSymSystem P E) : VarSymSystem (P × E) E :=
  let z (w : (P × E) × E) := (w.1.1, w.2)
  have h : ContDiff ℝ ∞ z := contDiff_id.fst.fst.prodMk contDiff_id.snd
  { dom := z ⁻¹' S.dom
    A := fun i => S.A i ∘ z
    F := fun w => S.F (z w) + w.1.2
    B := S.B ∘ z
    open_dom := S.open_dom.preimage h.continuous
    smooth_A := fun i => (S.smooth_A i).comp h.contDiffOn (fun _ hw => hw)
    smooth_F := (S.smooth_F.comp h.contDiffOn (fun _ hw => hw)).add
      contDiff_id.fst.snd.contDiffOn
    smooth_B := S.smooth_B.comp h.contDiffOn (fun _ hw => hw)
    energy := fun w hw => S.energy (z w) hw
    sym := fun i w hw => S.sym i (z w) hw }

lemma forced_iff {p : V 4 → P} {u g : V 4 → E} {y} :
    (forced S).resid (fun y => (p y, g y)) u y = 0 ↔ S.resid p u y = g y := by
  simp only [VarSymSystem.resid, forced, Function.comp_apply]
  rw [← sub_sub _ _ (g y), sub_eq_zero]

public theorem makeAPI [SymAPI] [GalerkinAPI] : VarSymAPI := by
  constructor
  intro P E _ _ _ _ _ _ S k hk I hI a b τ hsub hτ p₀ v hp₀ hv hvc hD ι l p d g hp hd hg hper
  have pg : PerOn I (S.resid p₀ v) := by
    have t := hp₀.prodMk hv
    exact ((hv.pd hI 0).sub (PerOn.sum fun i _ =>
      t.comp₂ (hv.pd hI i.succ) (fun s => S.A i s))).sub (t.comp S.F)
  have hc : (k : ℕ∞ω) + 10 = ((k + 10 : ℕ) : ℕ∞ω) := by simp
  rw [hc] at hp hd hg hvc
  obtain ⟨e⟩ := Frame.existence (forced S)
  obtain ⟨u, tu, hu⟩ := e.solve (p₀ := fun y => (p₀ y, S.resid p₀ v y))
    hk (N := k + 10) (by omega) hI hsub hτ hvc hD
    (fun _ _ => forced_iff.mpr rfl) (hp₀.prodMk pg) hv
    (fun y hy => (hp y hy).prodMk (hg y hy)) hd
    (hper.mono fun _ h => ⟨h.1.prodMk h.2.2, h.2.1⟩)
  refine ⟨u, tu, hu.mono ?_⟩
  rintro i ⟨pr, cd, dom, trace, eqn, smooth⟩
  exact ⟨pr, cd, dom, trace, fun _ hy => forced_iff.mp (eqn hy),
    fun ps ds gs => smooth (ps.prodMk gs) ds⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.VarSym.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSym
