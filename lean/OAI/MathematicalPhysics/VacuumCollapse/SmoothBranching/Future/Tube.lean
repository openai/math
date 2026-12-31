module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Eikonal tube interface for local controls

A tube here is a support set `K` carrying a phase `φ`, with the ability to
solve transport in `K` along the rays of `φ`. This file defines `Tube` and
the supported smooth fields `S` used for the amplitudes. Note:

* We work on the (spatially periodic) slab. We only need the eikonal
  equation on `K`. All fields, including the phase, are defined on the slab.
* For the WKB hierarchy we normalize transport with a factor of two here.
* We isolate a pointwise non-degeneracy `TT` enabling the choice of an
  appropriate polarization.

This interface is used in the adaptation of the manuscript's An2–An3
local rank argument.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false
noncomputable section

open PDE Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Smooth field on the spatially periodic slab with support contained in
`K` there. `I` will usually be an open interval. -/
structure S {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Set ℝ) (K : Set (V 4)) (f : V 4 → E) : Prop where
  cd : ContDiffOn ℝ ∞ f (slab I)
  per : PerOn I f
  van : ∀ x ∈ slab I, x ∉ K → ∀ᶠ y in 𝓝 x, f y = 0

def rayVec (g : V 4 → Mat 4 4) (φ : V 4 → ℝ) (x : V 4) : V 4 :=
  (g x)⁻¹ *ᵥ grad φ x

/-- Tube through `q`. The initial slice for transport is the slice through `q`. -/
structure Tube (I : Set ℝ) (K : Set (V 4)) (g : V 4 → Mat 4 4)
    (q : V 4) (φ : V 4 → ℝ) : Prop where
  open_I : IsOpen I
  mem_q : q ∈ slab I
  mem_K : q ∈ K
  g_S : S I univ g
  g_inv_S : S I univ g⁻¹
  phi_S : S I univ φ
  rayVec_S : S I univ (rayVec g φ)
  g_symm : ∀ x ∈ slab I, (g x).IsSymm
  g_det : ∀ x ∈ slab I, (g x).det ≠ 0
  null : ∀ x ∈ slab I, x ∈ K → grad φ x ⬝ᵥ rayVec g φ x = 0
  phi_q : φ q = 0
  inv : ∃ f, S I univ f ∧ ∀ x ∈ slab I, x ∈ K → rayVec g φ x 0 * f x = 1
  bump : ∃ f : V 4 → ℝ, S I K f ∧ f q = 1
  transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : V 4 → E →L[ℝ] E} {b d : V 4 → E} :
    S I univ A → S I K b → S I K d →
    ∃ u : V 4 → E, S I K u ∧
      (∀ x ∈ slab I, (2 : ℝ) • fderiv ℝ u x (rayVec g φ x) + A x (u x) = b x) ∧
      ∀ x, x 0 = q 0 → u x = d x
  unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : V 4 → E →L[ℝ] E} {u : V 4 → E} :
    S I univ A → S I K u →
    (∀ x ∈ slab I, (2 : ℝ) • fderiv ℝ u x (rayVec g φ x) + A x (u x) = 0) →
    (∀ x, x 0 = q 0 → u x = 0) →
    ∀ x ∈ slab I, u x = 0

def TT (g : V 4 → Mat 4 4) (q : V 4) (φ : V 4 → ℝ) (v e : V 4) : Prop :=
  grad φ q ⬝ᵥ v ≠ 0 ∧
  let b := (grad φ q ⬝ᵥ v) • e - (grad φ q ⬝ᵥ e) • v
  b ⬝ᵥ ((g q) *ᵥ b) ≠ 0

/-! ## Supported smooth fields -/

namespace S

variable {I J : Set ℝ} {K K' : Set (V 4)}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 4 → E}

lemma mono_time (hf : S I K f) (h : J ⊆ I) : S J K f :=
  ⟨hf.cd.mono (fun _ hx => h hx), hf.per.mono h, fun x hx => hf.van x (h hx)⟩

lemma mono (hf : S I K f) (h : K ⊆ K') : S I K' f :=
  ⟨hf.cd, hf.per, fun x hx hx' => hf.van x hx (fun h' => hx' (h h'))⟩

lemma contDiffAt (hf : S I K f) (hI : IsOpen I) {x : V 4} (hx : x ∈ slab I) :
    ContDiffAt ℝ ∞ f x :=
  hf.cd.contDiffAt ((isOpen_slab hI).mem_nhds hx)

lemma eq_zero (hf : S I K f) {x : V 4} (hx : x ∈ slab I) (hx' : x ∉ K) :
    f x = 0 :=
  (hf.van x hx hx').self_of_nhds

lemma congr (hf : S I K f) (hI : IsOpen I) (h : EqOn g f (slab I)) : S I K g := by
  refine ⟨hf.cd.congr h, hf.per.congr h, fun x hx hx' => ?_⟩
  exact ((hf.van x hx hx').and ((isOpen_slab hI).eventually_mem hx)).mono
    fun _ ⟨h₁, h₂⟩ => (h h₂).trans h₁

lemma mk_univ (hc : ContDiffOn ℝ ∞ f (slab I)) (hp : PerOn I f) : S I univ f :=
  ⟨hc, hp, fun _ _ hx => (hx trivial).elim⟩

lemma of_univ (hf : S I univ f) (hv : ∀ x ∈ slab I, x ∉ K → ∀ᶠ y in 𝓝 x, f y = 0) :
    S I K f := ⟨hf.cd, hf.per, hv⟩

lemma const (e : E) : S I univ (fun _ => e) :=
  mk_univ contDiffOn_const (PerOn.const _)

lemma zero : S I K (fun _ => (0 : E)) :=
  (const _).of_univ fun _ _ _ => Eventually.of_forall fun _ => rfl

lemma add (hf : S I K f) (hg : S I K g) : S I K (fun x => f x + g x) :=
  ⟨hf.cd.add hg.cd, hf.per.add hg.per, fun x hx hx' =>
    ((hf.van x hx hx').and (hg.van x hx hx')).mono
      fun _ h => (congrArg₂ (· + ·) h.1 h.2).trans (add_zero _)⟩

lemma neg (hf : S I K f) : S I K (fun x => -f x) :=
  ⟨hf.cd.neg, hf.per.neg, fun x hx hx' =>
    (hf.van x hx hx').mono fun _ h => neg_eq_zero.mpr h⟩

lemma sub (hf : S I K f) (hg : S I K g) : S I K (fun x => f x - g x) :=
  ⟨hf.cd.sub hg.cd, hf.per.sub hg.per, fun x hx hx' =>
    ((hf.van x hx hx').and (hg.van x hx hx')).mono
      fun _ h => sub_eq_zero.mpr (h.1.trans h.2.symm)⟩

lemma prodMk {g : V 4 → F} (hf : S I K f) (hg : S I K g) :
    S I K (fun x => (f x, g x)) :=
  ⟨hf.cd.prodMk hg.cd, hf.per.prodMk hg.per, fun x hx hx' =>
    ((hf.van x hx hx').and (hg.van x hx hx')).mono fun _ h => Prod.ext h.1 h.2⟩

lemma smul {a : V 4 → ℝ} (ha : S I K' a) (hf : S I K f) : S I K (fun x => a x • f x) :=
  ⟨ha.cd.smul hf.cd, ha.per.smul hf.per, fun x hx hx' =>
    (hf.van x hx hx').mono fun _ h => smul_eq_zero_of_right _ h⟩

lemma smul_left {a : V 4 → ℝ} (ha : S I K a) (hf : S I K' f) :
    S I K (fun x => a x • f x) :=
  ⟨ha.cd.smul hf.cd, ha.per.smul hf.per, fun x hx hx' =>
    (ha.van x hx hx').mono fun _ h => smul_eq_zero_of_left h _⟩

lemma clm_apply {a : V 4 → E →L[ℝ] F} (ha : S I K' a) (hf : S I K f) :
    S I K (fun x => a x (f x)) := by
  refine ⟨ha.cd.clm_apply hf.cd, ha.per.comp₂ hf.per (fun l v => l v), fun x hx hx' => ?_⟩
  filter_upwards [hf.van x hx hx'] with y hy
  rw [hy, map_zero]

lemma clm_apply_left {a : V 4 → E →L[ℝ] F} (ha : S I K a) (hf : S I K' f) :
    S I K (fun x => a x (f x)) := by
  refine ⟨ha.cd.clm_apply hf.cd, ha.per.comp₂ hf.per (fun l v => l v), fun x hx hx' => ?_⟩
  filter_upwards [ha.van x hx hx'] with y hy
  rw [hy, zero_apply]

lemma pi {ι : Type*} [Fintype ι] {f : ι → V 4 → E} (hf : ∀ i, S I K (f i)) :
    S I K (fun x i => f i x) := by
  refine ⟨contDiffOn_pi.mpr (fun i => (hf i).cd), PerOn.pi (fun i => (hf i).per),
    fun x hx hx' => ?_⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i, f i y = 0 :=
    eventually_all.mpr fun i => (hf i).van x hx hx'
  exact h.mono fun _ hy => funext hy

lemma sum {ι : Type*} {s : Finset ι} {f : ι → V 4 → E} (hf : ∀ i ∈ s, S I K (f i)) :
    S I K (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E) (I := I) (K := K))
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma comp (hf : S I K f) {g : E → F} (hg : ∀ x ∈ slab I, ContDiffAt ℝ ∞ g (f x)) :
    S I univ (fun x => g (f x)) :=
  mk_univ (fun _ hx => (hg _ hx).comp_contDiffWithinAt _ (hf.cd _ hx)) (hf.per.comp g)

lemma comp₀ (hf : S I K f) {g : E → F} (hg : ∀ x ∈ slab I, ContDiffAt ℝ ∞ g (f x))
    (h0 : g 0 = 0) : S I K (fun x => g (f x)) :=
  (hf.comp hg).of_univ fun x hx hx' =>
    (hf.van x hx hx').mono fun _ hy => (congrArg g hy).trans h0

lemma univ (hf : S I K f) : S I univ f := hf.mono (subset_univ K)

lemma fderiv (hf : S I K f) (hI : IsOpen I) : S I K (fderiv ℝ f) := by
  refine ⟨hf.cd.fderiv_of_isOpen (isOpen_slab hI) (by simp), hf.per.fderiv hI,
    fun x hx hx' => ?_⟩
  have h : f =ᶠ[𝓝 x] (fun _ => 0) := hf.van x hx hx'
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact hy.trans (congrFun (fderiv_fun_const 0) y)

lemma pd (hf : S I K f) (hI : IsOpen I) (i : Fin 4) : S I K (pd i f) :=
  (hf.fderiv hI).clm_apply_left (const _)

lemma grad (hf : S I K f) (hI : IsOpen I) : S I K (grad f) :=
  pi (hf.pd hI)

end S

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
