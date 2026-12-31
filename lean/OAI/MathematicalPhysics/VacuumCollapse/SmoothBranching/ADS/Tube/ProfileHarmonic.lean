module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite harmonic expansions

Pairs `CX E` model complexification. We work with normed fibers
as usual, even though most operations are algebraic. We provide
linearity and bilinearity lemmas for `toll`.

For tube continuation we use a real phase angle assigned additively
on the charge group. The hard profiles of `Seam`, or more generally
profiles including charge zero, give finite sums evaluated by
`sing` (the field version is `perform`). Here we give the generic
pointwise algebra: conjugate symmetry (`Harmonic`, which also
records finite support), modulation and products by convolution.
No freeness of the charges, injectivity of the phase etc. is needed.
In particular the charge type does not need to change when we
truncate the sums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Toll.Tactic

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

variable {E F G : Type}

/-! ## Algebra of pairs -/

/-- Embedding as the real part. -/
def embedC [Zero E] (x : E) : CX E := (x, 0)

/-- Multiplication by i. -/
def rotC [Neg E] (x : CX E) : CX E := (-x.2, x.1)

/-- Complex extension of a CLM. -/
def playC [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) : CX E → CX F := mapC L

/-- Only complexify the second input. -/
def leftC (B : E → F → G) (x : E) (y : CX F) : CX G :=
  mapC (B x) y

/-- Only complexify the first input. -/
def rightC (B : E → F → G) (x : CX E) (y : F) : CX G :=
  mapC (fun z => B z y) x

/-- Extension of a real bilinear map. -/
def biC [Add G] [Sub G] (B : E → F → G) (x : CX E) (y : CX F) : CX G :=
  (B x.1 y.1 - B x.2 y.2, B x.1 y.2 + B x.2 y.1)

/-- Scalar multiplication by a complex number. -/
def scaleC [Add E] [Sub E] [SMul ℝ E] : CX ℝ → CX E → CX E :=
  biC (· • ·)

def unitC (θ : ℝ) : CX ℝ := (Real.cos θ, Real.sin θ)

/-- Modulation by angle θ. -/
def spinC [Add E] [Sub E] [SMul ℝ E] (θ : ℝ) : CX E → CX E :=
  scaleC (unitC θ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {L : E → F} {B : E → F → G}

theorem linearLeft (h : IsBilinearMap ℝ B) (y : F) :
    IsLinearMap ℝ (B · y) :=
  ⟨fun _ _ => h.add_left _ _ y, fun _ _ => h.smul_left _ _ y⟩

theorem linearRight (h : IsBilinearMap ℝ B) (x : E) :
    IsLinearMap ℝ (B x) :=
  ⟨h.add_right x, fun _ _ => h.smul_right _ x _⟩

@[toll_rule]
theorem embedC_lin : IsLinearMap ℝ (embedC (E := E)) :=
  ⟨fun _ _ => Prod.ext rfl (add_zero _).symm, fun _ _ => Prod.ext rfl (smul_zero _).symm⟩

@[toll_rule]
theorem rotC_lin : IsLinearMap ℝ (rotC (E := E)) :=
  ⟨fun _ _ => Prod.ext (neg_add _ _) rfl, fun _ _ => Prod.ext (smul_neg _ _).symm rfl⟩

@[toll_rule]
theorem conjC_lin : IsLinearMap ℝ (conjC (E := E)) :=
  ⟨fun _ _ => Prod.ext rfl (neg_add _ _), fun _ _ => Prod.ext rfl (smul_neg _ _).symm⟩

@[toll_rule]
theorem mapC_lin (h : IsLinearMap ℝ L) : IsLinearMap ℝ (mapC L) :=
  ⟨fun _ _ => Prod.ext (h.map_add _ _) (h.map_add _ _),
    fun _ _ => Prod.ext (h.map_smul _ _) (h.map_smul _ _)⟩

@[toll_rule]
theorem playC_bi {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsBilinearMap ℝ (playC (E := E) (F := F)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
   fun L => (mapC_lin L.isLinear).map_add,
   fun a L => (mapC_lin L.isLinear).map_smul a⟩

@[toll_rule]
theorem leftC_bi (h : IsBilinearMap ℝ B) : IsBilinearMap ℝ (leftC B) :=
  ⟨fun _ _ _ => Prod.ext (h.add_left ..) (h.add_left ..),
   fun _ _ _ => Prod.ext (h.smul_left ..) (h.smul_left ..),
   fun x => (mapC_lin (linearRight h x)).map_add,
   fun a x => (mapC_lin (linearRight h x)).map_smul a⟩

@[toll_rule]
theorem rightC_bi (h : IsBilinearMap ℝ B) : IsBilinearMap ℝ (rightC B) :=
  ⟨fun _ _ y => (mapC_lin (linearLeft h y)).map_add _ _,
   fun _ _ y => (mapC_lin (linearLeft h y)).map_smul _ _,
   fun _ _ _ => Prod.ext (h.add_right ..) (h.add_right ..),
   fun _ _ _ => Prod.ext (h.smul_right ..) (h.smul_right ..)⟩

@[toll_rule]
theorem biC_bi (h : IsBilinearMap ℝ B) : IsBilinearMap ℝ (biC B) := by
  constructor <;> intros <;> apply Prod.ext <;>
    simp [biC, h.add_left, h.add_right, h.smul_left, h.smul_right, smul_sub, smul_add] <;>
    abel

@[toll_rule]
theorem scaleC_bi : IsBilinearMap ℝ (scaleC (E := E)) :=
  biC_bi biSMul

@[toll_rule]
theorem spinC_lin (θ : ℝ) : IsLinearMap ℝ (spinC (E := E) θ) :=
  linearRight scaleC_bi (unitC θ)

/-! ## Complex laws -/

theorem spinC_fst (θ : ℝ) (x : CX E) : (spinC θ x).1 = realMod θ x :=
  rfl

theorem embedC_fst_of_real {x : CX E} (hx : conjC x = x) : embedC x.1 = x := by
  have h : -x.2 = x.2 := congrArg Prod.snd hx
  have : x.2 = 0 :=
    calc
      _ = (1/2:ℝ) • (x.2+x.2) := by module
      _ = 0 := by rw [neg_eq_iff_add_eq_zero.mp h, smul_zero]
  exact Prod.ext rfl this.symm

omit [NormedSpace ℝ E] in
theorem rotC_rot (x : CX E) : rotC (rotC x) = -x := rfl

omit [NormedSpace ℝ E] in
theorem conjC_conj (x : CX E) : conjC (conjC x) = x := Prod.ext rfl (neg_neg _)

omit [NormedSpace ℝ E] in
theorem conjC_rot (x : CX E) : conjC (rotC x) = -rotC (conjC x) := by
  simp [conjC, rotC]

theorem conjC_map (h : IsLinearMap ℝ L) (x : CX E) :
    conjC (mapC L x) = mapC L (conjC x) :=
  Prod.ext rfl (h.map_neg _).symm

theorem rotC_map (h : IsLinearMap ℝ L) (x : CX E) :
    rotC (mapC L x) = mapC L (rotC x) :=
  Prod.ext (h.map_neg _).symm rfl

theorem biC_embed_left (h : IsBilinearMap ℝ B) (x : E) (y : CX F) :
    biC B (embedC x) y = leftC B x y := by
  simp [biC, embedC, leftC, mapC, (linearLeft h _).map_zero]

theorem biC_embed_right (h : IsBilinearMap ℝ B) (x : CX E) (y : F) :
    biC B x (embedC y) = rightC B x y := by
  simp [biC, embedC, rightC, mapC, (linearRight h _).map_zero]

theorem biC_embed (h : IsBilinearMap ℝ B) (x : E) (y : F) :
    biC B (embedC x) (embedC y) = embedC (B x y) := by
  rw [biC_embed_left h]
  exact Prod.ext rfl (linearRight h _).map_zero

theorem conjC_bi (h : IsBilinearMap ℝ B) (x : CX E) (y : CX F) :
    conjC (biC B x y) = biC B (conjC x) (conjC y) := by
  simp [biC, conjC, (linearLeft h _).map_neg, (linearRight h _).map_neg, add_comm]

theorem biC_rot_left (h : IsBilinearMap ℝ B) (x : CX E) (y : CX F) :
    biC B (rotC x) y = rotC (biC B x y) := by
  apply Prod.ext <;> simp [biC, rotC, (linearLeft h _).map_neg] <;> abel

theorem biC_rot_right (h : IsBilinearMap ℝ B) (x : CX E) (y : CX F) :
    biC B x (rotC y) = rotC (biC B x y) := by
  apply Prod.ext <;> simp [biC, rotC, (linearRight h _).map_neg] <;> abel

theorem scaleC_eq (z : CX ℝ) (x : CX E) :
    scaleC z x = z.1 • x + z.2 • rotC x := by
  apply Prod.ext <;> simp [scaleC, biC, rotC, sub_eq_add_neg]

theorem conjC_spin (θ : ℝ) (x : CX E) :
    conjC (spinC θ x) = spinC (-θ) (conjC x) := by
  unfold spinC scaleC
  rw [conjC_bi biSMul]
  simp [conjC, unitC]

theorem spinC_map (h : IsLinearMap ℝ L) (θ : ℝ) (x : CX E) :
    spinC θ (mapC L x) = mapC L (spinC θ x) := by
  simp [spinC, scaleC_eq, (mapC_lin h).map_add, (mapC_lin h).map_smul, rotC_map h]

theorem spinC_zero (x : CX E) : spinC 0 x = x := by
  simp [spinC, scaleC_eq, unitC]

theorem spinC_rot (θ : ℝ) (x : CX E) :
    spinC θ (rotC x) = rotC (spinC θ x) :=
  biC_rot_right biSMul _ _

theorem spinC_add (θ φ : ℝ) (x : CX E) :
    spinC (θ+φ) x = spinC θ (spinC φ x) := by
  simp only [spinC, unitC, scaleC_eq, Real.cos_add, Real.sin_add, rotC_lin.map_add,
    rotC_lin.map_smul, rotC_rot]
  module

theorem spinC_period (θ : ℝ) (k : ℤ) (x : CX E) :
    spinC (θ + k*(2*Real.pi)) x = spinC θ x := by
  simp [spinC, unitC]

theorem biC_spin (h : IsBilinearMap ℝ B) (θ φ : ℝ) (x : CX E) (y : CX F) :
    biC B (spinC θ x) (spinC φ y) = spinC (θ+φ) (biC B x y) := by
  have left (a : ℝ) (x : CX E) (y : CX F) :
      biC B (spinC a x) y = spinC a (biC B x y) := by
    simp [spinC, scaleC_eq, (biC_bi h).add_left, (biC_bi h).smul_left, biC_rot_left h]
  have right (a : ℝ) (x : CX E) (y : CX F) :
      biC B x (spinC a y) = spinC a (biC B x y) := by
    simp [spinC, scaleC_eq, (biC_bi h).add_right, (biC_bi h).smul_right, biC_rot_right h]
  rw [left, right, spinC_add]

/-! ## Harmonic coefficients -/

open Function

variable {K : Type} [AddCommGroup K]

/-- Conjugate symmetric, finitely supported coefficient list.
Includes the zero charge. -/
structure Harmonic (x : K → CX E) : Prop where
  finite : (support x).Finite
  reality (k : K) : x (-k) = conjC (x k)

/-- Real waveform on a charge group with lifted phases. Used with
additive `θ`. -/
def sing (θ : K → ℝ) (x : K → CX E) : E :=
  ∑ᶠ k, realMod (θ k) (x k)

/-- Charge convolution paired by a real bilinear operation. -/
def convolveC (B : E → F → G) (x : K → CX E) (y : K → CX F) : K → CX G :=
  fun k => ∑ᶠ i, biC B (x i) (y (k-i))

theorem lin_finsum {ι E F : Type} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {L : E → F} (h : IsLinearMap ℝ L) {x : ι → E}
    (hx : (support x).Finite) :
    L (∑ᶠ i, x i) = ∑ᶠ i, L (x i) :=
  map_finsum (h.mk' L) hx

variable {x x' : K → CX E} {y : K → CX F}

theorem Harmonic.zero : Harmonic (0 : K → CX E) :=
  ⟨by simp, fun _ => conjC_lin.map_zero.symm⟩

theorem Harmonic.add (hx : Harmonic x) (hx' : Harmonic x') :
    Harmonic (x + x') :=
  ⟨(hx.finite.union hx'.finite).subset (support_add ..), fun k => by
    rw [Pi.add_apply, Pi.add_apply, hx.reality, hx'.reality, conjC_lin.map_add]⟩

theorem Harmonic.neg (hx : Harmonic x) : Harmonic (-x) :=
  ⟨support_neg x ▸ hx.finite, fun k => by
    rw [Pi.neg_apply, Pi.neg_apply, hx.reality]
    exact (conjC_lin.map_neg _).symm⟩

theorem Harmonic.sub (hx : Harmonic x) (hx' : Harmonic x') :
    Harmonic (x - x') := by
  rw [sub_eq_add_neg]; exact hx.add hx'.neg

theorem Harmonic.map (hx : Harmonic x) (h : IsLinearMap ℝ L) :
    Harmonic (mapC L ∘ x) :=
  ⟨hx.finite.subset (support_comp_subset (mapC_lin h).map_zero _), fun k => by
    simp only [comp_apply, hx.reality, conjC_map h]⟩

theorem Harmonic.mean (hx : Harmonic x) : embedC (x 0).1 = x 0 :=
  embedC_fst_of_real (by rw [← hx.reality, neg_zero])

theorem Harmonic.real_sum (hx : Harmonic x) :
    conjC (∑ᶠ k, x k) = ∑ᶠ k, x k :=
  calc
    _ = ∑ᶠ k, conjC (x k) := lin_finsum conjC_lin hx.finite
    _ = ∑ᶠ k, x (-k) := finsum_congr fun k => (hx.reality k).symm
    _ = _ := finsum_comp_equiv (Equiv.neg K)

omit [AddCommGroup K] in
private theorem finite_spin (θ : K → ℝ) (hx : (support x).Finite) :
    (support fun k => spinC (θ k) (x k)).Finite :=
  hx.subset fun k h e => h (by beta_reduce; rw [e, (spinC_lin _).map_zero])

omit [AddCommGroup K] in
theorem sing_fst (θ : K → ℝ) (hx : (support x).Finite) :
    sing θ x = (∑ᶠ k, spinC (θ k) (x k)).1 :=
  (lin_finsum linFst (finite_spin θ hx)).symm

theorem Harmonic.spin (hx : Harmonic x) (θ : K →+ ℝ) :
    Harmonic (fun k => spinC (θ k) (x k)) :=
  ⟨finite_spin _ hx.finite, fun k => by rw [map_neg, hx.reality, conjC_spin]⟩

theorem Harmonic.embed_sing (hx : Harmonic x) (θ : K →+ ℝ) :
    embedC (sing θ x) = ∑ᶠ k, spinC (θ k) (x k) := by
  rw [sing_fst _ hx.finite]
  exact embedC_fst_of_real (hx.spin θ).real_sum

section
omit [AddCommGroup K]

theorem sing_zero (θ : K → ℝ) : sing θ (0 : K → CX E) = 0 := by
  simp [sing, realMod]

theorem sing_add (θ : K → ℝ) (hx : (support x).Finite) (hx' : (support x').Finite) :
    sing θ (x+x') = sing θ x + sing θ x' := by
  rw [sing_fst (x := x+x') _ ((hx.union hx').subset (support_add x x')),
    sing_fst _ hx, sing_fst _ hx']
  simp only [Pi.add_apply, (spinC_lin _).map_add]
  rw [finsum_add_distrib (finite_spin θ hx) (finite_spin θ hx')]
  rfl

theorem sing_map (θ : K → ℝ) (h : IsLinearMap ℝ L) (hx : (support x).Finite) :
    sing θ (mapC L ∘ x) = L (sing θ x) := by
  rw [sing_fst _ (hx.subset (support_comp_subset (mapC_lin h).map_zero x)), sing_fst _ hx]
  simp only [comp_apply, spinC_map h]
  rw [← lin_finsum (mapC_lin h) (finite_spin θ hx)]
  rfl

end

/-! ## Convolution -/

omit [AddCommGroup K] in
private theorem support_biC (h : IsBilinearMap ℝ B) :
    support (fun k => biC B (x k) (y k)) ⊆ support x := by
  intro k hne e
  exact hne (by beta_reduce; rw [e]; exact (linearLeft (biC_bi h) _).map_zero)

omit [AddCommGroup K] in
private theorem support_biC' (h : IsBilinearMap ℝ B) :
    support (fun k => biC B (x k) (y k)) ⊆ support y := by
  intro k hne e
  exact hne (by beta_reduce; rw [e]; exact (linearRight (biC_bi h) _).map_zero)

theorem support_convolveC (h : IsBilinearMap ℝ B) :
    support (convolveC B x y) ⊆ Set.image2 (·+·) (support x) (support y) := by
  intro k hne
  obtain ⟨i, hi⟩ : ∃ i, biC B (x i) (y (k-i)) ≠ 0 := by
    by_contra! hc
    exact hne ((finsum_congr hc).trans finsum_zero)
  have h₁ : x i ≠ 0 := fun e =>
    hi (by rw [e]; exact (linearLeft (biC_bi h) _).map_zero)
  have h₂ : y (k-i) ≠ 0 := fun e =>
    hi (by rw [e]; exact (linearRight (biC_bi h) _).map_zero)
  exact ⟨_, h₁, _, h₂, add_sub_cancel ..⟩

theorem Harmonic.convolve (hx : Harmonic x) (hy : Harmonic y) (h : IsBilinearMap ℝ B) :
    Harmonic (convolveC B x y) := by
  refine ⟨(hx.finite.image2 _ hy.finite).subset (support_convolveC h), fun k => ?_⟩
  unfold convolveC
  rw [lin_finsum conjC_lin (hx.finite.subset (support_biC h)),
    ← finsum_comp_equiv (Equiv.neg K)]
  apply finsum_congr
  intro i
  change biC _ (x (-i)) (y (-k - -i)) = _
  rw [show -k - -i = -(k-i) by abel, hx.reality, hy.reality, conjC_bi h]

theorem convolveC_finset (h : IsBilinearMap ℝ B)
    (s : Finset K) (hx : support x ⊆ s) (y : K → CX F) (k : K) :
    convolveC B x y k = ∑ i ∈ s, biC B (x i) (y (k-i)) :=
  finsum_eq_sum_of_support_subset _ ((support_biC h).trans hx)

theorem sum_convolveC (h : IsBilinearMap ℝ B)
    (hx : (support x).Finite) (hy : (support y).Finite) :
    ∑ᶠ k, convolveC B x y k = biC B (∑ᶠ i, x i) (∑ᶠ j, y j) := by
  let s := hx.toFinset
  have hs : support x ⊆ s := by simp [s]
  simp only [convolveC_finset h s hs]
  have aux (i) : (support (fun k => biC B (x i) (y (k-i)))).Finite :=
    (hy.preimage (Equiv.subRight i).injective.injOn).subset (support_biC' h)
  have d (i) : ∑ᶠ k, biC B (x i) (y (k-i)) = biC B (x i) (∑ᶠ j, y j) := by
    rw [lin_finsum (linearRight (biC_bi h) _) hy]
    exact finsum_comp_equiv (f := fun k => biC B (x i) (y k)) (Equiv.subRight i)
  rw [finsum_sum_comm _ _ (fun i _ => aux i), lin_finsum (linearLeft (biC_bi h) _) hx]
  rw [finsum_eq_sum_of_support_subset _ ((support_biC h).trans hs)]
  exact Finset.sum_congr rfl fun i _ => d i

theorem spin_convolveC (θ : K →+ ℝ) (h : IsBilinearMap ℝ B)
    (hx : (support x).Finite) (y : K → CX F) (k : K) :
    spinC (θ k) (convolveC B x y k) =
      convolveC B (fun i => spinC (θ i) (x i)) (fun j => spinC (θ j) (y j)) k := by
  unfold convolveC
  rw [lin_finsum (spinC_lin _) (hx.subset (support_biC h))]
  exact finsum_congr fun i => by rw [biC_spin h, ← map_add, add_sub_cancel]

theorem sing_convolveC (θ : K →+ ℝ) (h : IsBilinearMap ℝ B)
    (hx : Harmonic x) (hy : Harmonic y) :
    sing θ (convolveC B x y) = B (sing θ x) (sing θ y) := by
  rw [sing_fst _ (hx.convolve hy h).finite]
  simp only [spin_convolveC θ h hx.finite]
  rw [sum_convolveC h (hx.spin θ).finite (hy.spin θ).finite,
    ← hx.embed_sing θ, ← hy.embed_sing θ, biC_embed h]
  rfl

/-! ## Calculus with unit factors -/

theorem norm_unitC_le (θ : ℝ) : ‖unitC θ‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)

theorem cd_unitC : ContDiff ℝ ∞ unitC :=
  Real.contDiff_cos.prodMk Real.contDiff_sin

theorem fderiv_unitC (θ h : ℝ) :
    fderiv ℝ unitC θ h = h • rotC (unitC θ) := by
  have d := ((Real.hasDerivAt_cos θ).hasFDerivAt.prodMk
    (Real.hasDerivAt_sin θ).hasFDerivAt).fderiv
  exact DFunLike.congr_fun d h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pd_unitC {θ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (d : DifferentiableAt ℝ θ x) (i : ι) :
    pd i (unitC ∘ θ) x = pd i θ x • rotC (unitC (θ x)) := by
  rw [pd_comp ((cd_unitC.differentiable (by simp)) _) d, fderiv_unitC]

theorem pd_spinC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {θ : (ι → ℝ) → ℝ} {f : (ι → ℝ) → CX E} {x : ι → ℝ}
    (d : DifferentiableAt ℝ θ x) (e : DifferentiableAt ℝ f x) (i : ι) :
    pd i (fun z => spinC (θ z) (f z)) x =
      spinC (θ x) (pd i f x + pd i θ x • rotC (f x)) := by
  have u := ((cd_unitC.differentiable (by simp)) _).comp x d
  calc
    _ = scaleC (pd i (unitC ∘ θ) x) (f x) + spinC (θ x) (pd i f x) :=
      pd_bilinear scaleC_bi.toContinuousBilinearMap u e
    _ = _ := by
      rw [pd_unitC d, scaleC_bi.smul_left, (spinC_lin _).map_add,
        (spinC_lin _).map_smul, spinC_rot, add_comm]
      congr 2
      exact biC_rot_left biSMul _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
