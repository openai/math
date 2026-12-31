module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeDefs
import OAI.MathematicalPhysics.NewtonianGravity.One.Refine
import OAI.MathematicalPhysics.NewtonianGravity.One.Lie
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Graphs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Periods with common modes

Paper I §§B.2 and M. We align modes for arbitrarily prescribed
sufficiently large gains in both units (for the final theorem these
must be NC constants; the alphabet is finite nonempty). We use

* a short palindrome, and a long one (the same tour, stretched),
* spectral alignment by small symplectic corrections on both sides,
* for a prescribed starting leaf, cutting the short palindrome
  and realizing the corrections from the two sides of the cut.

This leaves submersive chunks for generic refinement.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter RowEnd
open scoped Topology FastNormed FastBox FastBoxCLM FastRow
variable {p : ℕ}

/-!
## Spectral alignment

Paper I periods with common modes. Limit and two-sided adjustment of
the product of two palindromes, before moving the cut. We may take
both palindromes the same (apart from scaling the second one). Limit
spectrum by positivity as in §B.2. As in periods with common modes,
use both left and right multiplications by small symplectic corrections.
Here we do not need a simple limiting spectrum or to continue eigenlines:
adjust frames separately on the two sides. See `align`.
-/

namespace Spectral
open ContinuousLinearMap
open scoped RealInnerProductSpace

local notation "Row" => SiteRow (Fin p)

/-- Two-palindrome product, before moving the cut. Here x,y are total
*inverse* length and speed gains. The second palindrome is scaled
in duration by z/x; we keep this matrix defined in the limit x=y=0. -/
def kernel (S : RowEnd p) (z x y : ℝ) : RowEnd p :=
  SiteRow.scale z y * S * SiteRow.scale (x / z) 1 * S

/-! ### Positivity via the action identity -/

local notation "H" => (inl ℝ (V p) (V p))
local notation "J" => (inr ℝ (V p) (V p))
local notation "rev" => (SiteRow.rev : RowEnd p)

def B (S : RowEnd p) : V p →L[ℝ] V p := fst ℝ _ _ ∘L S ∘L J
def C (S : RowEnd p) : V p →L[ℝ] V p := snd ℝ _ _ ∘L S ∘L H

structure SPD (D : V p →L[ℝ] V p) : Prop where
  symm (x y) : ⟪x, D y⟫ = ⟪y, D x⟫
  pos {x} : x ≠ 0 → 0 < ⟪x, D x⟫

variable {S : RowEnd p}

lemma positive (hS : S.Pal) : SPD (B S) ∧ SPD (C S) := by
  obtain ⟨T, hT, hi, h⟩ := hS.2.2
  have polar (x y : Row) :
      ⟪x.1, (S y).2⟫ + ⟪(S y).1, x.2⟫ =
        ⟪(T x).1, (T y).2⟫ + ⟪(T y).1, (T x).2⟫ := by
    have he : Ω p (rev x) (S y) = -Ω p (T x) (rev (T y)) := by
      rw [h, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, multiplies_rev,
        neg_one_mul, ← hT, hT.isInvertible.self_apply_inverse]
    rw [add_comm _ ⟪(T y).1, (T x).2⟫]
    simpa only [Ω, SiteRow.omega, Symp.canon_apply, SiteRow.rev_apply, inner_neg_right,
      neg_sub, sub_neg_eq_add] using he
  have aux (D : V p →L[ℝ] V p) (f : V p → Row)
      (nz : ∀ x, x ≠ 0 → f x ≠ 0) (null : ∀ x, phi (f x) = 0)
      (pair : ∀ x y, ⟪x, D y⟫ = ⟪(f x).1, (S (f y)).2⟫ + ⟪(S (f y)).1, (f x).2⟫) :
      SPD D := by
    refine ⟨fun x y => ?_, fun {x} hx => ?_⟩
    · rw [pair, pair, polar, polar, add_comm]
    · rw [pair, polar]
      have hp : 0 < phi (T (f x)) := (null x ▸ hi _ (nz x hx))
      exact add_pos hp hp
  exact ⟨aux _ (fun x => (0,x)) (by simp) (by simp [phi]) (by simp [B, real_inner_comm]),
    aux _ (fun x => (x,0)) (by simp) (by simp [phi]) (by simp [C])⟩

/-! ### Diagonalization in the C metric -/

lemma eigenbasis {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (g : InnerProductSpace.Core ℝ E) (hd : Module.finrank ℝ E = p)
    (L : E →ₗ[ℝ] E) (hs : ∀ x y, g.inner (L x) y = g.inner x (L y))
    (hp : ∀ x, x ≠ 0 → 0 < g.inner (L x) x) :
    ∃ (a : Fin p → ℝ) (U : V p →ₗ[ℝ] E), (∀ i, 0 < a i) ∧ Antitone a ∧
      (∀ x y, g.inner (U x) (U y) = ⟪x,y⟫) ∧
      ∀ x, L (U x) = U (diagBlock a x) := by
  let := g.toNormedAddCommGroup
  let := InnerProductSpace.ofCore g.toCore
  have h : L.IsSymmetric := hs
  let b := h.eigenvectorBasis hd
  refine ⟨_, b.repr.symm.toLinearEquiv.toLinearMap, fun i => ?_, h.eigenvalues_antitone hd,
    b.repr.symm.inner_map_map, fun x => ?_⟩
  · have hpos : 0 < ⟪L (b i), b i⟫ := hp _ (b.orthonormal.ne_zero i)
    rw [h.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.norm_eq_one] at hpos
    simpa using hpos
  · apply b.repr.injective
    change b.repr (L (b.repr.symm x)) = b.repr (b.repr.symm _)
    ext i
    rw [h.eigenvectorBasis_apply_self_apply, b.repr.apply_symm_apply, b.repr.apply_symm_apply,
      diagBlock_apply]
    rfl

/-- Diagonalize BC in a C-orthonormal basis and scale to top eigenvalue 1. -/
lemma product_basis [NeZero p] {b c : V p →L[ℝ] V p} (hb : SPD b) (hc : SPD c) :
    ∃ (z : ℝ) (d : Fin p → ℝ) (U : V p →L[ℝ] V p), 0 < z ∧ d 0 = 1 ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧
      (∀ x y, ⟪U x, c (U y)⟫ = ⟪x,y⟫) ∧
      ∀ x, z • b (c (U x)) = U (diagBlock d x) := by
  let g : InnerProductSpace.Core ℝ (V p) := {
    inner x y := ⟪x, c y⟫
    conj_inner_symm _ _ := hc.symm ..
    re_inner_nonneg x := by
      change 0 ≤ ⟪x, c x⟫
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      exact (hc.pos hx).le
    add_left x y z := inner_add_left ..
    smul_left x y r := inner_smul_left ..
    definite x hx := by_contra fun h => (hc.pos h).ne' hx
  }
  obtain ⟨a, U, ha, hanti, hU, he⟩ := eigenbasis (p := p) g (by simp [V])
    (b * c).toLinearMap (by
      intro x y
      change ⟪b (c x), c y⟫ = ⟪x, c (b (c y))⟫
      rw [real_inner_comm, hb.symm, hc.symm x, real_inner_comm]) (by
      intro x hx
      have hn : c x ≠ 0 := fun h => (hc.pos hx).ne' (by rw [h, inner_zero_right])
      change 0 < ⟪b (c x), c x⟫
      rw [real_inner_comm]
      exact hb.pos hn)
  let z := (a 0)⁻¹
  have hz : 0 < z := inv_pos.mpr (ha 0)
  refine ⟨z, fun i => z * a i, U.toContinuousLinearMap, hz, inv_mul_cancel₀ (ha 0).ne',
    fun i => mul_pos hz (ha i), fun i j h => mul_le_mul_of_nonneg_left (hanti h) hz.le,
    hU, fun x => ?_⟩
  change z • (b * c).toLinearMap (U x) = U _
  rw [he, ← map_smul]
  congr 1
  ext
  rw [PiLp.smul_apply, diagBlock_apply, diagBlock_apply, smul_eq_mul, mul_assoc]

/-! ### Symplectic frames for the limit -/

local notation "Cols" => V p →L[ℝ] Row

structure Pairing (E F : Cols) : Prop where
  left (x y) : Ω p (E x) (E y) = 0
  right (x y) : Ω p (F x) (F y) = 0
  mixed (x y) : Ω p (E x) (F y) = ⟪x,y⟫

variable {E F : V p →L[ℝ] SiteRow (Fin p)}

lemma Pairing.symplectic (h : Pairing E F) : Symplectic (E.coprod F) := by
  intro x y
  rw [coprod_apply, coprod_apply, map_add (Ω p), add_apply, map_add, map_add, h.left, h.right,
    zero_add, add_zero, isSymp.skew (F x.2), h.mixed, h.mixed]
  rfl

structure Limit (K : RowEnd p) (d : Fin p → ℝ) (E F : Cols) : Prop extends Pairing E F where
  pos (i) : 0 < d i
  leading (x) : K (E x) = E (diagBlock d x)
  trailing (y) : K (F y) = 0

lemma kernel_zero_apply (z : ℝ) (r : Row) :
    kernel S z 0 0 r = H (z • B S (S r).2) := by
  simp [kernel, mul_apply_eq_comp, SiteRow.scale_apply, B]

lemma limit_exists [NeZero p] (hS : S.Pal) :
    ∃ (z : ℝ) (d : Fin p → ℝ) (E F : Cols), 0 < z ∧ d 0 = 1 ∧ Antitone d ∧
      Limit (kernel S z 0 0) d E F := by
  obtain ⟨hb, hc⟩ := positive hS
  obtain ⟨z, d, U, hz, h0, hp, ha, hu, he⟩ := product_basis hb hc
  let e := H ∘L U
  let f := S.inverse ∘L H ∘L (-U)
  have sf (y) : S (f y) = H (-(U y)) := hS.1.isInvertible.self_apply_inverse _
  refine ⟨z, d, e, f, hz, h0, ha, ⟨⟨?_, ?_, ?_⟩, hp, ?_, ?_⟩⟩
  · simp [e, Ω, SiteRow.omega, Symp.canon_apply]
  · intro x y
    rw [← hS.1, sf, sf]
    simp [Ω, SiteRow.omega, Symp.canon_apply]
  · intro x y
    rw [← hS.1, sf]
    simpa [e, Ω, SiteRow.omega, Symp.canon_apply, C] using
      ((hu y x).trans (real_inner_comm x y))
  · intro x
    rw [kernel_zero_apply]
    exact congrArg H (he x)
  · intro y
    simp [kernel_zero_apply, sf]

/-! ### Aligning to a nearby diagonal with small two-sided corrections

Rather than following eigenlines we perturb the input and output frames
separately. Write `E,F` for the limiting symplectic frame, and `q` for
target rates near the nonzero diagonal cluster. For perturbed matrix M
and its symplectic adjoint #M we use these frames:
* input `E, #M F u q⁻¹`
* output `M E q⁻¹, F u`

Here u normalizes the output pairing. By adjunction this same choice works
for input. Both frames tend to (E,F), since in the limit M scales E and
#M scales F. This avoids needing simple spectrum or estimates for M⁻¹.
-/

namespace Limit

variable {K : RowEnd p} {d : Fin p → ℝ}

local notation "adj" => Symp.spAdj (Ω p) (Ω p)

lemma adj_trailing (h : Limit K d E F) (x) :
    adj K (F x) = F (diagBlock d x) := by
  refine isSymp.ext_left fun r => ?_
  obtain ⟨r, rfl⟩ := h.toPairing.symplectic.isInvertible.surjective r
  rw [isSymp.spAdj_right isSymp.skew, coprod_apply, map_add K, h.leading, h.trailing,
    add_zero, h.mixed, map_add, add_apply, h.right, add_zero, h.mixed]
  simp only [PiLp.inner_apply, Real.inner_apply, diagBlock_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma adj_mul {M : RowEnd p} {χ} (hm : M.Multiplies χ) (hχ : χ ≠ 0) (v) :
    M (adj M v) = χ • v := by
  refine isSymp.ext_left fun r => ?_
  obtain ⟨r, rfl⟩ := (hm.isInvertible hχ).surjective r
  rw [hm, isSymp.spAdj_right isSymp.skew, map_smul]
  rfl

lemma map_frames {M : RowEnd p} {χ} {A B : Cols} {q : Fin p → ℝ}
    (hm : M.Multiplies χ) (hχ : χ ≠ 0) (hq : ∀ i, 0 < q i)
    (hout : Symplectic (A.coprod B)) (ha : A = M ∘L E ∘L diagBlock q⁻¹) :
    let P := E.coprod (adj M ∘L B ∘L diagBlock q⁻¹)
    Symplectic P ∧ M * P = A.coprod B * diag q (fun i => χ / q i) := by
  intro P
  let D := diag q (fun i => χ / q i)
  have hd : D.Multiplies χ := multiplies_diag _ _ fun i => mul_div_cancel₀ χ (hq i).ne'
  have he (r) : M (P r) = A.coprod B (D r) := by
    simp only [ha, P, D, coprod_apply, comp_apply, diag_apply, map_add, adj_mul hm hχ]
    rw [show diagBlock q⁻¹ (diagBlock q r.1) = r.1 by
      ext i; exact inv_mul_cancel_left₀ (hq i).ne' _]
    congr 1
    rw [← map_smul]
    congr 1
    ext
    rw [PiLp.smul_apply, diagBlock_apply, diagBlock_apply, Pi.inv_apply, div_eq_mul_inv,
      smul_eq_mul, mul_assoc]
  refine ⟨fun r s => mul_left_cancel₀ hχ ?_, ContinuousLinearMap.ext he⟩
  rw [← hm, he, he, hout, hd]

lemma cont_coprod {X : Type} [TopologicalSpace X] {A B : X → (V p →L[ℝ] Row)} {x}
    (ha : ContinuousAt A x) (hb : ContinuousAt B x) :
    ContinuousAt (fun y => (A y).coprod (B y)) x := by
  have h (y) : (A y).coprod (B y) = A y ∘L fst ℝ _ _ + B y ∘L snd ℝ _ _ :=
    ContinuousLinearMap.ext fun _ => rfl
  simp only [h]
  exact (ha.clm_comp continuousAt_const).add (hb.clm_comp continuousAt_const)

lemma frames (h : Limit K d E F) {U} (hu : U ∈ 𝓝 (E.coprod F)) :
    ∀ᶠ t in 𝓝 (d, K), ∀ χ : ℝ, t.2.Multiplies χ → χ ≠ 0 →
    ∃ P ∈ U, ∃ Q ∈ U, Symplectic P ∧ Symplectic Q ∧
      t.2 * P = Q * diag t.1 (fun i => χ / t.1 i) := by
  let D (t : (Fin p → ℝ) × RowEnd p) := diagBlock t.1⁻¹
  have coord (i) : ContDiffAt ℝ 0 (fun t => t.1 i) (d, K) :=
    contDiffAt_pi.mp (show ContDiffAt ℝ 0 Prod.fst (d, K) from contDiffAt_fst) i
  have hd : ContDiffAt ℝ 0 D (d, K) :=
    diagBlockL.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i =>
      (coord i).inv (h.pos i).ne')
  have hd0 (x) : diagBlock d (D (d, K) x) = x := by
    ext i; exact mul_inv_cancel_left₀ (h.pos i).ne' _
  let A := fun t : (Fin p → ℝ) × RowEnd p => t.2 ∘L E ∘L D t
  have ha : ContDiffAt ℝ 0 A (d, K) :=
    contDiffAt_snd.clm_comp (contDiffAt_const.clm_comp hd)
  have ha0 : A (d, K) = E := by
    refine ContinuousLinearMap.ext fun x => ?_
    change K (E (D (d, K) x)) = _
    rw [h.leading, hd0]
  obtain ⟨u, hdu, hu0, he⟩ := Symp.exists_dual_adjust (Ω := Ω p) ha
    (contDiffAt_const (c := F)) (by rw [ha0]; exact h.mixed)
  let B := fun t => F ∘L u t
  have hb : ContinuousAt B (d, K) := continuousAt_const.clm_comp hdu.continuousAt
  have hb0 : B (d, K) = F := by unfold B; rw [hu0]; rfl
  let C := fun t : (Fin p → ℝ) × RowEnd p => adj t.2 ∘L B t ∘L D t
  have hadj : ContinuousAt (fun t => adj t.2) (d, K) :=
    (Symp.spAdjL _ _).continuous.continuousAt.comp continuousAt_snd
  have hc : ContinuousAt C (d, K) := hadj.clm_comp (hb.clm_comp hd.continuousAt)
  have hc0 : C (d, K) = F := by
    refine ContinuousLinearMap.ext fun x => ?_
    change adj K (B (d, K) (D (d, K) x)) = _
    rw [hb0, h.adj_trailing, hd0]
  have hin := cont_coprod (continuousAt_const (y := E)) hc
  have hout := cont_coprod ha.continuousAt hb
  have hq : ∀ᶠ t in 𝓝 (d, K), ∀ i, 0 < t.1 i := eventually_all.mpr fun i =>
    (coord i).continuousAt.eventually (eventually_gt_nhds (h.pos i))
  filter_upwards [hin (show U ∈ 𝓝 _ by dsimp only; rwa [hc0]),
    hout (show U ∈ 𝓝 _ by dsimp only; rwa [ha0, hb0]), hq, he] with t hp hq' hpos hmixed χ hm hχ
  have pair : Pairing (A t) (B t) := by
    refine ⟨fun x y => ?_, fun _ _ => h.right .., hmixed⟩
    simp only [A, comp_apply]
    rw [hm, h.left, mul_zero]
  have result := map_frames (E := E) hm hχ hpos pair.symplectic rfl
  exact ⟨E.coprod (C t), hp, (A t).coprod (B t), hq', result.1, pair.symplectic, result.2⟩

lemma adjust (h : Limit K d E F) {W} (hw : W ∈ 𝓝 (1 : RowEnd p)) :
    let b : RowEnd p := E.coprod F
    ∀ᶠ t in 𝓝 (d, K), ∀ χ : ℝ, t.2.Multiplies χ → χ ≠ 0 →
    ∃ L ∈ W, ∃ R ∈ W, L.Symplectic ∧ R.Symplectic ∧
      L * t.2 * R = b * diag t.1 (fun i => χ / t.1 i) * b.inverse := by
  intro b
  have hb : b.Symplectic := h.toPairing.symplectic
  have hi : b.IsInvertible := hb.isInvertible
  rw [← self_inverse hi] at hw
  have hu : {P : RowEnd p | P * b.inverse ∈ W ∧ b * P.inverse ∈ W} ∈ 𝓝 b :=
    inter_mem ((continuousAt_id.mul continuousAt_const) hw)
      ((continuousAt_const.mul (hi.contDiffAt_map_inverse (n := 0)).continuousAt) hw)
  filter_upwards [h.frames hu] with t ht χ hm hχ
  obtain ⟨P, hp, Q, hq, hP, hQ, he⟩ := ht χ hm hχ
  refine ⟨_, hq.2, _, hp.1, hb.mul hQ.inverse, hP.mul hb.inverse, ?_⟩
  rw [← mul_assoc, mul_assoc _ _ P, he, mul_assoc b Q.inverse, inverse_self_mul hQ.isInvertible]

end Limit

lemma continuous_kernel (S : RowEnd p) (z) : Continuous (Function.uncurry (kernel S z)) := by
  have hs {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => SiteRow.scale (f t) (g t) : ℝ × ℝ → RowEnd p) := by
    refine continuous_clm_apply.mpr fun x => ?_
    simp only [SiteRow.scale_apply]
    exact (hf.smul continuous_const).prodMk (hg.smul continuous_const)
  exact (((hs continuous_const continuous_snd).mul continuous_const).mul
    (hs (continuous_fst.div_const z) continuous_const)).mul continuous_const

lemma multiplies_kernel (hS : S.Symplectic) {z} (hz : 0 < z) (x y : ℝ) :
    (kernel S z x y).Multiplies (x * y) := by
  rw [show x*y = (z*y) * 1 * (x/z*1) * 1 by field_simp]
  exact (((multiplies_scale _ _).mul hS.multiplies).mul (multiplies_scale _ _)).mul hS.multiplies

/-- Two-sided alignment. Choose the limiting rates and frame. Then for
nearby target rates, and sufficiently small nonzero inverse gains, we can
make the matrix exactly diagonal in that frame, by symplectic left and
right factors in a given neighborhood of identity. -/
theorem align [NeZero p] (hS : S.Pal) :
    ∃ (z : ℝ) (d : Fin p → ℝ) (b : RowEnd p), 0 < z ∧ d 0 = 1 ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧ b.Symplectic ∧
      ∀ W ∈ 𝓝 (1 : RowEnd p), ∀ᶠ q in 𝓝 d, ∀ᶠ t in 𝓝 ((0,0) : ℝ × ℝ),
        t.1 * t.2 ≠ 0 → ∃ L ∈ W, ∃ R ∈ W, L.Symplectic ∧ R.Symplectic ∧
          L * kernel S z t.1 t.2 * R = b * diag q (fun i => t.1 * t.2 / q i) * b.inverse := by
  obtain ⟨z, d, E, F, hz, h0, ha, h⟩ := limit_exists hS
  refine ⟨z, d, _, hz, h0, h.pos, ha, h.toPairing.symplectic, fun W hw => ?_⟩
  have he := h.adjust hw
  dsimp only at he
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with q hq
  filter_upwards [((continuous_kernel S z).continuousAt (x := (0,0))).eventually hq]
    with t ht
  exact ht _ (multiplies_kernel hS.1 hz _ _)

end Spectral

/-! ## Realizing the period -/

open NC
open scoped FastCoord

/-! ### Rate choice -/

lemma choose_rates [NeZero p] {d : Fin p → ℝ}
    (h0 : d 0 = 1) (hd : ∀ i, 0 < d i) (hanti : Antitone d)
    {Q : (Fin p → ℝ) → Prop} (hq : ∀ᶠ q in 𝓝 d, Q q) :
    ∃ q, Rates q ∧ NCConst q ∧ Q q := by
  let v (ε : ℝ) (i : Fin p) := d i - ε * i.val
  have hv : Tendsto v (𝓝[>] 0) (𝓝 d) := by
    have h : Continuous v :=
      continuous_pi fun i => continuous_const.sub (continuous_id.mul continuous_const)
    simpa only [show v 0 = d by ext; simp [v]] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hc (i) : Continuous (fun q : Fin p → ℝ => q i) := continuous_apply i
  have hgood : ∀ᶠ q in 𝓝 d, Q q ∧ ∀ i, 0 < q i :=
    hq.and (eventually_all.mpr fun i =>
      ((hc i).tendsto d).eventually (lt_mem_nhds (hd i)))
  obtain ⟨ε, hε, hv⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
      (hv.eventually (eventually_eventually_nhds.mpr hgood))).exists
  have hstrict : ∀ᶠ q in 𝓝 (v ε), ∀ i j, i < j → q j < q i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => (isOpen_lt (hc j)
        (hc i)).mem_nhds ?_
    exact add_lt_add_of_le_of_lt (hanti hij.le)
      (neg_lt_neg (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hε))
  let f (x : Fin p → ℝ) (i : Fin p) := x i - (x 0 - 1)
  have hf : Tendsto f (𝓝 (v ε)) (𝓝 (v ε)) := by
    have h : Continuous f :=
      continuous_pi fun i => (hc i).sub ((hc 0).sub continuous_const)
    simpa only [show f (v ε) = v ε by ext; simp [f, v, h0]] using h.tendsto (v ε)
  have hn := mem_closure_iff_frequently.mp (dense_ncConst _ (v ε))
  obtain ⟨x, hx, ⟨hq, hp⟩, hs⟩ := (hn.and_eventually (hf.eventually (hv.and hstrict))).exists
  refine ⟨f x, ⟨sub_sub_cancel _ _, hp, fun {i j} => hs i j⟩, ?_, hq⟩
  change NCConst x at hx
  unfold f
  nc [hx]

/-! ### Gains and spectral preparation -/

namespace Gain

lemma threshold {Q : Gain → Prop} (h : ∀ᶠ g in atTop, Q g) :
    ∀ᶠ C in atTop, ∀ g : Gain, C < g.1 → C < g.2 → Q g := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop a.1, eventually_ge_atTop a.2] with C h₁ h₂ g hg hg'
  exact ha _ ⟨h₁.trans hg.le, h₂.trans hg'.le⟩

lemma eventually_positive : ∀ᶠ g : Gain in atTop, g.Pos := by
  filter_upwards [eventually_ge_atTop (1 : Gain)] with g hg
  exact ⟨zero_lt_one.trans_le hg.1, zero_lt_one.trans_le hg.2⟩

lemma inv_pow_limit {P : ℕ} (hp : 0 < P) :
    Tendsto (fun g : Gain => (g^P)⁻¹) atTop (𝓝 ((0, 0) : Gain)) := by
  have hf : Tendsto (fun x : ℝ => (x^P)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hp.ne')
  have h₁ : Tendsto (fun g : Gain => g.1) atTop atTop :=
    tendsto_atTop.2 fun x => (eventually_ge_atTop ((x, x) : Gain)).mono fun _ h => h.1
  have h₂ : Tendsto (fun g : Gain => g.2) atTop atTop :=
    tendsto_atTop.2 fun x => (eventually_ge_atTop ((x, x) : Gain)).mono fun _ h => h.2
  exact (hf.comp h₁).prodMk_nhds (hf.comp h₂)

lemma gap [NeZero p] {r : Fin p → ℝ} (hr : Rates r) {P : ℕ} (hp : 0 < P) :
    ∀ᶠ g : Gain in atTop, ∀ i, g.multiplier ^ P < r i ^ 2 := by
  have h := inv_pow_limit hp
  have hm : Tendsto (fun g : Gain => g.multiplier ^ P) atTop (𝓝 0) := by
    simp only [← multiplier_pow]
    rw [← zero_mul (0 : ℝ)]
    exact h.fst_nhds.mul h.snd_nhds
  exact eventually_all.mpr fun i => hm.eventually (gt_mem_nhds (pow_pos (hr.pos i) _))

end Gain

def core (S : RowEnd p) (z : ℝ) (g : Gain) :=
  convertUnits g * S.stretch (z*g.1) * S

lemma kernel_eq (S : RowEnd p) (z : ℝ) {g : Gain} (hg : g.Pos) :
    Spectral.kernel S z g.1⁻¹ g.2⁻¹ = core S z g := by
  have he : convertUnits g * SiteRow.scale (z * g.1) 1 =
      (SiteRow.scale z g.2⁻¹ : RowEnd p) := by
    apply ContinuousLinearMap.ext; intro x
    rw [convertUnits, mul_apply_eq_comp, SiteRow.scale_scale,
        mul_comm z, inv_mul_cancel_left₀ hg.1.ne', mul_one]
  rw [Spectral.kernel, core, RowEnd.stretch, ← mul_assoc, ← mul_assoc, he, mul_inv_rev,
    div_eq_mul_inv]

def Correctable (S : RowEnd p) (z : ℝ) (g : Gain)
    (q : Fin p → ℝ) (b : RowEnd p) (W : Set (RowEnd p)) : Prop :=
  ∃ L ∈ W, ∃ R ∈ W, L.Symplectic ∧ R.Symplectic ∧
    L * core S z g * R = b.target q g.multiplier

def Prepared (P : ℕ) (S : RowEnd p) (z : ℝ) (d : Fin p → ℝ) (b : RowEnd p) : Prop :=
  ∀ W ∈ 𝓝 (1 : RowEnd p), ∀ᶠ q in 𝓝 d, ∀ᶠ g : Gain in atTop,
    Correctable S z (g^P) q b W

lemma prepare [NeZero p] {S : RowEnd p} (h : S.Pal) {P : ℕ} (hp : 0 < P) :
    ∃ z d b, Prepared P S z d b ∧ 0 < z ∧ d 0 = 1 ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧ b.Symplectic := by
  obtain ⟨z, d, b, hz, h₀, hd, hanti, hb, ha⟩ := Spectral.align h
  refine ⟨z, d, b, fun W hw => (ha W hw).mono fun q hq => ?_, hz, h₀, hd, hanti, hb⟩
  filter_upwards [Gain.eventually_positive, (Gain.inv_pow_limit hp).eventually hq] with g hg h
  obtain ⟨L, hL, R, hR, hl, hr, e⟩ := h (hg.pow P).multiplier_pos.ne'
  refine ⟨L, hL, R, hR, hl, hr, ?_⟩
  rw [← kernel_eq _ _ (hg.pow P)]
  exact e

/-! ### Realization at a cut -/

namespace Tour
variable {S A B : Tour p} {m : Mass (SplitIx p)} {j : Fin p}

/-- Ability on both sides of the cut to insert small corrections
(at the start of S). -/
def Flex (S A B : Tour p) (m : Mass (SplitIx p)) (W : Set (RowEnd p)) : Prop :=
  (∀ L ∈ W, L.Symplectic →
    ∃ u, A.r.Strong m 1 u ∧ A.r.total m 1 u = A.mat m * L) ∧
  (∀ R ∈ W, R.Symplectic →
    ∃ t, B.r.Strong m 1 t ∧
        B.r.total m 1 t = S.mat m * R * (A.mat m).inverse)

lemma Cut.flex (h : Cut m S j A B) (hm : m.Pos) :
    ∃ W ∈ 𝓝 (1 : RowEnd p), Flex S A B m W := by
  have ha := A.symplectic hm
  have hL : Tendsto (fun L => A.mat m * L) (𝓝 1) (𝓝 (A.mat m)) := by
    have hc : Continuous (fun L : RowEnd p => A.mat m * L) :=
      continuous_const.clm_comp continuous_id
    simpa only [mul_one] using hc.tendsto 1
  have hR : Tendsto (fun R => S.mat m * R * (A.mat m).inverse) (𝓝 1) (𝓝 (B.mat m)) := by
    have hc : Continuous (fun R : RowEnd p => S.mat m * R * (A.mat m).inverse) :=
      (continuous_const.clm_comp continuous_id).clm_comp continuous_const
    have e : S.mat m * 1 * (A.mat m).inverse = B.mat m := by
      rw [mul_one, h.factor, mul_assoc, self_inverse ha.isInvertible, mul_one]
    simpa only [e] using hc.tendsto 1
  refine ⟨_, (hL.eventually (h.fullA.realize hm)).and (hR.eventually (h.fullB.realize hm)),
    fun L hL hs => hL.1 (ha.mul hs),
    fun R hR hs => hR.2 (((S.symplectic hm).mul hs).mul ha.inverse)⟩

-- Two chunks: B followed by a stretch of S; then A.
lemma Flex.aligned {W : Set (RowEnd p)} {z : ℝ} {g : Gain}
    {q : Fin p → ℝ} {b : RowEnd p}
    (h : Flex S A B m W) (hm : m.Pos) (hz : 0 < z) (hg : g.Pos)
    (hc : Correctable (S.mat m) z (g^(B.len+S.len+A.len)) q b W) :
    (B.r.append S.r).Aligned A.r m g q (A.mat m * b) := by
  obtain ⟨L, hL, R, hR, hs, hs', e⟩ := hc
  obtain ⟨u, hu, eu⟩ := h.1 L hL hs
  obtain ⟨t, ht, et⟩ := h.2 R hR hs'
  obtain ⟨v, hv, ev⟩ := S.stretch hm (mul_pos hz (hg.pow (B.len+S.len+A.len)).1)
  have hp := ht.append hm Gain.pos_one S.r hv
  obtain ⟨t', u', ht', hu', ep⟩ := hp.pair hu hm hg
  refine ⟨t', u', ht', hu', ?_⟩
  rw [ep, Route.total_append, eu, et, ev, target_mul (A.symplectic hm).isInvertible,
    ← Gain.multiplier_pow, ← e, core]
  simp only [mul_assoc]

end Tour

/-! ### Conclusion -/

variable [NeZero p] {m : Mass (SplitIx p)}

/-- Desired periods for a given leaf, above a threshold. -/
def Periods (P : ℕ) (m : Mass (SplitIx p)) (j : Fin p) (q : Fin p → ℝ) (C : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (gain : A → Gain),
    (∀ a, C < (gain a).1) → (∀ a, C < (gain a).2) →
    (∀ a, NCConst (gain a)) →
    ∃ M : HalfModes p P A,
      M.gain = gain ∧ M.rate = q ∧ M.route.Starts j ∧ M.Regular m

lemma periods_of_aligned {P Q : ℕ} {r : Route p P} {s : Route p Q}
    {j : Fin p} {q : Fin p → ℝ} {b : RowEnd p}
    (hp : 2 ≤ p) (hm : m.Pos)
    (h₁ : r.Round) (h₂ : s.Round) (hvisit : ∀ k, r.Visits k)
    (hj : r.Starts j)
    (hb : b.Symplectic) (hr : Rates q) (hn : NCConst q)
    (h : ∀ᶠ g in atTop, r.Aligned s m g q b) :
    ∀ᶠ C in atTop, Periods (P+Q) m j q C := by
  have hP : 0 < P+Q := by have := (hvisit j).pos; omega
  filter_upwards [Gain.threshold (Gain.eventually_positive.and ((Gain.gap hr hP).and h))]
    with C hc
  intro A _ _ gain hf hs ng
  have hgood (a) := hc (gain a) (hf a) (hs a)
  obtain ⟨M, hg, hq, hr, hM⟩ := Route.halfModes_of_aligned hp hm hr (fun a => (hgood a).1) hn ng
    (fun a => (hgood a).2.1) h₁ h₂ hvisit hb (fun a => (hgood a).2.2)
  exact ⟨M, hg, hq, by rw [hr]; exact hj.append _, hM⟩

lemma periods_at_cut {S : Tour p} {b : RowEnd p} {z : ℝ} {d : Fin p → ℝ}
    (hp : 2 ≤ p) (hm : m.Pos) (hS : S.Palindrome m)
    (hb : b.Symplectic) (hz : 0 < z)
    (h : Prepared (2 * S.len) (S.mat m) z d b)
    (j : Fin p) :
    ∀ᶠ q in 𝓝 d, Rates q → NCConst q →
      ∀ᶠ C in atTop, Periods (2 * S.len) m j q C := by
  obtain ⟨A, B, hc, hv⟩ := hS.cut j
  rw [show 2 * S.len = B.len + S.len + A.len by rw [hc.length]; omega] at h ⊢
  obtain ⟨W, hw, hflex⟩ := hc.flex hm
  refine (h W hw).mono fun q hq hr hn => periods_of_aligned hp hm
    (B.round.append S.round) A.round (fun i => (hv i).left _)
    (hc.starts.append _) ((A.symplectic hm).mul hb) hr hn ?_
  filter_upwards [Gain.eventually_positive, hq] with g hg hq
  exact hflex.aligned hm hz hg hq

public theorem periodSpec : PeriodSpec := by
  intro p _ hp m hm
  obtain ⟨S, hS⟩ := Tour.exists_palindrome hm
  have hP := Nat.mul_pos (by decide : 0 < 2) hS.pos
  obtain ⟨z, d, b, h, hz, h₀, hd, hanti, hb⟩ := prepare hS.mat hP
  have hq := eventually_all.mpr (periods_at_cut hp hm hS hb hz h)
  obtain ⟨q, hr, hn, hq⟩ := choose_rates h₀ hd hanti hq
  obtain ⟨C, hc⟩ := (eventually_all.mpr fun j => hq j hr hn).exists
  refine ⟨_, hP, q, C, hr.pos, fun j A _ _ gain hf hs ng => ?_⟩
  obtain ⟨M, hg, hq, ⟨_, hj⟩, hM⟩ := hc j A gain hf hs ng
  exact ⟨M, hg, hq, hj, hM⟩

end OAI.MathematicalPhysics.NewtonianGravity.One
