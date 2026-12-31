module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous symbol arithmetic

`HTends`: convergence in `HClass`. Here symbols are functions on phase
space; `HClass` is a C^k class on the punctured cotangent bundle,
periodic in space and homogeneous in frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Function
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

variable {n : ℕ} {E F G : Type} {α : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "Z" => PS n

structure HTends (l : Filter α) (k : ℕ) (m : ℝ)
    (a : α → Z → E) (a₀ : Z → E) : Prop where
  base : HClass k m a₀
  eventually : ∀ᶠ i in l, HClass k m (a i)
  tends {z} (hz : z.2 ≠ 0) : TendsCAt k l a a₀ z

variable {l : Filter α} {k k' : ℕ} {m m' p : ℝ} {a : α → PS n → E} {a₀ : PS n → E}

theorem HClass.fixed (ha : HClass k m a₀) :
    HTends l k m (fun _ => a₀) a₀ :=
  ⟨ha, .of_forall fun _ => ha, fun hz => (ha.cd hz).tendsCAt⟩

namespace HTends

theorem of_le (ha : HTends l k m a a₀) (hk : k' ≤ k) : HTends l k' m a a₀ := by
  have hk' : (k' : ℕ∞ω) ≤ k := Nat.cast_le.mpr hk
  have go {b : Z → E} (h : HClass k m b) : HClass k' m b :=
    ⟨fun hz => (h.cd hz).of_le hk', h.dil, h.deck⟩
  exact ⟨go ha.base, ha.eventually.mono (fun _ => go), fun hz => (ha.tends hz).of_le hk'⟩

theorem order (ha : HTends l k m a a₀) (e : m = p) : HTends l k p a a₀ := e ▸ ha

variable {b : α → PS n → F} {b₀ : PS n → F}

theorem op (ha : HTends l k m a a₀) (hb : HTends l k m' b b₀)
    (g : E → F → G) (hg : ContDiff ℝ k (uncurry g))
    (hd : ∀ (r : ℝ), 0 < r → ∀ x y, g (r ^ m • x) (r ^ m' • y) = r ^ p • g x y) :
    HTends l k p (fun i z => g (a i z) (b i z)) (fun z => g (a₀ z) (b₀ z)) := by
  have go {a : Z → E} {b : Z → F} (ha : HClass k m a) (hb : HClass k m' b) :
      HClass k p (fun z => g (a z) (b z)) :=
    ⟨fun hz => hg.contDiffAt.comp _ ((ha.cd hz).prodMk (hb.cd hz)),
      fun hz _ hr => by rw [ha.dil hz hr, hb.dil hz hr, hd _ hr],
      fun hz _ => by rw [ha.deck hz, hb.deck hz]⟩
  exact ⟨go ha.base hb.base, ha.eventually.mp (hb.eventually.mono fun _ h h' => go h' h),
    fun hz => ((ha.tends hz).prodMk (hb.tends hz)).post hg.contDiffAt⟩

theorem map (ha : HTends l k m a a₀) (L : E →L[ℝ] F) :
    HTends l k m (fun i z => L (a i z)) (fun z => L (a₀ z)) :=
  ha.op ha (fun x _ => L x) (L.contDiff.comp contDiff_fst) fun _ _ _ _ => L.map_smul _ _

theorem bilinear (ha : HTends l k m a a₀) (hb : HTends l k m' b b₀)
    (L : E →L[ℝ] F →L[ℝ] G) :
    HTends l k (m + m') (fun i z => L (a i z) (b i z)) (fun z => L (a₀ z) (b₀ z)) :=
  ha.op hb (fun x => L x) ((L.contDiff.comp contDiff_fst).clm_apply contDiff_snd)
    (fun _ hr _ _ => by rw [L.map_smul, smul_apply, map_smul,
      Real.rpow_add hr, mul_smul])

protected theorem zero :
    HTends (n := n) l k m (fun _ _ => (0 : E)) (fun _ => 0) :=
  HClass.fixed ⟨fun _ => contDiffAt_const, fun _ _ _ => (smul_zero _).symm, fun _ _ => rfl⟩

protected theorem const (x : E) : HTends (n := n) l k 0 (fun _ _ => x) (fun _ => x) :=
  HClass.fixed ⟨fun _ => contDiffAt_const, fun _ _ _ => by rw [Real.rpow_zero, one_smul],
    fun _ _ => rfl⟩

variable {c : α → PS n → E} {c₀ : PS n → E}

protected theorem add (ha : HTends l k m a a₀) (hc : HTends l k m c c₀) :
    HTends l k m (fun i z => a i z + c i z) (fun z => a₀ z + c₀ z) :=
  ha.op hc (· + ·) (contDiff_fst.add contDiff_snd) (fun _ _ _ _ => (smul_add ..).symm)

protected theorem sub (ha : HTends l k m a a₀) (hc : HTends l k m c c₀) :
    HTends l k m (fun i z => a i z - c i z) (fun z => a₀ z - c₀ z) :=
  ha.op hc (· - ·) (contDiff_fst.sub contDiff_snd) (fun _ _ _ _ => (smul_sub ..).symm)

protected theorem sum {δ : Type*} {A : δ → α → Z → E} {A₀ : δ → Z → E} {s : Finset δ}
    (h : ∀ j ∈ s, HTends l k m (A j) (A₀ j)) :
    HTends l k m (fun i z => ∑ j ∈ s, A j i z) (fun z => ∑ j ∈ s, A₀ j z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun _ hv =>
      h _ (Finset.mem_insert_of_mem hv))

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected theorem smul {r : α → Z → R} {r₀ : Z → R}
    (hr : HTends l k m r r₀) (ha : HTends l k m' a a₀) :
    HTends l k (m + m') (fun i z => r i z • a i z) (fun z => r₀ z • a₀ z) :=
  hr.bilinear ha (ContinuousLinearMap.lsmul ..)

theorem const_smul (ha : HTends l k m a a₀) (r : R) :
    HTends l k m (fun i z => r • a i z) (fun z => r • a₀ z) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R r)

end

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {u : α → MSym n J K} {v : α → MSym n I J}
  {u₀ : MSym n J K} {v₀ : MSym n I J}

theorem mmul (hu : HTends l k m u u₀) (hv : HTends l k m' v v₀) :
    HTends l k (m + m') (fun i z => u i z * v i z) (fun z => u₀ z * v₀ z) :=
  hu.bilinear hv cmatMulL

protected theorem conjTranspose (hu : HTends l k m u u₀) :
    HTends l k m (fun i z => (u i z)ᴴ) (fun z => (u₀ z)ᴴ) :=
  hu.map cmatStarL

end HTends

/-! ## Derivatives -/

theorem HClass.fd_deck {a : Z → E} (ha : HClass k m a)
    {z : Z} (hz : z.2 ≠ 0) (i : Λ n) :
    fderiv ℝ a (deckPhase i z) = fderiv ℝ a z := by
  have e (z : Z) : z + (grid i, 0) = deckPhase i z := Prod.ext rfl (add_zero _)
  have h : (fun z => a (z + (grid i, 0))) =ᶠ[𝓝 z] a :=
    (continuousAt_snd.eventually_ne hz).mono fun z hz => (congrArg a (e z)).trans (ha.deck hz i)
  rw [← e, ← fderiv_comp_add_right]
  exact h.fderiv_eq

theorem HClass.fd_dil {a : Z → E} (ha : HClass (k+1) m a)
    {z : Z} (hz : z.2 ≠ 0) {r : ℝ} (hr : 0 < r) (u : Z) :
    fderiv ℝ a (dilPhase r z) (dilPhase r u) = r ^ m • fderiv ℝ a z u := by
  let L : Z →L[ℝ] Z :=
    (ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _)
  have hz' : (L z).2 ≠ 0 := smul_ne_zero hr.ne' hz
  have hp : ((k+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  have h : a ∘ L =ᶠ[𝓝 z] r ^ m • a :=
    (continuousAt_snd.eventually_ne hz).mono fun _ hz => ha.dil hz hr
  have H := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((ha.cd hz').differentiableAt hp) L.differentiableAt,
      fderiv_const_smul ((ha.cd hz).differentiableAt hp), L.fderiv] at H
  exact DFunLike.congr_fun H u

namespace HTends

theorem fd (ha : HTends l (k+1) m a a₀) {d : ℝ} {u : Z}
    (hu : ∀ r : ℝ, 0 < r → dilPhase r u = r ^ d • u) :
    HTends l k (m - d) (fun i z => fderiv ℝ (a i) z u) (fun z => fderiv ℝ a₀ z u) := by
  have go {a : Z → E} (h : HClass (k+1) m a) :
      HClass k (m-d) (fun z => fderiv ℝ a z u) := by
    refine ⟨fun hz => ((h.cd hz).fderiv_right (by simp)).clm_apply contDiffAt_const,
      ?_, fun hz i => DFunLike.congr_fun (h.fd_deck hz i) u⟩
    intro z hz r hr
    apply smul_right_injective E (show r ^ d ≠ 0 by positivity)
    beta_reduce
    rw [← map_smul, ← hu r hr, h.fd_dil hz hr, smul_smul, ← Real.rpow_add hr, add_sub_cancel]
  exact ⟨go ha.base, ha.eventually.mono (fun _ => go),
    fun hz => ((ha.tends hz).fderiv_right (by simp)).clm_apply tendsCAt_fixed⟩

protected theorem px (ha : HTends l (k+1) m a a₀) (j : Fin n) :
    HTends l k m (fun i => px j (a i)) (px j a₀) :=
  (ha.fd (d := 0) (by simp [dilPhase])).order (sub_zero m)

protected theorem pξ (ha : HTends l (k+1) m a a₀) (j : Fin n) :
    HTends l k (m - 1) (fun i => pξ j (a i)) (pξ j a₀) :=
  ha.fd (fun r _ => Prod.ext (by simp [dilPhase]) (by simp [dilPhase]))

protected theorem pbracket {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {u : α → MSym n J K} {v : α → MSym n I J}
    {u₀ : MSym n J K} {v₀ : MSym n I J}
    (hu : HTends l (k+1) m u u₀) (hv : HTends l (k+1) m' v v₀) :
    HTends l k (m + m' - 1) (fun i => pbracket (u i) (v i)) (pbracket u₀ v₀) :=
  HTends.sum fun j _ =>
    (((hu.pξ j).mmul (hv.px j)).order (sub_add_eq_add_sub ..)).sub
      (((hu.px j).mmul (hv.pξ j)).order (add_sub_assoc ..).symm)

end HTends

namespace HClass

variable {f : PS n → E} {g : PS n → F} {h : PS n → E}

private theorem ct (hf : HClass k m f) : HTends (pure ()) k m (fun _ => f) f := hf.fixed

theorem of_le (hf : HClass k m f) (hk : k' ≤ k) : HClass k' m f := (hf.ct.of_le hk).base

theorem order (hf : HClass k m f) (e : m = p) : HClass k p f := e ▸ hf

protected theorem zero : HClass k m (fun _ : Z => (0 : E)) :=
  (HTends.zero (l := pure ())).base

protected theorem const (x : E) : HClass k 0 (fun _ : Z => x) :=
  (HTends.const (l := pure ()) x).base

protected theorem add (hf : HClass k m f) (hh : HClass k m h) :
    HClass k m (fun z => f z + h z) :=
  (hf.ct.add hh.ct).base

protected theorem sub (hf : HClass k m f) (hh : HClass k m h) :
    HClass k m (fun z => f z - h z) :=
  (hf.ct.sub hh.ct).base

protected theorem sum {δ : Type*} {A : δ → Z → E} {s : Finset δ}
    (h : ∀ j ∈ s, HClass k m (A j)) :
    HClass k m (fun z => ∑ j ∈ s, A j z) :=
  (HTends.sum fun _ hj => (h _ hj).ct).base

theorem map (hf : HClass k m f) (L : E →L[ℝ] F) :
    HClass k m (fun z => L (f z)) :=
  (hf.ct.map L).base

theorem op (hf : HClass k m f) (hg : HClass k m' g)
    (L : E → F → G) (hL : ContDiff ℝ k (uncurry L))
    (hd : ∀ (r : ℝ), 0 < r → ∀ x y, L (r ^ m • x) (r ^ m' • y) = r ^ p • L x y) :
    HClass k p (fun z => L (f z) (g z)) :=
  (hf.ct.op hg.ct L hL hd).base

theorem bilinear (hf : HClass k m f) (hg : HClass k m' g) (L : E →L[ℝ] F →L[ℝ] G) :
    HClass k (m + m') (fun z => L (f z) (g z)) :=
  (hf.ct.bilinear hg.ct L).base

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R E]
  [IsBoundedSMul R E] [IsScalarTower ℝ R E]

protected theorem smul {r : Z → R} (hr : HClass k m r) (hf : HClass k m' f) :
    HClass k (m + m') (fun z => r z • f z) :=
  (hr.ct.smul hf.ct).base

theorem const_smul (hf : HClass k m f) (r : R) :
    HClass k m (fun z => r • f z) :=
  (hf.ct.const_smul r).base
end

protected theorem px (hf : HClass (k+1) m f) (i : Fin n) :
    HClass k m (px i f) := (hf.ct.px i).base

protected theorem pξ (hf : HClass (k+1) m f) (i : Fin n) :
    HClass k (m - 1) (pξ i f) := (hf.ct.pξ i).base

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {u : MSym n J K} {v : MSym n I J}

theorem mmul (hu : HClass k m u) (hv : HClass k m' v) :
    HClass k (m + m') (fun z => u z * v z) :=
  (hu.ct.mmul hv.ct).base

protected theorem conjTranspose (hu : HClass k m u) :
    HClass k m (fun z => (u z)ᴴ) := hu.ct.conjTranspose.base

protected theorem pbracket (hu : HClass (k+1) m u) (hv : HClass (k+1) m' v) :
    HClass k (m + m' - 1) (pbracket u v) :=
  (hu.ct.pbracket hv.ct).base

/-! ## Basic symbols -/

theorem coord (i : Fin n) : HClass k 1 (fun z : Z => z.2 i) where
  cd {_} _ := (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_snd
  dil {_} _ {_} _ := by simp [dilPhase]
  deck {_} _ _ := rfl

protected theorem freqRad (m : ℝ) : HClass (n := n) k m (freqRad m) where
  cd {_} hz := ((contDiffAt_rad hz).comp _ contDiffAt_snd).rpow_const_of_ne
    (rad_eq_zero.not.mpr hz)
  dil {_} _ {_} hr := by
    simp only [dilPhase, freqRad, rad_smul, abs_of_pos hr, smul_eq_mul,
      Real.mul_rpow hr.le (rad_nonneg _)]
  deck {_} _ _ := rfl

theorem space {b : V n → E} (hp : TPer b) (hd : ContDiff ℝ k b) :
    HClass k 0 (fun z => b z.1) where
  cd {_} _ := hd.contDiffAt.comp _ contDiffAt_fst
  dil {_} _ {_} _ := by simp [dilPhase]
  deck {_} _ i := hp _ i

end HClass

theorem HTends.space {b : α → V n → E} {b₀ : V n → E}
    (hp : TPer b₀)
    (he : ∀ᶠ i in l, TPer (b i) ∧ ContDiff ℝ k (b i))
    (ht : TendsCOn k l b b₀ Set.univ) :
    HTends l k 0 (fun i z => b i z.1) (fun z => b₀ z.1) :=
  ⟨HClass.space hp (contDiff_iff_contDiffAt.mpr fun _ => (ht _ trivial).contDiffAt),
    he.mono (fun _ h => HClass.space h.1 h.2),
    fun _ => contDiffAt_fst.tendsCAt.andThen (ht _ trivial)⟩

/-! ## Hamiltonian -/

theorem hamVF_sum (p : Z → ℝ) (z : Z) :
    hamVF p z = ∑ i : Fin n,
      (pξ i p z • (Pi.single i 1, 0) - px i p z • (0, Pi.single i 1)) := by
  apply Prod.ext <;> funext j <;>
    simp [hamVF, px, pξ, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

theorem hamApply_eq (p : Z → ℝ) (a : Z → E) :
    hamApply p a = fun z => ∑ i : Fin n,
      (pξ i p z • px i a z - px i p z • pξ i a z) := by
  funext z
  simp only [hamApply, hamVF_sum, map_sum, map_sub, map_smul, px, pξ]

protected theorem HTends.hamApply {h : α → Z → ℝ} {h₀ : Z → ℝ}
    (hh : HTends l (k+1) m h h₀)
    (ha : HTends l (k+1) m' a a₀) :
    HTends l k (m + m' - 1) (fun i => hamApply (h i) (a i)) (hamApply h₀ a₀) := by
  simp only [hamApply_eq]
  exact HTends.sum fun j _ =>
    (((hh.pξ j).smul (ha.px j)).order (sub_add_eq_add_sub ..)).sub
      (((hh.px j).smul (ha.pξ j)).order (add_sub_assoc ..).symm)

protected theorem HClass.hamApply {h : Z → ℝ}
    (hh : HClass (k+1) m h)
    (ha : HClass (k+1) m' a₀) :
    HClass k (m + m' - 1) (hamApply h a₀) :=
  (hh.ct.hamApply ha.ct).base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
