module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol

/-!
# Elementary symbol bounds

Local calculus for `TGoodAt` (time families, bounds through time
derivatives) and `GoodAt` (static). Algebra of the symbol classes.

Typical assumptions:
* For `TSymReg`/`SymReg`, `Scale q`.
* Also for bands, `Scale p` and `Tame` amplitude.
No separation needed here. In particular, each `mixTerm` is controlled
on its own, even through time derivatives, even with sharp budgets in
local bounds; smoothness comes from the all-jet hypothesis.
One way the calculus is kept small is to separate restrictions (what
points to test at, periodicity, support) from estimates: all the
estimates are on the same local notion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {b c : Budget} {r r' p p' q q' A B t : Hy ℝ} {x ξ : Hy (V n)}
variable {E F G X : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

/-! ## Local bounds -/

/-- Change of scale for the increments (`time`, `space`, `frequency`). -/
def dil (r p q : ℝ) : ℝ × PS n →L[ℝ] ℝ × PS n :=
  (r⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((q⁻¹ • ContinuousLinearMap.id ℝ (V n)).prodMap (p • ContinuousLinearMap.id ℝ (V n)))

theorem dil_apply (r p q : ℝ) (z : ℝ × PS n) :
    dil r p q z = (r⁻¹ * z.1, q⁻¹ • z.2.1, p • z.2.2) := rfl

theorem dil_cancel {r p q : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (z : ℝ × PS n) :
    dil r p q (dil r⁻¹ p⁻¹ q⁻¹ z) = z := by
  simp only [dil_apply, inv_inv, inv_mul_cancel_left₀ hr, inv_smul_smul₀ hq,
    smul_inv_smul₀ hp]

namespace TGoodAt

variable {a g : Hy (ℝ → PS n → E)}

theorem jet (ha : TGoodAt b r p q A a t x ξ) :
    AllJetAt b A (fun z : ℝ × PS n =>
      a (t + r⁻¹ * z.1) (x + q⁻¹ • z.2.1, ξ + p • z.2.2)) 0 := ha

theorem jet' (ha : TGoodAt b r p q A a t x ξ) :
    AllJetAt b A (fun z => Function.uncurry a ((t, x, ξ) + dil r p q z)) 0 := ha

theorem val (ha : TGoodAt b r p q A a t x ξ) : ‖a t (x, ξ)‖ ≲[b] A := by
  simpa only [map_zero, add_zero, Function.uncurry_apply_pair] using ha.jet'.val

theorem congr (ha : TGoodAt b r p q A a t x ξ)
    (he : Ev (Function.uncurry g =ᶠ[𝓝 (t, x, ξ)] Function.uncurry a)) :
    TGoodAt b r p q A g t x ξ := by
  change AllJetAt _ _ (fun z => Function.uncurry g ((t, x, ξ) + dil r p q z)) 0
  refine ha.jet'.congr (he.mono fun h => ?_)
  refine h.comp_tendsto ?_
  simpa only [map_zero, add_zero] using
    (tendsto_const_nhds (x := (t, x, ξ))).add ((dil r p q).continuous.tendsto 0)

theorem mono (ha : TGoodAt b r p q A a t x ξ) (h : A ≲[b] B) :
    TGoodAt b r p q B a t x ξ :=
  ha.jet.mono h

theorem mono_budget (ha : TGoodAt b r p q A a t x ξ) (h : b ≤ c) :
    TGoodAt c r p q A a t x ξ :=
  ha.jet.mono_budget h

theorem cd (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry a) (t, x, ξ)) := by
  filter_upwards [(ha.jet' k).cd, hr, hp, hq] with _ h hr hp hq
  rw [← map_zero (dil (n := n) r⁻¹ p⁻¹ q⁻¹), ← sub_self (t, x, ξ)] at h
  simpa only [Function.comp_def, id_eq, dil_cancel hr hp hq, add_sub_cancel] using
    h.comp (t, x, ξ) ((dil r⁻¹ p⁻¹ q⁻¹).contDiff.comp_contDiffAt _
      (contDiffAt_id.sub (contDiffAt_const (c := (t, x, ξ)))))

theorem comp {f : Hy (X → ℝ × PS n)} {y : Hy X}
    (ha : TGoodAt b r p q A a (f y).1 (f y).2.1 (f y).2.2)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (hf : AllJetAt b 1 (fun v => dil r⁻¹ p⁻¹ q⁻¹ (f v - f y)) y) :
    AllJetAt b A (fun v => a (f v).1 (f v).2) y := by
  have h := ha.jet'
  simp only [Prod.mk.eta] at h
  refine (hf.comp_left (h.congr_point (.of_forall (by simp)))).congr ?_
  filter_upwards [hr, hp, hq] with _ hr hp hq
  simp only [dil_cancel hr hp hq, add_sub_cancel]
  exact .rfl

theorem rescale (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (h₁ : r ≲[b] r') (h₂ : p' ≲[b] p) (h₃ : q ≲[b] q') :
    TGoodAt b r' p' q' A a t x ξ := by
  let f : Hy (ℝ × PS n → ℝ × PS n) := fun z => (t, x, ξ) + dil r' p' q' z
  have h : TGoodAt b r p q A a (f 0).1 (f 0).2.1 (f 0).2.2 := by
    simp only [f, map_zero, add_zero]
    exact ha
  apply h.comp hr hp hq
  simp only [f, map_zero, add_zero, add_sub_cancel_left]
  simp only [dil_apply, inv_inv, smul_smul,
    ← mul_assoc]
  have i : AllJetAt b 1 (fun z : ℝ × PS n => z) 0 := AllJetAt.id (.const _)
  refine AllJetAt.prodMk ?_ (AllJetAt.prodMk ?_ ?_)
  · exact (i.fst.const_smul (c := r * r'⁻¹) (B := 1) (by fgrow [h₁])).mono (by fgrow [])
  · exact (i.snd.fst.const_smul (B := 1) (by fgrow [h₃])).mono (by fgrow [])
  · exact (i.snd.snd.const_smul (B := 1) (by fgrow [h₂])).mono (by fgrow [])

theorem diff_nhds (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) :
    Ev (∀ᶠ z in 𝓝 (t, x, ξ), DifferentiableAt ℝ (Function.uncurry a) z) :=
  (ha.cd hr hp hq 1).mono fun h =>
    (h.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem directional (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    {v : Hy (ℝ × PS n)} (hv : ‖dil r⁻¹ p⁻¹ q⁻¹ v‖ ≲[b] B) :
    TGoodAt b r p q (A * B)
      (fun s z => fderiv ℝ (Function.uncurry a) (s, z) v) t x ξ := by
  change AllJetAt _ _ (fun z =>
    fderiv ℝ (Function.uncurry a) ((t, x, ξ) + dil r p q z) v) _
  refine ((ha.jet'.fderiv.clm_apply_const hv).mono (by fgrow [])).congr ?_
  filter_upwards [hr, hp, hq, ha.diff_nhds hr hp hq] with _ hr hp hq hd
  have h : Tendsto (fun z => (t, x, ξ) + dil r p q z) (𝓝 0) (𝓝 (t, x, ξ)) := by
    simpa only [map_zero, add_zero] using
      (tendsto_const_nhds (x := (t, x, ξ))).add ((dil r p q).continuous.tendsto 0)
  filter_upwards [h.eventually hd] with z hz
  have h := hz.hasFDerivAt.comp z ((dil r p q).hasFDerivAt.const_add (t, x, ξ))
  simp only [Function.comp_def] at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply, dil_cancel hr hp hq]

protected theorem hTime (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) :
    TGoodAt b r p q (A * r) (hTime a) t x ξ := by
  refine (ha.directional hr hp hq (v := (1, 0)) ?_).congr ?_
  · simp [dil_apply, Prod.norm_def]
    exact .abs .rfl
  · refine (ha.diff_nhds hr hp hq).mono fun h => ?_
    filter_upwards [h] with z hz
    exact (hz.hasFDerivAt.comp (f := fun y => (y, z.2)) z.1
      ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 _))).hasDerivAt.deriv

theorem spatial (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    {v : Hy (PS n)} (hv : ‖dil r⁻¹ p⁻¹ q⁻¹ (0, v)‖ ≲[b] B) :
    TGoodAt b r p q (A * B) (fun s z => fderiv ℝ (a s) z v) t x ξ := by
  refine (ha.directional hr hp hq hv).congr ((ha.diff_nhds hr hp hq).mono fun h => ?_)
  filter_upwards [h] with z hz
  have e := (hz.hasFDerivAt.comp (f := fun y => (z.1, y)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).fderiv
  exact DFunLike.congr_fun e v

protected theorem px (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (i : Fin n) :
    TGoodAt b r p q (A * q) (fun s => px i (a s)) t x ξ := by
  apply ha.spatial hr hp hq
  simp [dil_apply, Prod.norm_def, norm_smul]
  have h : ‖(Pi.single i 1 : V n)‖ ≲[b] 1 := .const _
  fgrow [h]

protected theorem pξ (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (i : Fin n) :
    TGoodAt b r p q (A * p⁻¹) (fun s => pξ i (a s)) t x ξ := by
  apply ha.spatial hr hp hq
  simp [dil_apply, Prod.norm_def, norm_smul]
  have h : ‖(Pi.single i 1 : V n)‖ ≲[b] 1 := .const _
  fgrow [h]

end TGoodAt

theorem TGoodAt.slice {a : Hy (ℝ → PS n → E)} (ha : TGoodAt b r p q A a t x ξ) :
    GoodAt b p q A (a t) x ξ := by
  have hi : AllJetAt b 1 (fun z : PS n => ((0 : ℝ), z)) 0 :=
    .prodMk .zero (.id (.const _))
  simpa only [GoodAt, mul_zero, add_zero] using hi.comp_left ha.jet

theorem ev_one_ne : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero

namespace GoodAt

variable {a g : Hy (PS n → E)}

theorem jet (ha : GoodAt b p q A a x ξ) :
    AllJetAt b A (fun z : PS n => a (x + q⁻¹ • z.1, ξ + p • z.2)) 0 := ha

theorem extend (ha : GoodAt b p q A a x ξ) :
    TGoodAt b r p q A (fun _ => a) t x ξ := by
  have hi : AllJetAt b 1 (fun z : ℝ × PS n => z) 0 := .id (.const _)
  exact hi.snd.comp_left ha.jet

theorem at_zero (ha : GoodAt b p q A a x ξ) :
    TGoodAt b 1 p q A (fun _ => a) 0 x ξ := ha.extend

theorem val (ha : GoodAt b p q A a x ξ) : ‖a (x, ξ)‖ ≲[b] A := ha.at_zero.val

theorem congr (ha : GoodAt b p q A a x ξ)
    (he : Ev (g =ᶠ[𝓝 (x, ξ)] a)) : GoodAt b p q A g x ξ := by
  refine (ha.at_zero.congr (g := fun _ => g) (he.mono fun h => ?_)).slice
  exact h.comp_tendsto (continuous_snd.tendsto _)

theorem mono (ha : GoodAt b p q A a x ξ) (h : A ≲[b] B) :
    GoodAt b p q B a x ξ := ha.jet.mono h

theorem mono_budget (ha : GoodAt b p q A a x ξ) (h : b ≤ c) :
    GoodAt c p q A a x ξ := ha.jet.mono_budget h

theorem rescale (ha : GoodAt b p q A a x ξ) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (h₁ : p' ≲[b] p) (h₂ : q ≲[b] q') :
    GoodAt b p' q' A a x ξ :=
  (ha.at_zero.rescale ev_one_ne hp hq .rfl h₁ h₂).slice

theorem cd (ha : GoodAt b p q A a x ξ) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k a (x, ξ)) := by
  refine (ha.at_zero.cd ev_one_ne hp hq k).mono fun h => ?_
  have h' : ContDiffAt ℝ k (fun z : PS n => ((0 : ℝ), z)) (x, ξ) :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h.comp (x, ξ) h'

protected theorem px (ha : GoodAt b p q A a x ξ)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (i : Fin n) :
    GoodAt b p q (A * q) (px i a) x ξ :=
  (ha.at_zero.px ev_one_ne hp hq i).slice

protected theorem pξ (ha : GoodAt b p q A a x ξ)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (i : Fin n) :
    GoodAt b p q (A * p⁻¹) (pξ i a) x ξ :=
  (ha.at_zero.pξ ev_one_ne hp hq i).slice

theorem nice_x (ha : GoodAt b p q A a x ξ) : NiceAt b q A (fun y => a (y, ξ)) x := by
  have hi : AllJetAt b 1 (fun z : V n => (z, (0 : V n))) 0 :=
    .prodMk (.id (.const _)) .zero
  simpa only [NiceAt, smul_zero, add_zero] using hi.comp_left ha.jet

theorem nice_ξ (ha : GoodAt b p q A a x ξ) : NiceAt b p⁻¹ A (fun η => a (x, η)) ξ := by
  have hi : AllJetAt b 1 (fun z : V n => ((0 : V n), z)) 0 :=
    .prodMk .zero (.id (.const _))
  simpa only [NiceAt, smul_zero, add_zero, inv_inv] using hi.comp_left ha.jet

theorem of_x {f : Hy (V n → E)} (h : NiceAt b q A f x) :
    GoodAt b p q A (fun z => f z.1) x ξ := by
  have hi : AllJetAt b 1 (fun z : PS n => z) 0 := .id (.const _)
  exact hi.fst.comp_left h.jet

theorem of_ξ {f : Hy (V n → E)} (h : NiceAt b p⁻¹ A f ξ) :
    GoodAt b p q A (fun z => f z.2) x ξ := by
  have hi : AllJetAt b 1 (fun z : PS n => z) 0 := .id (.const _)
  simpa only [GoodAt, inv_inv] using hi.snd.comp_left h.jet

end GoodAt

/-! ### Pointwise algebra -/

def adjCLM : Matrix I J ℂ →L[ℝ] Matrix J I ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.conjTransposeLinearEquiv I J ℝ ℂ).toLinearMap

namespace TGoodAt

variable {a g : Hy (ℝ → PS n → E)}

theorem const {v : Hy E} (h : ‖v‖ ≲[b] A) :
    TGoodAt b r p q A (fun _ _ => v) t x ξ := AllJetAt.const h

theorem zero : TGoodAt b r p q A (fun _ _ => (0 : E)) t x ξ := AllJetAt.zero

theorem add (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q A g t x ξ) :
    TGoodAt b r p q A (fun s z => a s z + g s z) t x ξ := ha.jet.add hg.jet

theorem neg (ha : TGoodAt b r p q A a t x ξ) :
    TGoodAt b r p q A (fun s z => -a s z) t x ξ := ha.jet.neg

theorem sub (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q A g t x ξ) :
    TGoodAt b r p q A (fun s z => a s z - g s z) t x ξ := ha.jet.sub hg.jet

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → ℝ → PS n → E)}
    (h : ∀ i ∈ S, TGoodAt b r p q A (a i) t x ξ) :
    TGoodAt b r p q A (fun s z => ∑ i ∈ S, a i s z) t x ξ :=
  AllJetAt.sum (f := fun i (z : ℝ × PS n) =>
    a i (t + r⁻¹ * z.1) (x + q⁻¹ • z.2.1, ξ + p • z.2.2)) h

theorem map (L : E →L[ℝ] F) (ha : TGoodAt b r p q A a t x ξ) :
    TGoodAt b r p q A (fun s z => L (a s z)) t x ξ := ha.jet.map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → PS n → F)}
    (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q B g t x ξ) :
    TGoodAt b r p q (A * B) (fun s z => L (a s z) (g s z)) t x ξ :=
  ha.jet.bilinear L hg.jet

theorem mul {a g : Hy (ℝ → PS n → R)}
    (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q B g t x ξ) :
    TGoodAt b r p q (A * B) (fun s z => a s z * g s z) t x ξ :=
  ha.jet.mul hg.jet

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul {g : Hy (ℝ → PS n → R)}
    (hg : TGoodAt b r p q A g t x ξ) (ha : TGoodAt b r p q B a t x ξ) :
    TGoodAt b r p q (A * B) (fun s z => g s z • a s z) t x ξ :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem const_smul {v : Hy R} (ha : TGoodAt b r p q A a t x ξ) (hv : ‖v‖ ≲[b] B) :
    TGoodAt b r p q (B * A) (fun s z => v • a s z) t x ξ :=
  (const hv).smul ha

theorem const_smul_std (v : R) (ha : TGoodAt b r p q A a t x ξ) :
    TGoodAt b r p q A (fun s z => v • a s z) t x ξ :=
  (ha.const_smul (.const _)).mono (by fgrow [])

end

section
variable {W : I → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {f : Hy (ℝ → PS n → ∀ i, W i)}

theorem apply (hf : TGoodAt b r p q A f t x ξ) (i : I) :
    TGoodAt b r p q A (fun s z => f s z i) t x ξ := hf.jet.apply i

theorem pi (hf : ∀ i, TGoodAt b r p q A (fun s z => f s z i) t x ξ) :
    TGoodAt b r p q A f t x ξ := AllJetAt.pi hf

end

section
variable {a : Hy (ℝ → PS n → Matrix I J E)}

theorem matrix (ha : ∀ i j, TGoodAt b r p q A (fun s z => a s z i j) t x ξ) :
    TGoodAt b r p q A a t x ξ :=
  pi (f := fun s z i j => a s z i j) (fun i => pi (ha i))

theorem entry (ha : TGoodAt b r p q A a t x ξ) (i : I) (j : J) :
    TGoodAt b r p q A (fun s z => a s z i j) t x ξ :=
  (apply (f := fun s z i j => a s z i j) ha i).apply j

end

theorem mat_mul {𝕜 : Type} [RCLike 𝕜] {a : Hy (ℝ → PS n → Matrix I J 𝕜)}
    {g : Hy (ℝ → PS n → Matrix J K 𝕜)}
    (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q B g t x ξ) :
    TGoodAt b r p q (A * B) (fun s z => a s z * g s z) t x ξ :=
  ha.bilinear cmatMulL hg

theorem conjTranspose {a : Hy (ℝ → MSym n I J)} (ha : TGoodAt b r p q A a t x ξ) :
    TGoodAt b r p q A (fun s z => (a s z)ᴴ) t x ξ :=
  ha.map adjCLM

end TGoodAt

namespace GoodAt

variable {a g : Hy (PS n → E)}

theorem const {v : Hy E} (h : ‖v‖ ≲[b] A) :
    GoodAt b p q A (fun _ => v) x ξ := AllJetAt.const h

theorem zero : GoodAt b p q A (fun _ => (0 : E)) x ξ := AllJetAt.zero

theorem add (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q A g x ξ) :
    GoodAt b p q A (fun z => a z + g z) x ξ := ha.jet.add hg.jet

theorem neg (ha : GoodAt b p q A a x ξ) :
    GoodAt b p q A (fun z => -a z) x ξ := ha.jet.neg

theorem sub (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q A g x ξ) :
    GoodAt b p q A (fun z => a z - g z) x ξ := ha.jet.sub hg.jet

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ S, GoodAt b p q A (a i) x ξ) :
    GoodAt b p q A (fun z => ∑ i ∈ S, a i z) x ξ :=
  AllJetAt.sum (f := fun i (z : PS n) =>
    a i (x + q⁻¹ • z.1, ξ + p • z.2)) h

theorem map (L : E →L[ℝ] F) (ha : GoodAt b p q A a x ξ) :
    GoodAt b p q A (fun z => L (a z)) x ξ := ha.jet.map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (PS n → F)}
    (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q B g x ξ) :
    GoodAt b p q (A * B) (fun z => L (a z) (g z)) x ξ :=
  ha.jet.bilinear L hg.jet

theorem mul {a g : Hy (PS n → R)}
    (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q B g x ξ) :
    GoodAt b p q (A * B) (fun z => a z * g z) x ξ :=
  ha.jet.mul hg.jet

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem smul {g : Hy (PS n → R)}
    (hg : GoodAt b p q A g x ξ) (ha : GoodAt b p q B a x ξ) :
    GoodAt b p q (A * B) (fun z => g z • a z) x ξ :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ R) ha

theorem const_smul {v : Hy R} (ha : GoodAt b p q A a x ξ) (hv : ‖v‖ ≲[b] B) :
    GoodAt b p q (B * A) (fun z => v • a z) x ξ :=
  (const hv).smul ha

theorem const_smul_std (v : R) (ha : GoodAt b p q A a x ξ) :
    GoodAt b p q A (fun z => v • a z) x ξ :=
  (ha.const_smul (.const _)).mono (by fgrow [])

end

section
variable {W : I → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {f : Hy (PS n → ∀ i, W i)}

theorem apply (hf : GoodAt b p q A f x ξ) (i : I) :
    GoodAt b p q A (fun z => f z i) x ξ := hf.jet.apply i

theorem pi (hf : ∀ i, GoodAt b p q A (fun z => f z i) x ξ) :
    GoodAt b p q A f x ξ := AllJetAt.pi hf

end

section
variable {a : Hy (PS n → Matrix I J E)}

theorem matrix (ha : ∀ i j, GoodAt b p q A (fun z => a z i j) x ξ) :
    GoodAt b p q A a x ξ :=
  pi (f := fun z i j => a z i j) (fun i => pi (ha i))

theorem entry (ha : GoodAt b p q A a x ξ) (i : I) (j : J) :
    GoodAt b p q A (fun z => a z i j) x ξ :=
  (apply (f := fun z i j => a z i j) ha i).apply j

end

theorem mat_mul {𝕜 : Type} [RCLike 𝕜] {a : Hy (PS n → Matrix I J 𝕜)}
    {g : Hy (PS n → Matrix J K 𝕜)}
    (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q B g x ξ) :
    GoodAt b p q (A * B) (fun z => a z * g z) x ξ :=
  ha.bilinear cmatMulL hg

theorem conjTranspose {a : Hy (MSym n I J)} (ha : GoodAt b p q A a x ξ) :
    GoodAt b p q A (fun z => (a z)ᴴ) x ξ :=
  ha.map adjCLM

end GoodAt

/-! ### Taylor terms -/

def phaseCost (p q : ℝ) (d : List (PhaseDir n)) : ℝ :=
  (d.map (Sum.elim (fun _ => q) (fun _ => p⁻¹))).prod

theorem phaseCost_append (p q : ℝ) (d e : List (PhaseDir n)) :
    phaseCost p q (d ++ e) = phaseCost p q d * phaseCost p q e := by simp [phaseCost]

theorem phaseCost_step (p q : ℝ) (u : MixStep n) :
    phaseCost p q u.left * phaseCost p q u.right = q / p := by
  rcases u with ⟨i, j⟩
  fin_cases j <;> simp [phaseCost, MixStep.left, MixStep.right, div_eq_mul_inv, mul_comm]

theorem phaseCost_pair (p q : ℝ) {j : ℕ} (u : MixTrace n j) :
    phaseCost p q u.left * phaseCost p q u.right = (q / p) ^ j := by
  induction j with
  | zero => simp [MixTrace.left, MixTrace.right, phaseCost]
  | succ j ih =>
    rw [MixTrace.left, MixTrace.right, phaseCost_append, phaseCost_append,
      mul_mul_mul_comm, phaseCost_step, ih, pow_succ']

theorem TGoodAt.pzs {a : Hy (ℝ → PS n → E)} (ha : TGoodAt b r p q A a t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (d : List (PhaseDir n)) :
    TGoodAt b r p q (A * phaseCost p q d) (fun s => pzs d (a s)) t x ξ := by
  induction d with
  | nil => simpa [phaseCost, Micro.pzs] using ha
  | cons i d ih =>
    cases i with
    | inl j =>
      simpa only [phaseCost, Micro.pzs, pz_inl, List.map_cons, List.prod_cons, Sum.elim_inl,
        ← mul_assoc, mul_right_comm] using ih.px hr hp hq j
    | inr j =>
      simpa only [phaseCost, Micro.pzs, pz_inr, List.map_cons, List.prod_cons, Sum.elim_inr,
        ← mul_assoc, mul_right_comm] using ih.pξ hr hp hq j

theorem GoodAt.pzs {a : Hy (PS n → E)} (ha : GoodAt b p q A a x ξ)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (d : List (PhaseDir n)) :
    GoodAt b p q (A * phaseCost p q d) (pzs d a) x ξ :=
  (ha.at_zero.pzs ev_one_ne hp hq d).slice

theorem TGoodAt.mixTerm {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TGoodAt b r p q A a t x ξ) (hg : TGoodAt b r p q B g t x ξ)
    (hr : Ev (r ≠ 0)) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (σ : Mix) (j : ℕ) :
    TGoodAt b r p q (A * B * (q / p) ^ j)
      (fun s => mixTerm σ j (a s) (g s)) t x ξ := by
  let term : Hy (MixTrace n j → ℝ → MSym n I K) :=
    fun u s z => u.coeff σ • (Micro.pzs u.left (a s) z * Micro.pzs u.right (g s) z)
  refine ((TGoodAt.sum (S := Finset.univ) (a := term)
    (fun u _ => ?_)).const_smul_std (j.factorial : ℂ)⁻¹).congr
      (.of_forall (.of_forall fun _ => mixTerm_eq ..))
  have h := (ha.pzs hr hp hq u.left).mat_mul (hg.pzs hr hp hq u.right)
  refine (h.const_smul_std (u.coeff σ)).mono (.of_ev_eq (.of_forall ?_))
  intro
  rw [mul_mul_mul_comm, phaseCost_pair]

theorem GoodAt.mixTerm {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : GoodAt b p q A a x ξ) (hg : GoodAt b p q B g x ξ)
    (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0)) (σ : Mix) (j : ℕ) :
    GoodAt b p q (A * B * (q / p) ^ j) (mixTerm σ j a g) x ξ :=
  (ha.at_zero.mixTerm hg.at_zero ev_one_ne hp hq σ j).slice

section
variable {a : ℝ → PS n → E} {z : ℝ × PS n}

theorem tper_hTime (ha : ∀ s ξ, TPer (fun x => a s (x, ξ))) (s : ℝ) (ξ : V n) :
    TPer (fun x => hTime a s (x, ξ)) :=
  fun _ _ => congrArg (deriv · s) (funext fun _ => ha ..)

theorem hTime_germ_zero (ha : Function.uncurry a =ᶠ[𝓝 z] 0) :
    Function.uncurry (hTime a) =ᶠ[𝓝 z] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
  have h : (fun s => a s y.2) =ᶠ[𝓝 y.1] 0 :=
    Filter.EventuallyEq.comp_tendsto hy ((continuous_id.prodMk continuous_const).tendsto y.1)
  exact h.deriv_eq.trans (congrFun deriv_zero _)

theorem pz_germ_zero (ha : Function.uncurry a =ᶠ[𝓝 z] 0) (d : PhaseDir n) :
    Function.uncurry (fun s => pz d (a s)) =ᶠ[𝓝 z] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
  have h : a y.1 =ᶠ[𝓝 y.2] 0 :=
    Filter.EventuallyEq.comp_tendsto hy ((continuous_const.prodMk continuous_id).tendsto y.2)
  change fderiv ℝ (a y.1) y.2 (phaseVec d) = 0
  rw [h.fderiv_eq]
  simp

theorem pzs_germ_zero (ha : Function.uncurry a =ᶠ[𝓝 z] 0) (d : List (PhaseDir n)) :
    Function.uncurry (fun s => pzs d (a s)) =ᶠ[𝓝 z] 0 := by
  induction d with
  | nil => exact ha
  | cons i d h => exact pz_germ_zero h i

theorem mixTerm_germ_zero {a : ℝ → MSym n J K} {g : ℝ → MSym n I J}
    (h : (Function.uncurry a =ᶠ[𝓝 z] 0) ∨ (Function.uncurry g =ᶠ[𝓝 z] 0))
    (σ : Mix) (j : ℕ) :
    Function.uncurry (fun s => mixTerm σ j (a s) (g s)) =ᶠ[𝓝 z] 0 := by
  have h' : ∀ᶠ y in 𝓝 z, ∀ u : MixTrace n j,
      pzs u.left (a y.1) y.2 * pzs u.right (g y.1) y.2 = 0 := by
    refine eventually_all.mpr fun u => ?_
    rcases h with h | h
    · refine (pzs_germ_zero h u.left).mono fun y hy => ?_
      rw [show pzs u.left (a y.1) y.2 = 0 from hy, Matrix.zero_mul]
    · refine (pzs_germ_zero h u.right).mono fun y hy => ?_
      rw [show pzs u.right (g y.1) y.2 = 0 from hy, Matrix.mul_zero]
  filter_upwards [h'] with y hy
  simp only [Function.uncurry, mixTerm_eq, hy, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

end

/-! ## Global bounds -/

variable [Freq]

theorem closure_same {Z : Type*} [TopologicalSpace Z]
    {S : Hy (Set Z)} {f : Hy (Z → ℝ)} {x : Hy Z}
    (hf : Ev (ContinuousAt f x))
    (h : ∀ y : Hy Z, Ev (y ∈ S) → f y ≐ₛ p)
    (hx : Ev (x ∈ closure S)) : f x ≐ₛ p := by
  by_cases hz : Ev (0 < |p| + |f x|)
  · have h' : Ev (∃ y, y ∈ S ∧ |f y - f x| ≤ (|p| + |f x|) / Freq.N) := by
      filter_upwards [hf, hx, hz, Freq.high.pos] with _ hf hx hz hN
      have hc := hf (Metric.ball_mem_nhds _ (div_pos hz hN))
      obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hc).exists
      exact ⟨y, hy, (Metric.mem_ball.mp hy').le⟩
    obtain ⟨y, hy⟩ := ev_exists.mp h'
    fgrow [hy.mono And.right, h y (hy.mono And.left), Freq.large]
  · have he : Ev (f x = p) := by
      filter_upwards [ev_not.mpr hz] with _ h
      have h₁ : |f x| = 0 := by linarith [abs_nonneg p, abs_nonneg (f x)]
      have h₂ : |p| = 0 := by linarith [abs_nonneg p]
      exact (abs_eq_zero.mp h₁).trans (abs_eq_zero.mp h₂).symm
    fgrow [he]

section
variable {a : Hy (ℝ → PS n → E)}

theorem TSymReg.slice (ha : TSymReg q a t) : SymReg q (a t) := by
  obtain ⟨A, hA, h⟩ := ha.reg
  exact ⟨ha.per.mono (fun h => h t), A, hA, fun x ξ hξ => (h x ξ hξ).slice⟩

theorem TBand.slice (ha : TBand p q A a t) : Band p q A (a t) :=
  ⟨ha.reg.slice, fun x ξ hξ => (ha.good x ξ hξ).slice⟩

theorem TCompactBand.slice (ha : TCompactBand p q A a t) :
    CompactBand p q A (a t) :=
  ⟨ha.per.mono (fun h => h t), fun x ξ => (ha.good x ξ).slice,
    fun _ _ h => ha.supp (h.mono fun h => subset_closure h)⟩

/-- Off support, even as a germ. -/
theorem TCompactBand.off (ha : TCompactBand p q A a t) (hξ : ¬ ‖ξ‖ ≐ₛ p) :
    Ev (Function.uncurry a =ᶠ[𝓝 (t, x, ξ)] 0) := by
  have h := mt (ha.supp (x := x) (ξ := ξ)) hξ
  exact (ev_not.mpr h).mono fun h => notMem_tsupport_iff_eventuallyEq.mp h

theorem TCompactBand.make (hp : Ev (∀ s ξ, TPer (fun x => a s (x, ξ))))
    (hs : ∀ x ξ : Hy (V n), ¬ ‖ξ‖ ≐ₛ p → Ev (Function.uncurry a =ᶠ[𝓝 (t, x, ξ)] 0))
    (hg : ∀ x ξ : Hy (V n), ‖ξ‖ ≐ₛ p → TGoodAt subpow q p q A a t x ξ) :
    TCompactBand p q A a t where
  per := hp
  good x ξ := by
    by_cases h : ‖ξ‖ ≐ₛ p
    · exact hg x ξ h
    exact TGoodAt.zero.congr (hs x ξ h)
  supp := by
    intro x ξ h
    by_contra hn
    exact ev_not.mp ((hs x ξ hn).mono fun e => notMem_tsupport_iff_eventuallyEq.mpr e) h

end

section
variable {a : Hy (PS n → E)}

theorem SymReg.extend (ha : SymReg q a) : TSymReg q (fun _ => a) t := by
  obtain ⟨A, hA, h⟩ := ha.reg
  exact ⟨ha.per.mono (fun h _ => h), A, hA, fun x ξ hξ => (h x ξ hξ).extend⟩

theorem Band.extend (ha : Band p q A a) : TBand p q A (fun _ => a) t :=
  ⟨ha.reg.extend, fun x ξ hξ => (ha.good x ξ hξ).extend⟩

theorem CompactBand.tsupp (ha : CompactBand p q A a)
    (h : Ev ((x, ξ) ∈ tsupport a)) : ‖ξ‖ ≐ₛ p :=
  closure_same (S := Function.support a) (x := (x, ξ))
    (f := fun z : PS n => ‖z.2‖) (.of_forall fun [_] => continuous_snd.norm.continuousAt)
    (fun z => ha.supp (x := z.1) (ξ := z.2)) h

theorem CompactBand.extend (ha : CompactBand p q A a) :
    TCompactBand p q A (fun _ => a) t where
  per := ha.per.mono fun h _ => h
  good x ξ := (ha.good x ξ).extend
  supp := by
    intro x ξ h
    exact closure_same (S := Function.support (fun z : ℝ × PS n => a z.2))
      (x := (t, x, ξ)) (f := fun z : ℝ × PS n => ‖z.2.2‖)
      (.of_forall fun [_] => continuous_snd.snd.norm.continuousAt)
      (fun z => ha.supp (x := z.2.1) (ξ := z.2.2)) h

end

theorem phaseCost_tame (hp : Tame p) (hq : Tame q) (d : List (PhaseDir n)) :
    Tame (phaseCost p q d) := by
  unfold phaseCost
  induction d with
  | nil => exact .one
  | cons i _ h => cases i with
    | inl _ => exact hq.mul h
    | inr _ => exact hp.inv.mul h

omit [Freq] in
private theorem symbol_sum_aux {Y : Type} [AddCommMonoid Y] {P : Hy Y → Prop}
    (h0 : P 0) (ha : ∀ u v : Hy Y, P u → P v → P (u + v))
    {ι : Type*} {S : Finset ι} {a : Hy (ι → Y)} (h : ∀ i ∈ S, P (a i)) :
    P (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ha _ _ (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

namespace TSymReg

variable {a g : Hy (ℝ → PS n → E)}

theorem congr (ha : TSymReg q a t) (he : Ev (a = g)) :
    TSymReg q g t := by
  obtain ⟨A, hA, h⟩ := ha.reg
  exact ⟨(ha.per.and he).mono (fun ⟨h, e⟩ => e ▸ h), A, hA, fun x ξ hξ =>
    (h x ξ hξ).congr (he.mono fun e => by rw [e])⟩

theorem mono_freq (ha : TSymReg q a t) (hq : Ev (q ≠ 0)) (h : q ≲ₛ q') :
    TSymReg q' a t := by
  obtain ⟨A, hA, hg⟩ := ha.reg
  exact ⟨ha.per, A, hA, fun x ξ hξ => (hg x ξ hξ).rescale hq ev_one_ne hq h .rfl h⟩

theorem const {v : Hy E} (hv : ‖v‖ ≲[poly] 1) :
    TSymReg q (fun _ (_ : PS n) => v) t := by
  refine ⟨.of_forall (fun _ _ _ _ => rfl), ?_⟩
  rcases tame_or_tiny hv with h | h
  · exact ⟨_, h, fun _ _ _ => .const .rfl⟩
  · exact ⟨1, .one, fun _ _ _ => .const (h.small .one)⟩

theorem zero : TSymReg q (fun _ (_ : PS n) => (0 : E)) t :=
  const (.const _)

theorem add (ha : TSymReg q a t) (hg : TSymReg q g t) :
    TSymReg q (a + g) t := by
  refine ⟨(ha.per.and hg.per).mono (fun h _ _ _ _ => congrArg₂ (· + ·) (h.1 ..) (h.2 ..)), ?_⟩
  obtain ⟨A, hA, ha⟩ := ha.reg
  obtain ⟨B, hB, hg⟩ := hg.reg
  obtain ⟨D, hD, haD, hgD⟩ := exists_pair_envelope hA.1 hB.1
  exact ⟨D, hD, fun x ξ hξ => ((ha x ξ hξ).mono haD).add ((hg x ξ hξ).mono hgD)⟩

theorem map (L : E →L[ℝ] F) (ha : TSymReg q a t) :
    TSymReg q (fun s z => L (a s z)) t := by
  obtain ⟨A, hA, hg⟩ := ha.reg
  exact ⟨ha.per.mono (fun h _ _ _ _ => congrArg L (h ..)),
    A, hA, fun x ξ h => (hg x ξ h).map L⟩

theorem neg (ha : TSymReg q a t) : TSymReg q (-a) t :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : TSymReg q a t) (hg : TSymReg q g t) :
    TSymReg q (a - g) t := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → ℝ → PS n → E)}
    (h : ∀ i ∈ S, TSymReg q (a i) t) :
    TSymReg q (∑ i ∈ S, a i) t :=
  symbol_sum_aux (P := fun v => TSymReg q v t) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (ℝ → MSym n I J)} (ha : TSymReg q a t) :
    TSymReg q (fun s z => (a s z)ᴴ) t := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → PS n → F)}
    (ha : TSymReg q a t) (hg : TSymReg q g t) :
    TSymReg q (fun s z => L (a s z) (g s z)) t := by
  obtain ⟨A, hA, ha'⟩ := ha.reg
  obtain ⟨B, hB, hg'⟩ := hg.reg
  exact ⟨(ha.per.and hg.per).mono (fun h _ _ _ _ =>
    congrArg₂ (fun x y => L x y) (h.1 ..) (h.2 ..)),
    A * B, hA.mul hB, fun x ξ h => (ha' x ξ h).bilinear L (hg' x ξ h)⟩

theorem mat_mul {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TSymReg q a t) (hg : TSymReg q g t) :
    TSymReg q (fun s z => a s z * g s z) t :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : TSymReg q a t) :
    TSymReg q (v • a) t :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : TSymReg q a t)
    (hv : ‖v‖ ≲[poly] 1) :
    TSymReg q (v • a) t :=
  (const hv).bilinear (ContinuousLinearMap.lsmul ℝ R) ha

end

protected theorem pzs (ha : TSymReg q a t)
    (hq : Scale q) (d : List (PhaseDir n)) :
    TSymReg q (fun s => pzs d (a s)) t := by
  obtain ⟨A, hA, hg⟩ := ha.reg
  exact ⟨ha.per.mono (fun h s => tper_xy_pzs (h s) d),
    _, hA.mul (phaseCost_tame .one hq.tame d), fun x ξ h =>
    (hg x ξ h).pzs hq.tame.nz ev_one_ne hq.tame.nz d⟩

protected theorem px (ha : TSymReg q a t) (hq : Scale q) (i : Fin n) :
    TSymReg q (fun s => px i (a s)) t :=
  ha.pzs hq [.inl i]

protected theorem pξ (ha : TSymReg q a t) (hq : Scale q) (i : Fin n) :
    TSymReg q (fun s => pξ i (a s)) t :=
  ha.pzs hq [.inr i]

protected theorem hTime (ha : TSymReg q a t) (hq : Scale q) :
    TSymReg q (hTime a) t := by
  obtain ⟨A, hA, hg⟩ := ha.reg
  exact ⟨ha.per.mono (fun h => tper_hTime h), A * q, hA.mul hq.tame,
    fun x ξ h => (hg x ξ h).hTime hq.tame.nz ev_one_ne hq.tame.nz⟩

protected theorem mixTerm {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TSymReg q a t) (hg : TSymReg q g t)
    (hq : Scale q) (σ : Mix) (j : ℕ) :
    TSymReg q (fun s => mixTerm σ j (a s) (g s)) t := by
  obtain ⟨A, hA, ha'⟩ := ha.reg
  obtain ⟨B, hB, hg'⟩ := hg.reg
  exact ⟨(ha.per.and hg.per).mono (fun h s => tper_xy_mixTerm (h.1 s) (h.2 s) σ j),
    _, (hA.mul hB).mul ((hq.tame.div .one).pow j), fun x ξ h =>
    (ha' x ξ h).mixTerm (hg' x ξ h) hq.tame.nz ev_one_ne hq.tame.nz σ j⟩

end TSymReg

namespace TBand

variable {a g : Hy (ℝ → PS n → E)}

theorem congr (ha : TBand p q A a t) (he : Ev (a = g)) :
    TBand p q A g t :=
  ⟨ha.reg.congr he,
    fun x ξ h => (ha.good x ξ h).congr (he.mono fun e => by rw [e])⟩

theorem mono (ha : TBand p q A a t) (h : A ≲ₛ B) :
    TBand p q B a t :=
  ⟨ha.reg, fun x ξ hξ => (ha.good x ξ hξ).mono h⟩

theorem rescale (ha : TBand p q A a t) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (hp' : p ≐ₛ p') (hq' : q ≲ₛ q') : TBand p' q' A a t :=
  ⟨ha.reg.mono_freq hq hq', fun x ξ h =>
    (ha.good x ξ (by fgrow [h, hp'])).rescale hq hp hq hq' hp'.2 hq'⟩

theorem const {v : Hy E} (hv : ‖v‖ ≲ₛ A) (hA : Tame A) :
    TBand p q A (fun _ (_ : PS n) => v) t :=
  ⟨.const ((hv.mono subpow_le_poly).trans hA.1), fun _ _ _ => .const hv⟩

theorem zero : TBand p q A (fun _ (_ : PS n) => (0 : E)) t :=
  ⟨.zero, fun _ _ _ => .zero⟩

theorem add (ha : TBand p q A a t) (hg : TBand p q A g t) :
    TBand p q A (a + g) t :=
  ⟨ha.reg.add hg.reg, fun x ξ h => (ha.good x ξ h).add (hg.good x ξ h)⟩

theorem map (L : E →L[ℝ] F) (ha : TBand p q A a t) :
    TBand p q A (fun s z => L (a s z)) t :=
  ⟨ha.reg.map L, fun x ξ h => (ha.good x ξ h).map L⟩

theorem neg (ha : TBand p q A a t) : TBand p q A (-a) t :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : TBand p q A a t) (hg : TBand p q A g t) :
    TBand p q A (a - g) t := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → ℝ → PS n → E)}
    (h : ∀ i ∈ S, TBand p q A (a i) t) :
    TBand p q A (∑ i ∈ S, a i) t :=
  symbol_sum_aux (P := fun v => TBand p q A v t) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (ℝ → MSym n I J)} (ha : TBand p q A a t) :
    TBand p q A (fun s z => (a s z)ᴴ) t := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → PS n → F)}
    (ha : TBand p q A a t) (hg : TBand p q B g t) :
    TBand p q (A * B) (fun s z => L (a s z) (g s z)) t :=
  ⟨ha.reg.bilinear L hg.reg, fun x ξ h => (ha.good x ξ h).bilinear L (hg.good x ξ h)⟩

theorem mat_mul {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TBand p q A a t) (hg : TBand p q B g t) :
    TBand p q (A * B) (fun s z => a s z * g s z) t :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : TBand p q A a t) :
    TBand p q A (v • a) t :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : TBand p q A a t)
    (hv : ‖v‖ ≲ₛ B) (hB : Tame B) :
    TBand p q (B * A) (v • a) t :=
  (const hv hB).bilinear (ContinuousLinearMap.lsmul ℝ R) ha

end

protected theorem pzs (ha : TBand p q A a t)
    (hp : Scale p) (hq : Scale q) (d : List (PhaseDir n)) :
    TBand p q (A * phaseCost p q d) (fun s => pzs d (a s)) t :=
  ⟨ha.reg.pzs hq d, fun x ξ h =>
    (ha.good x ξ h).pzs hq.tame.nz hp.tame.nz hq.tame.nz d⟩

protected theorem px (ha : TBand p q A a t) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    TBand p q (A * q) (fun s => px i (a s)) t := by
  simpa only [phaseCost, Micro.pzs, pz_inl, List.map_cons, Sum.elim_inl, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inl i]

protected theorem pξ (ha : TBand p q A a t) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    TBand p q (A * p⁻¹) (fun s => pξ i (a s)) t := by
  simpa only [phaseCost, Micro.pzs, pz_inr, List.map_cons, Sum.elim_inr, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inr i]

protected theorem hTime (ha : TBand p q A a t) (hp : Scale p) (hq : Scale q) :
    TBand p q (A * q) (hTime a) t :=
  ⟨ha.reg.hTime hq, fun x ξ h =>
    (ha.good x ξ h).hTime hq.tame.nz hp.tame.nz hq.tame.nz⟩

protected theorem mixTerm {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TBand p q A a t) (hg : TBand p q B g t)
    (hp : Scale p) (hq : Scale q) (σ : Mix) (j : ℕ) :
    TBand p q (A * B * (q / p) ^ j) (fun s => mixTerm σ j (a s) (g s)) t :=
  ⟨ha.reg.mixTerm hg.reg hq σ j, fun x ξ h =>
    (ha.good x ξ h).mixTerm (hg.good x ξ h) hq.tame.nz hp.tame.nz hq.tame.nz σ j⟩

end TBand

namespace TCompactBand

variable {a g : Hy (ℝ → PS n → E)}

theorem congr (ha : TCompactBand p q A a t) (he : Ev (a = g)) :
    TCompactBand p q A g t := by
  refine ⟨(ha.per.and he).mono (fun ⟨h, e⟩ => e ▸ h), fun x ξ =>
    (ha.good x ξ).congr (he.mono fun e => by rw [e]), ?_⟩
  intro x ξ h
  exact ha.supp ((he.and h).mono fun ⟨e, h⟩ => e.symm ▸ h)

theorem mono (ha : TCompactBand p q A a t) (h : A ≲ₛ B) :
    TCompactBand p q B a t :=
  ⟨ha.per, fun x ξ => (ha.good x ξ).mono h, ha.supp⟩

theorem rescale (ha : TCompactBand p q A a t) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (hp' : p ≐ₛ p') (hq' : q ≲ₛ q') : TCompactBand p' q' A a t :=
  ⟨ha.per, fun x ξ => (ha.good x ξ).rescale hq hp hq hq' hp'.2 hq',
    fun _ _ h => by fgrow [ha.supp h, hp']⟩

theorem band (ha : TCompactBand p q A a t) (hp : Scale p) (hq : Scale q) (hA : Tame A) :
    TBand p q A a t :=
  ⟨⟨ha.per, A, hA, fun x ξ _ =>
    (ha.good x ξ).rescale hq.tame.nz hp.tame.nz hq.tame.nz .rfl hp.lower .rfl⟩,
    fun x ξ _ => ha.good x ξ⟩

theorem zero : TCompactBand p q A (fun _ (_ : PS n) => (0 : E)) t :=
  .make (.of_forall (fun _ _ _ _ => rfl)) (fun _ _ _ => .of_forall .rfl)
    fun _ _ _ => .zero

theorem add (ha : TCompactBand p q A a t) (hg : TCompactBand p q A g t) :
    TCompactBand p q A (a + g) t := by
  refine .make ((ha.per.and hg.per).mono (fun h _ _ _ _ =>
    congrArg₂ (· + ·) (h.1 ..) (h.2 ..))) ?_ (fun x ξ _ => (ha.good x ξ).add (hg.good x ξ))
  intro x ξ h
  filter_upwards [ha.off (x := x) h, hg.off (x := x) h] with _ ha hg
  filter_upwards [ha, hg] with z ha hg
  exact (congrArg₂ (· + ·) ha hg).trans (zero_add 0)

theorem map (L : E →L[ℝ] F) (ha : TCompactBand p q A a t) :
    TCompactBand p q A (fun s z => L (a s z)) t := by
  refine .make (ha.per.mono (fun h _ _ _ _ => congrArg L (h ..)))
    ?_ (fun x ξ _ => (ha.good x ξ).map L)
  exact fun x ξ h => (ha.off (x := x) h).mono fun h =>
    h.mono fun _ e => (congrArg L e).trans (map_zero L)

theorem neg (ha : TCompactBand p q A a t) : TCompactBand p q A (-a) t :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : TCompactBand p q A a t) (hg : TCompactBand p q A g t) :
    TCompactBand p q A (a - g) t := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → ℝ → PS n → E)}
    (h : ∀ i ∈ S, TCompactBand p q A (a i) t) :
    TCompactBand p q A (∑ i ∈ S, a i) t :=
  symbol_sum_aux (P := fun v => TCompactBand p q A v t) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (ℝ → MSym n I J)} (ha : TCompactBand p q A a t) :
    TCompactBand p q A (fun s z => (a s z)ᴴ) t := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (ℝ → PS n → F)}
    (ha : TCompactBand p q A a t) (hg : TCompactBand p q B g t) :
    TCompactBand p q (A * B) (fun s z => L (a s z) (g s z)) t := by
  refine .make ((ha.per.and hg.per).mono (fun h _ _ _ _ =>
    congrArg₂ (fun x y => L x y) (h.1 ..) (h.2 ..))) ?_
    (fun x ξ _ => (ha.good x ξ).bilinear L (hg.good x ξ))
  exact fun x ξ h => (hg.off (x := x) h).mono fun h => h.mono fun z e =>
    (congrArg (L (a z.1 z.2)) e).trans (map_zero _)

theorem mat_mul {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TCompactBand p q A a t) (hg : TCompactBand p q B g t) :
    TCompactBand p q (A * B) (fun s z => a s z * g s z) t :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : TCompactBand p q A a t) :
    TCompactBand p q A (v • a) t :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : TCompactBand p q A a t)
    (hv : ‖v‖ ≲ₛ B) :
    TCompactBand p q (B * A) (v • a) t := by
  refine .make (ha.per.mono (fun h _ _ _ _ => congrArg (v • ·) (h ..))) ?_
    (fun x ξ _ => (ha.good x ξ).const_smul hv)
  exact fun x ξ h => (ha.off (x := x) h).mono fun h =>
    h.mono fun _ e => (congrArg (v • ·) e).trans (smul_zero v)

end

protected theorem pzs (ha : TCompactBand p q A a t)
    (hp : Scale p) (hq : Scale q) (d : List (PhaseDir n)) :
    TCompactBand p q (A * phaseCost p q d) (fun s => pzs d (a s)) t := by
  exact .make (ha.per.mono (fun h s => tper_xy_pzs (h s) d))
    (fun _ _ h => (ha.off h).mono fun e => pzs_germ_zero e d)
    (fun x ξ _ => (ha.good x ξ).pzs hq.tame.nz hp.tame.nz hq.tame.nz d)

protected theorem px (ha : TCompactBand p q A a t) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    TCompactBand p q (A * q) (fun s => px i (a s)) t := by
  simpa only [phaseCost, Micro.pzs, pz_inl, List.map_cons, Sum.elim_inl, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inl i]

protected theorem pξ (ha : TCompactBand p q A a t) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    TCompactBand p q (A * p⁻¹) (fun s => pξ i (a s)) t := by
  simpa only [phaseCost, Micro.pzs, pz_inr, List.map_cons, Sum.elim_inr, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inr i]

protected theorem hTime (ha : TCompactBand p q A a t) (hp : Scale p) (hq : Scale q) :
    TCompactBand p q (A * q) (hTime a) t :=
  .make (ha.per.mono (fun h => tper_hTime h))
    (fun _ _ h => (ha.off h).mono fun e => hTime_germ_zero e)
    (fun x ξ _ => (ha.good x ξ).hTime hq.tame.nz hp.tame.nz hq.tame.nz)

protected theorem mixTerm {a : Hy (ℝ → MSym n J K)} {g : Hy (ℝ → MSym n I J)}
    (ha : TCompactBand p q A a t) (hg : TCompactBand p q B g t)
    (hp : Scale p) (hq : Scale q) (σ : Mix) (j : ℕ) :
    TCompactBand p q (A * B * (q / p) ^ j) (fun s => mixTerm σ j (a s) (g s)) t :=
  .make ((ha.per.and hg.per).mono (fun h s => tper_xy_mixTerm (h.1 s) (h.2 s) σ j))
    (fun _ _ h => (ha.off h).mono fun e => mixTerm_germ_zero (.inl e) σ j)
    (fun x ξ _ => (ha.good x ξ).mixTerm (hg.good x ξ) hq.tame.nz hp.tame.nz hq.tame.nz σ j)

end TCompactBand

namespace SymReg

variable {a g : Hy (PS n → E)}

theorem at_zero (ha : SymReg q a) : TSymReg q (fun _ => a) 0 := ha.extend

theorem congr (ha : SymReg q a) (he : Ev (a = g)) :
    SymReg q g := by
  exact (ha.at_zero.congr (he.mono fun h => by rw [h])).slice

theorem mono_freq (ha : SymReg q a) (hq : Ev (q ≠ 0)) (h : q ≲ₛ q') :
    SymReg q' a :=
  (ha.at_zero.mono_freq hq h).slice

theorem const {v : Hy E} (hv : ‖v‖ ≲[poly] 1) :
    SymReg q (fun (_ : PS n) => v) :=
  (TSymReg.const (t := 0) hv).slice

theorem zero : SymReg q (fun (_ : PS n) => (0 : E)) :=
  const (.const _)

theorem add (ha : SymReg q a) (hg : SymReg q g) :
    SymReg q (a + g) :=
  (ha.at_zero.add hg.at_zero).slice

theorem map (L : E →L[ℝ] F) (ha : SymReg q a) :
    SymReg q (fun z => L (a z)) :=
  (ha.at_zero.map L).slice

theorem neg (ha : SymReg q a) : SymReg q (-a) :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : SymReg q a) (hg : SymReg q g) :
    SymReg q (a - g) := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ S, SymReg q (a i)) :
    SymReg q (∑ i ∈ S, a i) :=
  symbol_sum_aux (P := fun v => SymReg q v) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (MSym n I J)} (ha : SymReg q a) :
    SymReg q (fun z => (a z)ᴴ) := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (PS n → F)}
    (ha : SymReg q a) (hg : SymReg q g) :
    SymReg q (fun z => L (a z) (g z)) :=
  (ha.at_zero.bilinear L hg.at_zero).slice

theorem mat_mul {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : SymReg q a) (hg : SymReg q g) :
    SymReg q (fun z => a z * g z) :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : SymReg q a) :
    SymReg q (v • a) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : SymReg q a)
    (hv : ‖v‖ ≲[poly] 1) :
    SymReg q (v • a) :=
  (ha.at_zero.const_smul hv).slice

end

protected theorem pzs (ha : SymReg q a)
    (hq : Scale q) (d : List (PhaseDir n)) :
    SymReg q (pzs d a) :=
  (ha.at_zero.pzs hq d).slice

protected theorem px (ha : SymReg q a) (hq : Scale q) (i : Fin n) :
    SymReg q (px i a) :=
  ha.pzs hq [.inl i]

protected theorem pξ (ha : SymReg q a) (hq : Scale q) (i : Fin n) :
    SymReg q (pξ i a) :=
  ha.pzs hq [.inr i]

protected theorem mixTerm {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (σ : Mix) (j : ℕ) :
    SymReg q (mixTerm σ j a g) :=
  (ha.at_zero.mixTerm hg.at_zero hq σ j).slice

end SymReg

namespace Band

variable {a g : Hy (PS n → E)}

theorem at_zero (ha : Band p q A a) : TBand p q A (fun _ => a) 0 := ha.extend

theorem congr (ha : Band p q A a) (he : Ev (a = g)) :
    Band p q A g := by
  exact (ha.at_zero.congr (he.mono fun h => by rw [h])).slice

theorem mono (ha : Band p q A a) (h : A ≲ₛ B) :
    Band p q B a :=
  ⟨ha.reg, fun x ξ hξ => (ha.good x ξ hξ).mono h⟩

theorem rescale (ha : Band p q A a) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (hp' : p ≐ₛ p') (hq' : q ≲ₛ q') : Band p' q' A a :=
  (ha.at_zero.rescale hp hq hp' hq').slice

theorem const {v : Hy E} (hv : ‖v‖ ≲ₛ A) (hA : Tame A) :
    Band p q A (fun (_ : PS n) => v) :=
  ⟨.const ((hv.mono subpow_le_poly).trans hA.1), fun _ _ _ => .const hv⟩

theorem zero : Band p q A (fun (_ : PS n) => (0 : E)) :=
  ⟨.zero, fun _ _ _ => .zero⟩

theorem add (ha : Band p q A a) (hg : Band p q A g) :
    Band p q A (a + g) :=
  (ha.at_zero.add hg.at_zero).slice

theorem map (L : E →L[ℝ] F) (ha : Band p q A a) :
    Band p q A (fun z => L (a z)) :=
  (ha.at_zero.map L).slice

theorem neg (ha : Band p q A a) : Band p q A (-a) :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : Band p q A a) (hg : Band p q A g) :
    Band p q A (a - g) := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ S, Band p q A (a i)) :
    Band p q A (∑ i ∈ S, a i) :=
  symbol_sum_aux (P := fun v => Band p q A v) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (MSym n I J)} (ha : Band p q A a) :
    Band p q A (fun z => (a z)ᴴ) := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (PS n → F)}
    (ha : Band p q A a) (hg : Band p q B g) :
    Band p q (A * B) (fun z => L (a z) (g z)) :=
  (ha.at_zero.bilinear L hg.at_zero).slice

theorem mat_mul {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : Band p q A a) (hg : Band p q B g) :
    Band p q (A * B) (fun z => a z * g z) :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : Band p q A a) :
    Band p q A (v • a) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : Band p q A a)
    (hv : ‖v‖ ≲ₛ B) (hB : Tame B) :
    Band p q (B * A) (v • a) :=
  (ha.at_zero.const_smul hv hB).slice

end

protected theorem pzs (ha : Band p q A a)
    (hp : Scale p) (hq : Scale q) (d : List (PhaseDir n)) :
    Band p q (A * phaseCost p q d) (pzs d a) :=
  (ha.at_zero.pzs hp hq d).slice

protected theorem px (ha : Band p q A a) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    Band p q (A * q) (px i a) := by
  simpa only [phaseCost, Micro.pzs, pz_inl, List.map_cons, Sum.elim_inl, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inl i]

protected theorem pξ (ha : Band p q A a) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    Band p q (A * p⁻¹) (pξ i a) := by
  simpa only [phaseCost, Micro.pzs, pz_inr, List.map_cons, Sum.elim_inr, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inr i]

protected theorem mixTerm {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : Band p q A a) (hg : Band p q B g)
    (hp : Scale p) (hq : Scale q) (σ : Mix) (j : ℕ) :
    Band p q (A * B * (q / p) ^ j) (mixTerm σ j a g) :=
  (ha.at_zero.mixTerm hg.at_zero hp hq σ j).slice

end Band

namespace CompactBand

variable {a g : Hy (PS n → E)}

theorem at_zero (ha : CompactBand p q A a) : TCompactBand p q A (fun _ => a) 0 := ha.extend

theorem congr (ha : CompactBand p q A a) (he : Ev (a = g)) :
    CompactBand p q A g := by
  exact (ha.at_zero.congr (he.mono fun h => by rw [h])).slice

theorem mono (ha : CompactBand p q A a) (h : A ≲ₛ B) :
    CompactBand p q B a :=
  ⟨ha.per, fun x ξ => (ha.good x ξ).mono h, ha.supp⟩

theorem rescale (ha : CompactBand p q A a) (hp : Ev (p ≠ 0)) (hq : Ev (q ≠ 0))
    (hp' : p ≐ₛ p') (hq' : q ≲ₛ q') : CompactBand p' q' A a :=
  (ha.at_zero.rescale hp hq hp' hq').slice

theorem band (ha : CompactBand p q A a) (hp : Scale p) (hq : Scale q) (hA : Tame A) :
    Band p q A a :=
  (ha.at_zero.band hp hq hA).slice

theorem zero : CompactBand p q A (fun (_ : PS n) => (0 : E)) :=
  (TCompactBand.zero (t := 0)).slice

theorem add (ha : CompactBand p q A a) (hg : CompactBand p q A g) :
    CompactBand p q A (a + g) :=
  (ha.at_zero.add hg.at_zero).slice

theorem map (L : E →L[ℝ] F) (ha : CompactBand p q A a) :
    CompactBand p q A (fun z => L (a z)) :=
  (ha.at_zero.map L).slice

theorem neg (ha : CompactBand p q A a) : CompactBand p q A (-a) :=
  ha.map (-ContinuousLinearMap.id ℝ E)

theorem sub (ha : CompactBand p q A a) (hg : CompactBand p q A g) :
    CompactBand p q A (a - g) := by
  simp only [sub_eq_add_neg]
  exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → PS n → E)}
    (h : ∀ i ∈ S, CompactBand p q A (a i)) :
    CompactBand p q A (∑ i ∈ S, a i) :=
  symbol_sum_aux (P := fun v => CompactBand p q A v) (a := a) .zero (fun _ _ => .add) h

theorem conjTranspose {a : Hy (MSym n I J)} (ha : CompactBand p q A a) :
    CompactBand p q A (fun z => (a z)ᴴ) := ha.map adjCLM

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (PS n → F)}
    (ha : CompactBand p q A a) (hg : CompactBand p q B g) :
    CompactBand p q (A * B) (fun z => L (a z) (g z)) :=
  (ha.at_zero.bilinear L hg.at_zero).slice

theorem mat_mul {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : CompactBand p q A a) (hg : CompactBand p q B g) :
    CompactBand p q (A * B) (fun z => a z * g z) :=
  ha.bilinear cmatMulL hg

section
variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

theorem const_smul_std (v : R) (ha : CompactBand p q A a) :
    CompactBand p q A (v • a) :=
  ha.map (ContinuousLinearMap.lsmul ℝ R v)

theorem const_smul {v : Hy R} (ha : CompactBand p q A a)
    (hv : ‖v‖ ≲ₛ B) :
    CompactBand p q (B * A) (v • a) :=
  (ha.at_zero.const_smul hv).slice

end

protected theorem pzs (ha : CompactBand p q A a)
    (hp : Scale p) (hq : Scale q) (d : List (PhaseDir n)) :
    CompactBand p q (A * phaseCost p q d) (pzs d a) :=
  (ha.at_zero.pzs hp hq d).slice

protected theorem px (ha : CompactBand p q A a) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    CompactBand p q (A * q) (px i a) := by
  simpa only [phaseCost, Micro.pzs, pz_inl, List.map_cons, Sum.elim_inl, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inl i]

protected theorem pξ (ha : CompactBand p q A a) (hp : Scale p) (hq : Scale q) (i : Fin n) :
    CompactBand p q (A * p⁻¹) (pξ i a) := by
  simpa only [phaseCost, Micro.pzs, pz_inr, List.map_cons, Sum.elim_inr, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one] using ha.pzs hp hq [.inr i]

protected theorem mixTerm {a : Hy (MSym n J K)} {g : Hy (MSym n I J)}
    (ha : CompactBand p q A a) (hg : CompactBand p q B g)
    (hp : Scale p) (hq : Scale q) (σ : Mix) (j : ℕ) :
    CompactBand p q (A * B * (q / p) ^ j) (mixTerm σ j a g) :=
  (ha.at_zero.mixTerm hg.at_zero hp hq σ j).slice

end CompactBand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
