module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.Analysis.AsymptoticField.FourierTransform.Estimate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Slide
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Axial Fourier multipliers

We construct an axial Fourier multiplier sampled against coordinates in
a second tile. As well as mapping fields to fields, this is liftable.
Ordinary Fourier multipliers on slabs are a special case.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter
open scoped Topology FastPack

variable [Scale]

namespace TrigonometricField

lemma pd_z_fun (f : TrigonometricField zTile) :
    ⇑(pd 1 f) = dirDerivWithin univ 1 f := funext fun _ => pd_apply _ _ trivial

end TrigonometricField

namespace Axial

open Function TrigonometricField

/-! ## Weighted kernel estimate -/

/-- A symbol with a bounded weighted kernel: this gives uniform sup-norm
bounds on the operator. -/
structure Safe (m : 𝓡 → 𝓒) (C : ℝ) : Prop where
  test : Test m
  bound (y : 𝓡) : ‖y‖ * ‖icft m y‖ ≤ C

variable {m : 𝓡 → 𝓒} {C : ℝ}

theorem Safe.nonneg (hm : Safe m C) : 0 ≤ C := by simpa using hm.bound 0

theorem Safe.norm_cmul (hm : Safe m C) {f : 𝓡 → 𝓒} (hf : Regular f) {M : ℝ}
    (h : ∀ y, ‖f y‖ ≤ M) (z : 𝓡) : ‖cmul m f z‖ ≤ C * M :=
  norm_cmul_le_kernel hm.test hf hm.bound (fun _ _ => h _) ((norm_nonneg _).trans (h 0))

/-! ## Axial sampling -/

variable {τ : Tile 𝓡}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Apply a parameter-dependent multiplier in z, read at z = z(x).
Allow the kernel to vary under a weighted jet bound. -/
structure Sampler (b : Tile E) (C : ℝ) where
  m : E → 𝓡 → 𝓒
  z : E → 𝓡
  test : TestOn m b.dom
  maps_z : b.Maps zTile z
  kernel : ∀ x ∈ b.dom, ∀ y : 𝓡, ∃ B,
    JetBound b.cap (fun p => icft (m p) y) x B ∧ ‖y‖ * B ≤ C

namespace Sampler

variable {b : Tile E} (S : Sampler b C)

lemma safe {x} (hx : x ∈ b.dom) : Safe (S.m x) C where
  test := S.test.test hx
  bound y :=
    let ⟨_, hj, hk⟩ := S.kernel x hx y
    (mul_le_mul_of_nonneg_left hj.norm (norm_nonneg y)).trans hk

/-- Axial translation in a space-time family. -/
private def translate (f : TrigonometricField (τ.prod zTile)) (p : 𝓡 × E) (r : 𝓡) : 𝓒 :=
  f (p.1, S.z p.2 + r)

private lemma translate_reg (f : TrigonometricField (τ.prod zTile)) :
    RegularOn (uncurry (S.translate f)) ((τ.prod b).dom ×ˢ univ) :=
  f.reg.comp (RegularOn.id.fst.fst.prod
      ((S.maps_z.reg.comp RegularOn.id.fst.snd fun _ hp => hp.1.2).add RegularOn.id.snd))
    (fun _ hp => ⟨hp.1.1, trivial⟩)

private lemma translate_jet (f : TrigonometricField (τ.prod zTile))
    {p} (hp : p ∈ (τ.prod b).dom) (r : 𝓡) :
    JetBound (τ.prod b).cap (fun p' => S.translate f p' r) p ‖f‖ := by
  let := b.model
  let := b.finite
  have hz := (S.maps_z.comp_snd (c := τ)).cjetMap hp
  exact (f.jet (show (p.1, S.z p.2 + r) ∈ (τ.prod zTile).dom from ⟨hp.1, trivial⟩)).comp
    (x := p) (f := fun q => (q.1, S.z q.2 + r))
    (((Tile.Maps.fst (a := τ) (b := b)).cjetMap hp).prod (hz.add_const r))

private lemma family (f : TrigonometricField (τ.prod zTile)) :
    ∃ g : TrigonometricField (τ.prod b), ∀ t ∈ τ.dom, ∀ x ∈ b.dom,
      lslice t g x = cmul (S.m x) (lslice t f) (S.z x) := by
  let := b.model
  let := b.finite
  have hm : TestOn (fun p => S.m p.2) (τ.prod b).dom :=
    S.test.comp RegularOn.id.snd fun _ hp => hp.2
  have h : (τ.prod b).Fits (fun p => cmul (S.m p.2) (S.translate f p) 0) := by
    refine ⟨hm.regularOn_cmul (S.translate_reg f) (τ.prod b).isOpen 0,
      C * ‖f‖, fun p hp => ?_⟩
    refine hm.cjet_cmul_kernel (S.translate_reg f) (τ.prod b).isOpen hp
      (fun y => ?_) (S.translate_jet f hp) 0
    obtain ⟨_, hj, hk⟩ := S.kernel _ hp.2 y
    exact ⟨_, hj.comp_snd (fun _ hv => hv.2), hk⟩
  refine ⟨of _ h, fun t ht x hx => ?_⟩
  have he : S.translate f (t, x) = fun r => lslice t f (S.z x + r) :=
    funext fun _ => (lslice_apply f ht trivial).symm
  rw [lslice_apply _ ht hx, of_apply _ h (show (t, x) ∈ (τ.prod b).dom from ⟨ht, hx⟩), he,
      cmul_translate, add_zero]

private lemma single (f : TrigonometricField zTile) :
    ∃ g : TrigonometricField b, ∀ x ∈ b.dom, g x = cmul (S.m x) f (S.z x) := by
  obtain ⟨g, hg⟩ := S.family (τ := zTile) (snd f)
  refine ⟨lslice 0 g, fun x hx => ?_⟩
  rw [hg 0 trivial x hx, lslice_snd]

private def lin : TrigonometricField zTile →ₗ[𝓒] TrigonometricField b where
  toFun f := (S.single f).choose
  map_add' f g := by
    refine TrigonometricField.ext fun x hx => ?_
    rw [TrigonometricField.add_apply, (S.single ..).choose_spec x hx, (S.single ..).choose_spec x hx,
        (S.single ..).choose_spec x hx]
    exact congrFun (cmul_add (S.test.test hx) f.reg g.reg) _
  map_smul' z f := by
    refine TrigonometricField.ext fun x hx => ?_
    rw [TrigonometricField.smul_apply, (S.single ..).choose_spec x hx, (S.single ..).choose_spec x hx]
    exact congrFun (cmul_smul (S.test.test hx) f.reg z) _

private lemma norm_lin (f : TrigonometricField zTile) : ‖S.lin f‖ ≤ C * ‖f‖ :=
  TrigonometricField.norm_le fun x hx => by
    change ‖(S.single f).choose x‖ ≤ _
    rw [(S.single ..).choose_spec x hx]
    exact (S.safe hx).norm_cmul f.reg (norm_apply_le f) _

/-- Sampler acting on fields. -/
@[no_expose] def readout : TrigonometricField zTile →L[𝓒] TrigonometricField b :=
  S.lin.mkContinuous C S.norm_lin

lemma norm_readout (f : TrigonometricField zTile) : ‖S.readout f‖ ≤ C * ‖f‖ := S.norm_lin f

lemma readout_apply (f : TrigonometricField zTile) {x} (hx : x ∈ b.dom) :
    S.readout f x = cmul (S.m x) f (S.z x) :=
  (S.single ..).choose_spec _ hx

lemma liftable : Liftable S.readout := by
  intro τ f
  obtain ⟨g, hg⟩ := S.family f
  exact ⟨g, fun t ht => TrigonometricField.ext fun x hx => (hg t ht x hx).trans
    (S.readout_apply _ hx).symm⟩

end Sampler
end

/-! ## Axial multiplier with constant-in-x symbol -/

variable {t : 𝓡}

/-- Axial line at time `t`. -/
abbrev line (t : 𝓡) (f : TrigonometricField (τ.prod zTile)) : 𝓡 → 𝓒 := fun z => f (t, z)

theorem lslice_line (f : TrigonometricField (τ.prod zTile)) (ht : t ∈ τ.dom) :
    ⇑(lslice t f) = line t f :=
  funext fun _ => lslice_apply f ht trivial

theorem regular_line (ht : t ∈ τ.dom)
    (f : TrigonometricField (τ.prod zTile)) : Regular (line t f) := by
  rw [← lslice_line _ ht]; exact (lslice t f).reg

theorem dirDerivWithin_line (ht : t ∈ τ.dom) (f : TrigonometricField (τ.prod zTile)) :
    dirDerivWithin univ 1 (line t f) = line t (TrigonometricField.dz f) := by
  rw [← lslice_line _ ht, ← pd_z_fun, pd_lslice, lslice_line _ ht]; rfl

/-- Pointwise action of a multiplier in z only. -/
def mul (m : 𝓡 → 𝓒) (f : TrigonometricField (τ.prod zTile)) (x : 𝓡 × 𝓡) : 𝓒 :=
  cmul m (line x.1 f) x.2

namespace Safe

variable (hm : Safe m C)

private def sampler : Sampler zTile C where
  m _ := m
  z x := x
  test := hm.test.testOn_const _
  maps_z := .id
  kernel _ _ y := ⟨_, JetBound.const _, hm.bound y⟩

/-- Axial Fourier multiplier. -/
@[no_expose] def clm : TrigonometricField (τ.prod zTile) →L[𝓒] TrigonometricField (τ.prod zTile) :=
  hm.sampler.liftable.lift

theorem norm_clm (f : TrigonometricField (τ.prod zTile)) : ‖hm.clm f‖ ≤ C * ‖f‖ :=
  hm.sampler.liftable.norm_lift hm.nonneg hm.sampler.norm_readout f

theorem clm_apply (f : TrigonometricField (τ.prod zTile))
    {x} (hx : x ∈ (τ.prod zTile).dom) : hm.clm f x = mul m f x := by
  rcases x with ⟨t, z⟩
  rw [← lslice_apply _ hx.1 hx.2, clm, Liftable.lslice_lift _ _ hx.1,
    Sampler.readout_apply _ _ hx.2, lslice_line _ hx.1]
  rfl

theorem line_clm (f : TrigonometricField (τ.prod zTile)) (ht : t ∈ τ.dom) :
    line t (hm.clm f) = cmul m (line t f) :=
  funext fun _ => hm.clm_apply _ ⟨ht, trivial⟩

theorem clm_star {n : 𝓡 → 𝓒} {D : ℝ} (hn : Safe n D) (h : ∀ k, star (m (-k)) = n k)
    (f : TrigonometricField (τ.prod zTile)) :
    hm.clm (star f) = star (hn.clm f) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [TrigonometricField.star_apply, hm.clm_apply _ hx, hn.clm_apply _ hx, mul, mul, ← funext h]
  exact congrFun (cmul_star hm.test (regular_line hx.1 f)) _

theorem clm_fst_mul (u : TrigonometricField τ) (f : TrigonometricField (τ.prod zTile)) :
    hm.clm (fst u * f) = fst u * hm.clm f := by
  refine TrigonometricField.ext fun x hx => ?_
  have h : line x.1 (fst u * f) = u x.1 • line x.1 f :=
    funext fun z => congrArg (· * f (x.1, z)) (fst_apply u ⟨hx.1, trivial⟩)
  rw [TrigonometricField.mul_apply, fst_apply _ hx, hm.clm_apply _ hx, hm.clm_apply _ hx, mul, h,
    cmul_smul hm.test (regular_line hx.1 f)]
  rfl

theorem pd_clm (f : TrigonometricField (τ.prod zTile)) (v) :
    pd v (hm.clm f) = hm.clm (pd v f) := by
  have h := (hm.clm.restrictScalars 𝓡).hasFDerivAt.comp_hasDerivAt _ (f.hasDerivAt_slideBy v)
  refine ((hm.clm f).hasDerivAt_slideBy v).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_slideBy f v, eventually_slideBy (hm.clm f) v] with s hf hg
  refine TrigonometricField.ext fun x hx => ?_
  change _ = hm.clm (f.slideBy (s • v)) x
  rw [(hg x hx).2, hm.clm_apply _ (hg x hx).1, hm.clm_apply _ hx, mul, mul]
  have he : line x.1 (f.slideBy (s • v)) = fun z =>
      line (x.1 + s • v.1) f (s • v.2 + z) :=
    funext fun z => by rw [add_comm _ z]; exact (hf (x.1, z) ⟨hx.1, trivial⟩).2
  rw [he, cmul_translate, add_comm _ x.2]
  rfl

end Safe

/-- Order-zero symbol estimates; derivatives may be conormal. -/
structure OrderZero (m : 𝓡 → 𝓒) (C : ℝ) : Prop extends Safe m C where
  jet (k : 𝓡) : JetBound {v | ‖v‖ ≤ ‖k‖} m k C

theorem OrderZero.of_jet (h : Test m)
    (j : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k C) : OrderZero m C :=
  ⟨⟨h, norm_mul_icft_le h j⟩, j⟩

theorem OrderZero.mono {C' : ℝ} (hm : OrderZero m C) (h : C ≤ C') : OrderZero m C' :=
  .of_jet hm.test (fun k => (hm.jet k).mono h)

end Axial
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
