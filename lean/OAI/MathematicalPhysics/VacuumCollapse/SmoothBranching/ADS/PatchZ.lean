module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonPatchZAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin

/-!
# Patch regularity of the spacetime operators

Over the zoom field, all the basic curvature operators and variations
are regular. We include families, i.e., allow inputs and evaluation point
to vary over a parameter domain. This file provides rules for `zpatch`:

* polynomials from `EE`, `WAction.Raw`;
* field operators from `EE.Spot`, `WAction`, `WAction.Skin`.

See `PatchZ.API` for usage. Each field input should be jointly regular on
the graph of the evaluation point (`PatchZ.over`). Nondegeneracy conditions
are pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PatchZ

set_option autoImplicit false

public section

open scoped ZPatch

open ZoomCalc Ext
open scoped Matrix ZFast

variable [Zoom]
variable {X R : Type} [Arcs X] [KClose X] [Reps X R] {s : Set X}

/-! ## Polynomial operations -/

namespace Poly

variable {ι : Type} [Fintype ι]
variable {Λ μ : X → K} {v w : X → ι → K} {dv : X → ι → ι → K}
variable {g u h a b : X → Matrix ι ι K} {dg dh : X → ι → Matrix ι ι K}
variable {ddg ddh : X → ι → ι → Matrix ι ι K}
variable {Γ Δ : X → ι → ι → ι → K} {W : X → ι → ι → ι → ι → K}

open Lean in
local macro "poly_rule " dom:ident " : " op:ident args:ident* : command => do
  let fn := mkIdentFrom op (`OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE ++ op.getId)
  let hs := args.map fun i => mkIdentFrom i (i.getId.appendAfter "_reg")
  let binders ← (args.zip hs).mapM fun (a,h) =>
    `(bracketedBinder| ($h:ident : PatchZ $a $dom))
  let xs ← args.mapM fun a => `(($a x))
  `(@[zpatch] theorem $op $binders:bracketedBinder* :
      PatchZ (fun x => $fn $xs*) $dom := by
    zpatch [$hs,*] unfolding [$fn])

poly_rule s : pair g h
poly_rule s : sym v w
poly_rule s : rev g u h
poly_rule s : raise u h
poly_rule s : linInv u h
poly_rule s : linVol μ u h
poly_rule s : christ u dg
poly_rule s : linChrist u dg h dh
poly_rule s : dChrist u dg ddg
poly_rule s : curl W
poly_rule s : wedge Γ Δ
poly_rule s : riemannUp u dg ddg
poly_rule s : riemann g u dg ddg
poly_rule s : contract W
poly_rule s : ricci u dg ddg
poly_rule s : scalar u dg ddg
poly_rule s : einstein Λ g u dg ddg
poly_rule s : density Λ μ g u dg ddg
poly_rule s : lagr Λ μ u dg ddg
poly_rule s : linRaise u h a b
poly_rule s : linDChrist u dg ddg h dh ddh
poly_rule s : linRiemannUp u dg ddg h dh ddh
poly_rule s : linRicci u dg ddg h dh ddh
poly_rule s : linScalar u dg ddg h dh ddh
poly_rule s : linEinstein Λ g u dg ddg h dh ddh
poly_rule s : linDensity Λ μ g u dg ddg h dh ddh
poly_rule s : linLagr Λ μ u dg ddg h dh ddh
poly_rule s : boundary μ u dg h dh
poly_rule s : nabla Γ h dh
poly_rule s : nablaCov Γ v dv
poly_rule s : nablaVec Γ v dv
poly_rule s : divCov u Γ h dh
poly_rule s : divDen Γ h dh
poly_rule s : lieCov v dv h dh
poly_rule s : lieDen v dv h dh

end Poly

/-! ## Local-calculus notation -/

namespace Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι] [GenericTheory] [KModel X]

@[zpatch] theorem rt [ElemTheory] {f : X → K}
    (hf : PatchZ f s) (hn : ∀ x ∈ s, f x ≠ 0) :
    PatchZ (fun x => Cal.rt (f x)) s :=
  (hf.abs hn).sqrt (fun _ hx => abs_ne_zero.mpr (hn _ hx))

variable [KCartDiff]

section
variable {A B : Type} [Reps A B] [Arcs A] [Prices A] [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup B] [Module ℝ B] [RepsCart A B]

@[zpatch] theorem D {p : X → ι → K} {g : X → (ι → K) → A}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) (i : ι) :
    PatchZ (fun x => Cal.D i (g x) (p x)) s :=
  hg.difZ hp (.const _)

@[zpatch] theorem dot {p : X → K} {g : X → K → A}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) :
    PatchZ (fun x => Cal.dot (g x) (p x)) s :=
  hg.difZ hp (.const _)

end

@[zpatch] theorem coeff {p : X → K} {g : X → K → K}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) (n : ℕ) :
    PatchZ (fun x => Cal.coeff n (g x) (p x)) s := by
  simp only [Cal.coeff, div_eq_mul_inv]
  refine mul ?_ (const _)
  apply of_over (f := fun q => Cal.dot^[n] (g q.1) q.2) _ hp
  induction n with
  | zero => exact hg
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.difZ_snd (.const _)

variable {α β : Type} [Finite α] [Finite β] {p : X → K}

@[zpatch] theorem coeffV {g : X → K → α → K}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) (n : ℕ) :
    PatchZ (fun x => Cal.coeffV n (g x) (p x)) s := by
  zpatch [hg, hp] unfolding [Cal.coeffV]

@[zpatch] theorem coeffM {g : X → K → Matrix α β K}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) (n : ℕ) :
    PatchZ (fun x => Cal.coeffM n (g x) (p x)) s := by
  zpatch [hg, hp] unfolding [Cal.coeffM]

@[zpatch] theorem jac {p : X → ι → K} {g : X → (ι → K) → α → K}
    (hg : PatchZ (Function.uncurry g) (over s p)) (hp : PatchZ p s) :
    PatchZ (fun x => Cal.Jac (g x) (p x)) s := by
  zpatch [hg, hp] unfolding [Cal.Jac]

end Ink

/-! ## Polynomials built from variations

Use naturality as in `Raw.nice_T`. -/

namespace Jets

open WAction

variable {ι : Type}

private noncomputable def rel (s : Set X) : EE.Rel (X → K) (X → K) where
  r _ f _ := PatchZ f s
  mono h _ := h
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg
  zero := .const 0
  one := .const 1
  half := .const EE.half

variable {g : X → Raw.State ι K} {h k l m : X → Raw.MJ ι K}

open WAction.Raw (stackV stackM stackJet stackState)

private theorem jet (hh : PatchZ h s) :
    (rel s).jet 0 0 (stackJet h) (stackJet h) :=
  ⟨hh.fst.entry, fun i => (hh.snd.fst.apply i).entry,
    fun i j => ((hh.snd.snd.apply i).apply j).entry⟩

private theorem state (hg : PatchZ g s) :
    (rel s).state 0 0 (stackState g) (stackState g) :=
  ⟨jet hg.fst, hg.snd.fst.entry, hg.snd.snd⟩

variable [Fintype ι] (o : Kind)

private theorem vec {f : X → ι → K}
    (hf : (rel s).vec 0 (stackV f) (stackV f)) :
    PatchZ f s :=
  pi hf

private theorem mat {f : X → Matrix ι ι K}
    (hf : (rel s).mat 0 (stackM f) (stackM f)) :
    PatchZ f s :=
  matrix hf

@[zpatch] theorem weight {z : X → K} {d : X → ι → K} {a : X → Matrix ι ι K}
    (hz : PatchZ z s) (hd : PatchZ d s) (ha : PatchZ a s) (hh : PatchZ h s) :
    PatchZ (fun x => Raw.weight (z x) (d x) (a x) (h x)) s := by
  zpatch [hz, hd, ha, hh] unfolding [Raw.weight]

variable (hg : PatchZ g s)
variable (hh : PatchZ h s) (hk : PatchZ k s) (hl : PatchZ l s) (hm : PatchZ m s)
include hg

@[zpatch] theorem T :
    PatchZ (fun x => Raw.T o (g x)) s := by
  apply mat
  rw [Raw.stack_T]
  exact (rel s).T o (state hg)

include hh in
@[zpatch] theorem dT :
    PatchZ (fun x => Raw.dT o (g x) (h x)) s := by
  apply mat
  rw [Raw.stack_dT]
  exact (rel s).dT o (state hg) (jet hh)

include hh hk in
@[zpatch] theorem d2T :
    PatchZ (fun x => Raw.d2T o (g x) (h x) (k x)) s := by
  apply mat
  rw [Raw.stack_d2T]
  exact (rel s).d2T o (state hg) (jet hh) (jet hk)

include hh hk hl in
@[zpatch] theorem d3T :
    PatchZ (fun x => Raw.d3T o (g x) (h x) (k x) (l x)) s := by
  apply mat
  rw [Raw.stack_d3T]
  exact (rel s).d3T o (state hg) (jet hh) (jet hk) (jet hl)

include hh in
@[zpatch] theorem J :
    PatchZ (fun x => Raw.J (g x) (h x)) s := by
  apply vec
  rw [Raw.stack_J]
  exact (rel s).J (state hg) (jet hh)

include hh hk in
@[zpatch] theorem dJ :
    PatchZ (fun x => Raw.dJ (g x) (h x) (k x)) s := by
  apply vec
  rw [Raw.stack_dJ]
  exact (rel s).dJ (state hg) (jet hh) (jet hk)

include hh hk in
@[zpatch] theorem W :
    PatchZ (fun x => Raw.W (g x) (h x) (k x)) s := by
  apply vec
  rw [Raw.stack_W]
  exact (rel s).W (state hg) (jet hh) (jet hk)

include hl hh hk in
@[zpatch] theorem dW :
    PatchZ (fun x => Raw.dW (g x) (l x) (h x) (k x)) s := by
  apply vec
  rw [Raw.stack_dW]
  exact (rel s).dW (state hg) (jet hl) (jet hh) (jet hk)

include hl hm hh hk in
@[zpatch] theorem d2W :
    PatchZ (fun x => Raw.d2W (g x) (l x) (m x) (h x) (k x)) s := by
  apply vec
  rw [Raw.stack_d2W]
  exact (rel s).d2W (state hg) (jet hl) (jet hm) (jet hh) (jet hk)

end Jets

/-! ## Field operators -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [GenericTheory] [KModel X]
variable {p : X → ι → K} {Λ : X → K}
variable {z μ : X → (ι → K) → K}
variable {ξ : X → (ι → K) → ι → K}
variable {g h k l m : X → (ι → K) → Matrix ι ι K}
variable (hp : PatchZ p s) (hΛ : PatchZ Λ s)
variable (hz : PatchZ (Function.uncurry z) (over s p))
variable (hμ : PatchZ (Function.uncurry μ) (over s p))
variable (hξ : PatchZ (Function.uncurry ξ) (over s p))
variable (hg : PatchZ (Function.uncurry g) (over s p))
variable (hh : PatchZ (Function.uncurry h) (over s p))
variable (hk : PatchZ (Function.uncurry k) (over s p))
variable (hl : PatchZ (Function.uncurry l) (over s p))
variable (hm : PatchZ (Function.uncurry m) (over s p))
variable (detG : ∀ x ∈ s, (g x (p x)).det ≠ 0)
include hp

namespace Spacetime

include hg detG in
@[zpatch] theorem vol [ElemTheory] : PatchZ (fun x => EE.Spot.vol (g x) (p x)) s :=
  Ink.rt (hg.of_over hp).det detG

variable [KCartDiff]

section
variable {α β : Type} [Finite α] [Finite β]

@[zpatch] theorem dm {f : X → (ι → K) → Matrix α β K}
    (hf : PatchZ (Function.uncurry f) (over s p)) :
    PatchZ (fun x => EE.Spot.dm (f x) (p x)) s := by
  zpatch [hf, hp] unfolding [EE.Spot.dm]

@[zpatch] theorem dv {f : X → (ι → K) → α → K}
    (hf : PatchZ (Function.uncurry f) (over s p)) :
    PatchZ (fun x => EE.Spot.dv (f x) (p x)) s := by
  zpatch [hf, hp] unfolding [EE.Spot.dv]

@[zpatch] theorem ddm {f : X → (ι → K) → Matrix α β K}
    (hf : PatchZ (Function.uncurry f) (over s p)) :
    PatchZ (fun x => EE.Spot.ddm (f x) (p x)) s := by
  zpatch [hf, hp] unfolding [EE.Spot.ddm]
  exact fun _ _ _ hx => ⟨_, hx, rfl⟩

end
end Spacetime

-- Side goals: replay nondegeneracy or membership in the graph.

local macro "ink " op:ident " [" hs:term,* "]" : tactic =>
  `(tactic| (zpatch [$hs,*] unfolding [$op] <;>
    first | exact fun _ hx => ⟨_, hx, rfl⟩ | assumption | exact fun _ _ => two_ne_zero | skip))

namespace Spacetime
variable [KCartDiff]

include hξ hh in
@[zpatch] theorem lieCov :
    PatchZ (fun x => EE.Spot.lieCov (ξ x) (h x) (p x)) s := by
  ink EE.Spot.lieCov [hp, hξ, hh]

include hξ hh in
@[zpatch] theorem lieDen :
    PatchZ (fun x => EE.Spot.lieDen (ξ x) (h x) (p x)) s := by
  ink EE.Spot.lieDen [hp, hξ, hh]

variable [ArcTheory]

include hg detG in
@[zpatch] theorem christ :
    PatchZ (fun x => EE.Spot.christ (g x) (p x)) s := by
  ink EE.Spot.christ [hp, hg]

include hg detG in
@[zpatch] theorem dChrist :
    PatchZ (fun x => EE.Spot.dChrist (g x) (p x)) s := by
  ink EE.Spot.dChrist [hp, hg]

include hg detG in
@[zpatch] theorem riemannUp :
    PatchZ (fun x => EE.Spot.riemannUp (g x) (p x)) s := by
  ink EE.Spot.riemannUp [hp, hg]

include hg detG in
@[zpatch] theorem riemann :
    PatchZ (fun x => EE.Spot.riemann (g x) (p x)) s := by
  ink EE.Spot.riemann [hp, hg]

include hg detG in
@[zpatch] theorem ricci :
    PatchZ (fun x => EE.Spot.ricci (g x) (p x)) s := by
  ink EE.Spot.ricci [hp, hg]

include hg detG in
@[zpatch] theorem scalar :
    PatchZ (fun x => EE.Spot.scalar (g x) (p x)) s := by
  ink EE.Spot.scalar [hp, hg]

include hΛ hg detG in
@[zpatch] theorem einstein :
    PatchZ (fun x => EE.Spot.einstein (Λ x) (g x) (p x)) s := by
  ink EE.Spot.einstein [hp, hΛ, hg]

include hΛ hμ hg detG in
@[zpatch] theorem density :
    PatchZ (fun x => EE.Spot.density (Λ x) (μ x) (g x) (p x)) s := by
  ink EE.Spot.density [hp, hΛ, hμ, hg]

include hΛ hμ hg detG in
@[zpatch] theorem lagr :
    PatchZ (fun x => EE.Spot.lagr (Λ x) (μ x) (g x) (p x)) s := by
  ink EE.Spot.lagr [hp, hΛ, hμ, hg]

include hg hh detG in
@[zpatch] theorem linChrist :
    PatchZ (fun x => EE.Spot.linChrist (g x) (h x) (p x)) s := by
  ink EE.Spot.linChrist [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem linDChrist :
    PatchZ (fun x => EE.Spot.linDChrist (g x) (h x) (p x)) s := by
  ink EE.Spot.linDChrist [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem linRiemannUp :
    PatchZ (fun x => EE.Spot.linRiemannUp (g x) (h x) (p x)) s := by
  ink EE.Spot.linRiemannUp [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem linRicci :
    PatchZ (fun x => EE.Spot.linRicci (g x) (h x) (p x)) s := by
  ink EE.Spot.linRicci [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem linScalar :
    PatchZ (fun x => EE.Spot.linScalar (g x) (h x) (p x)) s := by
  ink EE.Spot.linScalar [hp, hg, hh]

include hΛ hg hh detG in
@[zpatch] theorem linEinstein :
    PatchZ (fun x => EE.Spot.linEinstein (Λ x) (g x) (h x) (p x)) s := by
  ink EE.Spot.linEinstein [hp, hΛ, hg, hh]

include hΛ hμ hg hh detG in
@[zpatch] theorem linDensity :
    PatchZ (fun x => EE.Spot.linDensity (Λ x) (μ x) (g x) (h x) (p x)) s := by
  ink EE.Spot.linDensity [hp, hΛ, hμ, hg, hh]

include hΛ hμ hg hh detG in
@[zpatch] theorem linLagr :
    PatchZ (fun x => EE.Spot.linLagr (Λ x) (μ x) (g x) (h x) (p x)) s := by
  ink EE.Spot.linLagr [hp, hΛ, hμ, hg, hh]

include hμ hg hh detG in
@[zpatch] theorem boundary :
    PatchZ (fun x => EE.Spot.boundary (μ x) (g x) (h x) (p x)) s := by
  ink EE.Spot.boundary [hp, hμ, hg, hh]

include hg hh detG in
@[zpatch] theorem nabla :
    PatchZ (fun x => EE.Spot.nabla (g x) (h x) (p x)) s := by
  ink EE.Spot.nabla [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem divCov :
    PatchZ (fun x => EE.Spot.divCov (g x) (h x) (p x)) s := by
  ink EE.Spot.divCov [hp, hg, hh]

include hg hh detG in
@[zpatch] theorem divDen :
    PatchZ (fun x => EE.Spot.divDen (g x) (h x) (p x)) s := by
  ink EE.Spot.divDen [hp, hg, hh]

include hg hξ detG in
@[zpatch] theorem nablaCov :
    PatchZ (fun x => EE.Spot.nablaCov (g x) (ξ x) (p x)) s := by
  ink EE.Spot.nablaCov [hp, hg, hξ]

include hg hξ detG in
@[zpatch] theorem nablaVec :
    PatchZ (fun x => EE.Spot.nablaVec (g x) (ξ x) (p x)) s := by
  ink EE.Spot.nablaVec [hp, hg, hξ]

end Spacetime

/-! ## Weighted operators -/

namespace Action

omit [Fintype ι] [DecidableEq ι] [GenericTheory] [KModel X] hp in
@[local zpatch] private theorem embed (hf : PatchZ Λ s) :
    PatchZ (fun x => algebraMap K K (Λ x)) s := hf

variable (o : WAction.Kind)

section
variable [ArcTheory] (hn : ∀ x ∈ s, z x (p x) ≠ 0)
include hn hz

omit [DecidableEq ι]

include hg in
@[zpatch] theorem phys :
    PatchZ (fun x => WAction.phys (z x) (g x) (p x)) s := by
  exact (((hz.of_over hp).pow 2).inv (fun _ hx => pow_ne_zero _ (hn _ hx))).smul (hg.of_over hp)

include hμ in
@[zpatch] theorem physVol :
    PatchZ (fun x => WAction.physVol (z x) (μ x) (p x)) s := by
  exact (((hz.of_over hp).pow 4).inv (fun _ hx => pow_ne_zero _ (hn _ hx))).smul (hμ.of_over hp)

end

variable [KCartDiff]

include hz in
@[zpatch] theorem dz :
    PatchZ (fun x => WAction.dz K (z x) (p x)) s := by
  zpatch [hp, hz] unfolding [WAction.dz]

include hz in
@[zpatch] theorem ddz :
    PatchZ (fun x => WAction.ddz K (z x) (p x)) s := by
  zpatch [hp, hz] unfolding [WAction.ddz]
  exact fun _ _ _ hx => ⟨_, hx, rfl⟩

include hξ hμ hh in
@[zpatch] theorem wLie :
    PatchZ (fun x => WAction.wLie o (ξ x) (μ x) (h x) (p x)) s := by
  cases o <;> ink WAction.wLie [hp, hξ, hμ, hh]

include hg in
@[zpatch] theorem jet :
    PatchZ (fun x => WAction.jet (g x) (p x)) s := by
  ink WAction.jet [hp, hg]

include hz hg in
@[zpatch] theorem wjet :
    PatchZ (fun x => WAction.wjet (z x) (g x) (p x)) s := by
  ink WAction.wjet [hp, hz, hg]

omit [Fintype ι] [DecidableEq ι] [GenericTheory] [KModel X] [KCartDiff] hp in
@[local zpatch] private theorem null_volume :
    PatchZ (fun x => (0 : (ι → K) → K) (p x)) s :=
  .const 0

variable [ArcTheory]
include detG hg

include hz hμ in
@[zpatch] theorem data :
    PatchZ (fun x => WAction.data (z x) (μ x) (g x) (p x)) s := by
  ink WAction.data [hp, hz, hμ, hg]

include hz hμ in
@[zpatch] theorem T :
    PatchZ (fun x => WAction.T o (z x) (μ x) (g x) (p x)) s := by
  ink WAction.T [hp, hz, hμ, hg]

include hz hμ hh in
@[zpatch] theorem dT :
    PatchZ (fun x => WAction.dT o (z x) (μ x) (g x) (h x) (p x)) s := by
  ink WAction.dT [hp, hz, hμ, hg, hh]

include hz hμ hh hk in
@[zpatch] theorem d2T :
    PatchZ (fun x => WAction.d2T o (z x) (μ x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.d2T [hp, hz, hμ, hg, hh, hk]

include hz hμ hh hk hl in
@[zpatch] theorem d3T :
    PatchZ (fun x => WAction.d3T o (z x) (μ x) (g x) (h x) (k x) (l x) (p x)) s := by
  ink WAction.d3T [hp, hz, hμ, hg, hh, hk, hl]

include hz in
@[zpatch] theorem N :
    PatchZ (fun x => WAction.N (z x) (g x) (p x)) s := by
  ink WAction.N [hp, hz, hg]

include hz in
@[zpatch] theorem B :
    PatchZ (fun x => WAction.B (z x) (g x) (p x)) s := by
  ink WAction.B [hp, hz, hg]

include hz hh in
@[zpatch] theorem dN :
    PatchZ (fun x => WAction.dN (z x) (g x) (h x) (p x)) s := by
  ink WAction.dN [hp, hz, hg, hh]

include hz hh in
@[zpatch] theorem dB :
    PatchZ (fun x => WAction.dB (z x) (g x) (h x) (p x)) s := by
  ink WAction.dB [hp, hz, hg, hh]

include hz hh hk in
@[zpatch] theorem d2N :
    PatchZ (fun x => WAction.d2N (z x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.d2N [hp, hz, hg, hh, hk]

include hz hh hk in
@[zpatch] theorem d2B :
    PatchZ (fun x => WAction.d2B (z x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.d2B [hp, hz, hg, hh, hk]

include hz hh hk hl in
@[zpatch] theorem d3N :
    PatchZ (fun x => WAction.d3N (z x) (g x) (h x) (k x) (l x) (p x)) s := by
  ink WAction.d3N [hp, hz, hg, hh, hk, hl]

include hz hh hk hl in
@[zpatch] theorem d3B :
    PatchZ (fun x => WAction.d3B (z x) (g x) (h x) (k x) (l x) (p x)) s := by
  ink WAction.d3B [hp, hz, hg, hh, hk, hl]

include hz hμ in
@[zpatch] theorem S :
    PatchZ (fun x => WAction.S (z x) (μ x) (g x) (p x)) s := by
  ink WAction.S [hp, hz, hμ, hg]

include hz hμ hh in
@[zpatch] theorem dS :
    PatchZ (fun x => WAction.dS (z x) (μ x) (g x) (h x) (p x)) s := by
  ink WAction.dS [hp, hz, hμ, hg, hh]

include hz hμ hh hk in
@[zpatch] theorem d2S :
    PatchZ (fun x => WAction.d2S (z x) (μ x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.d2S [hp, hz, hμ, hg, hh, hk]

include hz hμ hh hk hl in
@[zpatch] theorem d3S :
    PatchZ (fun x => WAction.d3S (z x) (μ x) (g x) (h x) (k x) (l x) (p x)) s := by
  ink WAction.d3S [hp, hz, hμ, hg, hh, hk, hl]

include hz hμ hh in
@[zpatch] theorem J :
    PatchZ (fun x => WAction.J (z x) (μ x) (g x) (h x) (p x)) s := by
  ink WAction.J [hp, hz, hμ, hg, hh]

include hz hμ hh hk in
@[zpatch] theorem dJ :
    PatchZ (fun x => WAction.dJ (z x) (μ x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.dJ [hp, hz, hμ, hg, hh, hk]

include hz hμ hh hk in
@[zpatch] theorem W :
    PatchZ (fun x => WAction.W (z x) (μ x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.W [hp, hz, hμ, hg, hh, hk]

include hz hμ hl hh hk in
@[zpatch] theorem dW :
    PatchZ (fun x => WAction.dW (z x) (μ x) (g x) (l x) (h x) (k x) (p x)) s := by
  ink WAction.dW [hp, hz, hμ, hg, hl, hh, hk]

include hz hμ hl hm hh hk in
@[zpatch] theorem d2W :
    PatchZ (fun x => WAction.d2W (z x) (μ x) (g x) (l x) (m x) (h x) (k x) (p x)) s := by
  ink WAction.d2W [hp, hz, hμ, hg, hl, hm, hh, hk]

include hμ hh hk in
@[zpatch] theorem green :
    PatchZ (fun x => WAction.green (μ x) (g x) (h x) (k x) (p x)) s := by
  ink WAction.green [hp, hμ, hg, hh, hk]

include hz hh in
@[zpatch] theorem divB :
    PatchZ (fun x => WAction.divB (z x) (g x) (h x) (p x)) s := by
  ink WAction.divB [hp, hz, hg, hh]

include hz hh in
@[zpatch] theorem divC :
    PatchZ (fun x => WAction.divC (z x) (g x) (h x) (p x)) s := by
  ink WAction.divC [hp, hz, hg, hh]

end Action

/-! ## Hypersurface operators -/

namespace Surface

open WAction

section

variable [KCartDiff]

include hξ in
@[zpatch] theorem divergence :
    PatchZ (fun x => Skin.divergence (ξ x) (p x)) s := by
  ink Skin.divergence [hp, hξ]

end

variable [ArcTheory]

variable (nn : ∀ x ∈ s, Skin.lsq (g x) (ξ x) (p x) ≠ 0)

include detG

include hg hξ in
@[zpatch] theorem w :
    PatchZ (fun x => Skin.w (g x) (ξ x) (p x)) s := by
  ink Skin.w [hp, hg, hξ]

include hg hξ in
@[zpatch] theorem lsq :
    PatchZ (fun x => Skin.lsq (g x) (ξ x) (p x)) s := by
  ink Skin.lsq [hp, hg, hξ]

include hμ hg hh in
@[zpatch] theorem dVol :
    PatchZ (fun x => Skin.dVol (μ x) (g x) (h x) (p x)) s := by
  ink Skin.dVol [hp, hμ, hg, hh]

include hg hξ hh in
@[zpatch] theorem dWVec :
    PatchZ (fun x => Skin.dWVec (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dWVec [hp, hg, hξ, hh]

include hg hξ nn in
@[zpatch] theorem tangent :
    PatchZ (fun x => Skin.tangent (g x) (ξ x) (p x)) s := by
  ink Skin.tangent [hp, hg, hξ]

include hμ hg hξ hh nn in
@[zpatch] theorem corner :
    PatchZ (fun x => Skin.corner (μ x) (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.corner [hp, hμ, hg, hξ, hh]

include hg hξ hh nn in
@[zpatch] theorem dTangent :
    PatchZ (fun x => Skin.dTangent (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dTangent [hp, hg, hξ, hh]

include hμ hg hξ hh hk nn in
@[zpatch] theorem dCorner :
    PatchZ (fun x => Skin.dCorner (μ x) (g x) (ξ x) (h x) (k x) (p x)) s := by
  ink Skin.dCorner [hp, hμ, hg, hξ, hh, hk]

section

variable [KCartDiff]

include hg hξ in
@[zpatch] theorem second :
    PatchZ (fun x => Skin.second (g x) (ξ x) (p x)) s := by
  ink Skin.second [hp, hg, hξ]

include hg hξ nn in
@[zpatch] theorem meanNum :
    PatchZ (fun x => Skin.meanNum (g x) (ξ x) (p x)) s := by
  ink Skin.meanNum [hp, hg, hξ]

include hμ hg hξ nn in
@[zpatch] theorem mom :
    PatchZ (fun x => Skin.mom (μ x) (g x) (ξ x) (p x)) s := by
  ink Skin.mom [hp, hμ, hg, hξ]

include hg hξ hh in
@[zpatch] theorem dSecond :
    PatchZ (fun x => Skin.dSecond (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dSecond [hp, hg, hξ, hh]
  · exact fun _ _ _ _ => detG
  · exact fun _ _ _ _ _ hx => ⟨_, hx, rfl⟩

include hg hξ hh nn in
@[zpatch] theorem dMeanNum :
    PatchZ (fun x => Skin.dMeanNum (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dMeanNum [hp, hg, hξ, hh]

include hμ hg hξ hh nn in
@[zpatch] theorem dMom :
    PatchZ (fun x => Skin.dMom (μ x) (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dMom [hp, hμ, hg, hξ, hh]

end

variable [ElemTheory]

include nn

include hg hξ in
@[zpatch] theorem unitLen :
    PatchZ (fun x => Skin.unitLen (g x) (ξ x) (p x)) s := by
  ink Skin.unitLen [hp, hg, hξ]

include hμ hg hξ in
@[zpatch] theorem area :
    PatchZ (fun x => Skin.area (μ x) (g x) (ξ x) (p x)) s := by
  ink Skin.area [hp, hμ, hg, hξ]

include hμ hg hξ hh in
@[zpatch] theorem dArea :
    PatchZ (fun x => Skin.dArea (μ x) (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dArea [hp, hμ, hg, hξ, hh]

variable [KCartDiff]

include hg hξ in
@[zpatch] theorem mean :
    PatchZ (fun x => Skin.mean (g x) (ξ x) (p x)) s := by
  ink Skin.mean [hp, hg, hξ]
  exact fun x hx => (K.sqrt_pos.mpr (abs_pos.mpr (nn x hx))).ne'

include hg hξ hh in
@[zpatch] theorem dMean :
    PatchZ (fun x => Skin.dMean (g x) (ξ x) (h x) (p x)) s := by
  ink Skin.dMean [hp, hg, hξ, hh]
  exact fun x hx => (K.sqrt_pos.mpr (abs_pos.mpr (nn x hx))).ne'

end Surface

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PatchZ
