module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
public import OAI.Analysis.AsymptoticField.Pushforward
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VacuumFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PlaneKinematics
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Parameterized charts

Paper III Part N. Scene calculus. Matched displacement control gives
a relative bill for the deformation (by linearization) and hence for
the Jacobian determinant and normal. Also, interaction of projection
with indexed families (`Store`).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Slice-wise actions
-/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable {Q : Type} {Q₀ : ℕ → Type} [Model Q Q₀] [NormedAddCommGroup Q] [NormedSpace 𝓡 Q]

variable {Ω K : Set AsymptoticVector3} {U : Set P} {V : Set Q} {s : P → Shot}

theorem Tucked.static {P E : Type} [Zero E] {f : AsymptoticVector3 → E} (h : Tucked Ω f) (U : Set P) :
    Packed U Ω (fun z => f z.2) := by
  obtain ⟨_, h₁, h₂, h₃⟩ := h
  exact ⟨_, h₁, h₂, fun _ _ => h₃⟩

theorem Source.static {f : AsymptoticVector3 → E} (h : Source Ω f) (U : Set P) :
    Payload U Ω (fun z => f z.2) :=
  ⟨h.reg.comp RegularOn.id.snd (fun _ hp => hp.2), h.tucked.static U⟩

variable {T : Shot → (AsymptoticVector3 → E) → AsymptoticVector3 → E}

/-- Extract static action from action on families. -/
theorem Act.static [ModelVectorSpace E E₀]
    (h : Act (U ×ˢ Ω) (Payload U Ω) (onShots s T)) {t} (ht : t ∈ U) :
    Act Ω (Source Ω) (T (s t)) where
  reg hf := (h.reg (hf.static U)).comp ((RegularOn.const t).prod RegularOn.id)
    fun _ hx => ⟨ht, hx⟩
  congr {f g} e x hx := h.congr (f := fun z => f z.2) (g := fun z => g z.2)
    (fun _ hp => e hp.2) (show (t, x) ∈ _ from ⟨ht, hx⟩)
  domain := .source
  linear hf hg c d x hx :=
    h.linear (hf.static U) (hg.static U) c d (show (t, x) ∈ _ from ⟨ht, hx⟩)

namespace Scene

theorem const (hu : OpenRep U) (ho : OpenRep Ω) {r : Shot} (hr : r.OK Ω) :
    Scene U Ω (fun _ => r) :=
  ⟨hu, ho, fun _ _ => hr,
    hr.regY.comp RegularOn.id.snd (fun _ hp => hp.2),
    hr.regL.comp RegularOn.id.snd (fun _ hp => hp.2)⟩

theorem comp (h : Scene U Ω s) (hv : OpenRep V) {k : Q → P}
    (hk : RegularOn k V) (hm : MapsTo k V U) :
    Scene V Ω (fun q => s (k q)) := by
  let l (z : Q × AsymptoticVector3) := (k z.1, z.2)
  have hl : RegularOn l (V ×ˢ Ω) :=
    (hk.comp RegularOn.id.fst (fun _ hz => hz.1)).prod RegularOn.id.snd
  have hlm : MapsTo l (V ×ˢ Ω) (U ×ˢ Ω) := fun _ hz => ⟨hm hz.1, hz.2⟩
  exact ⟨hv, h.openΩ, fun _ hq => h.shot_ok _ (hm hq), h.regY.comp hl hlm, h.regL.comp hl hlm⟩

variable {ι : Type} [Index ι]

open Index

/-- Indexed static inputs and parameter choices. Actions preserving regularity
in scenes automatically preserve the `Store` condition, given a common compact
support on input. -/
theorem store_static (hs : Scene U Ω s) (T : Shot → (AsymptoticVector3 → E) → AsymptoticVector3 → E)
    (reg : ∀ {Z : Set 𝓡} {r}, Scene Z Ω r → ∀ {f}, Payload Z Ω f →
      RegularOn (onShots r T f) (Z ×ˢ Ω))
    {t : ι → P} (ht : Varies t) (hu : ∀ i, t i ∈ U)
    (hk : KSet K) (sub : K ⊆ Ω)
    {f : ι → AsymptoticVector3 → E} (hf : Store Ω f) (hi : ∀ i, Inside Ω K (f i)) :
    Store Ω (fun i => T (s (t i)) (f i)) :=
  reg (hs.comp openRep_tube ht.reg (fun _ _ => hu _))
    ⟨hf.joint, K, hk, sub, fun a _ => hi (tick a)⟩

/-- Same with parameters. The scene may depend on the index too,
through a regular family of parameter changes. -/
theorem store (hs : Scene U Ω s) (T : Shot → (AsymptoticVector3 → E) → AsymptoticVector3 → E)
    (reg : ∀ {Z : Set (𝓡 × Q)} {r}, Scene Z Ω r → ∀ {f}, Payload Z Ω f →
      RegularOn (onShots r T f) (Z ×ˢ Ω))
    (hv : OpenRep V) {t : ι → Q → P} (ht : Store V t) (hu : ∀ i, MapsTo (t i) V U)
    (hk : KSet K) (sub : K ⊆ Ω)
    {f : ι → Q × AsymptoticVector3 → E} (hf : Store (V ×ˢ Ω) f)
    (hi : ∀ i q, q ∈ V → Inside Ω K (fun x => f i (q, x))) :
    Store (V ×ˢ Ω) (fun i => onShots (fun q => s (t i q)) T (f i)) := by
  let f' (p : (𝓡 × Q) × AsymptoticVector3) := f (tick p.1.1) (p.1.2, p.2)
  have hf' : Payload (tube ι ×ˢ V) Ω f' :=
    ⟨hf.joint.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
      (fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩),
      K, hk, sub, fun z hz => hi (tick z.1) _ hz.2⟩
  have hs' := hs.comp (openRep_tube.prod hv) ht.joint (fun _ hx => hu _ hx.2)
  exact (reg hs' hf').comp
    ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
    (fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)

end Scene
end

/-!
## Transfer through hyperfinite sums
-/

namespace Shot.OK

variable [Projection] {s : Shot} {Ω K : Set AsymptoticVector3}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho
variable {ι : Type} [Index ι] {f : ι → AsymptoticVector3 → AsymptoticVector3}

theorem tr_store
    (hf : Store Ω f) (hk : KSet K) (hsub : K ⊆ Ω) (hi : ∀ i, Inside Ω K (f i)) :
    Store Ω (fun i => s.tr Ω (f i)) :=
  ((Scene.const (Index.openRep_tube (ι := ι)) ho hs).tr_scene).reg
    ⟨hf.joint, K, hk, hsub, fun q _ => hi (Index.tick q)⟩

theorem total_tr
    (hf : Store Ω f) (hk : KSet K) (hsub : K ⊆ Ω) (hi : ∀ i, Inside Ω K (f i))
    {x} (hx : x ∈ Ω) :
    total (fun i => s.tr Ω (f i) x) =
      s.tr Ω (fun y => total (fun i => f i y)) x :=
  let ht := hs.tr_shot ho
  total_commute ho.isOpen hf hi (s.tr Ω · x)
    (fun _ h ih => (hs.tr_store ho h hk hsub ih).varies hx)
    (fun _ _ h g ih ig => ht.add ⟨h, _, hk, hsub, ih⟩ ⟨g, _, hk, hsub, ig⟩ hx)
    (fun _ _ h => ht.congr h hx)

end Shot.OK

/-!
## Linearization of displacement control
-/

open Filter Topology Matrix

theorem Movement.steady {Y : FieldOn AsymptoticVector3} {Ω test space time}
    (h : Movement Ω test (shifts space time) Y) {t} (ht : t ∈ test)
    {dirs} (hs : dirs ⊆ space) :
    Steady Ω dirs (slice Y t) := by
  let L := ContinuousLinearMap.inr 𝓡 𝓡 AsymptoticVector3
  intro x hx y hy
  let g z := Y ((t, x) + z) - Y ((t, y) + z)
  have a : JetBound dirs (fun z => g (L z)) 0 ‖Y (t, x) - Y (t, y)‖ := by
    refine JetBound.comp_linear (Q := shifts space time t) L (g := g) ?_ ?_
    · rw [map_zero]
      exact h _ ht _ hx _ hy
    · exact fun _ hz => Or.inl ⟨rfl, hs hz⟩
  refine a.congr (Eventually.of_forall fun z => ?_)
  simp [slice, g, L]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {Y : X → AsymptoticVector3} {p q : X}

theorem ShiftPair.cds_difference (hp : RegularAt Y p) (hq : RegularAt Y q) {dirs A}
    (h : ShiftPair Y p q dirs A) {vs : List X} (hv : ∀ v ∈ vs, v ∈ dirs) :
    ‖cds univ vs Y p - cds univ vs Y q‖ ≤ A := by
  have hr (x) (hx : RegularAt Y x) : RegularAt (fun z => Y (x + z)) 0 :=
    RegularAt.comp (f := (x + ·)) (by simpa) (by fun_prop)
  have z := h.bound vs hv
  rwa [(hr p hp).cdr.cds_sub (hr q hq).cdr, cds_comp_add_left, cds_comp_add_left,
    add_zero, add_zero] at z

/-- Limit of relative jet control on differences: relative jet control on
the directional derivative itself. Only need pairs with `p` on the line. -/
private theorem linearize (hp : RegularAt Y p) {dirs} (v : X)
    (h : ∀ᶠ q in 𝓝 p, ∀ a : 𝓡, q = p + a • v → ShiftPair Y q p dirs ‖Y q - Y p‖) :
    JetBound dirs (dirDerivWithin univ v Y) p ‖dirDerivWithin univ v Y p‖ := by
  refine ⟨hp.cds [v], fun vs hv => ?_⟩
  rw [hp.cds_dirDerivWithin, dirDerivWithin_univ, dirDerivWithin_univ]
  refine le_of_tendsto_of_tendsto
    ((hp.cds vs).diff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
    (hp.diff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
    (eventually_nhdsWithin_of_eventually_nhds ?_)
  have tend : Tendsto (fun a : 𝓡 => p + a • v) (𝓝 0) (𝓝 p) := by
    have c : Continuous (fun a : 𝓡 => p + a • v) := by fun_prop
    simpa using c.tendsto 0
  filter_upwards [tend.eventually h, tend.eventually hp.eventually] with a ha hq
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((ha a rfl).cds_difference hq hp hv) (norm_nonneg _)

end

/-!
## Relative jets
-/

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]
variable {U : Set P} {Ω : Set AsymptoticVector3} {s : P → Shot} {p : P × AsymptoticVector3}

namespace Scene
open Kernel

variable (hs : Scene U Ω s)
include hs

theorem regF : RegularOn (fOf s) (U ×ˢ Ω) :=
  hs.travel.reg_frame.congr fun _ hp => (hs.frame hp).symm

theorem regDensity : RegularOn (dOf s) (U ×ˢ Ω) :=
  hs.regF.det

theorem f_mulVec (hp : p ∈ U ×ˢ Ω) (v) :
    fOf s p *ᵥ v = dirDerivWithin univ (0, v) (yOf s) p := by
  rcases p with ⟨t, x⟩
  rw [← hs.frame hp, MovingDomain.frame, jacobianWithin_mulVec]
  exact (hs.travel.regAt hp).dirDerivWithin_right v

variable {test dir} (hm : Movement Ω test dir (yOf s))
include hm

/-- Jets of the relative deformation. Linearize on the unique
spatial directions mapping to basis vectors. -/
theorem relativeF (hp : p ∈ U ×ˢ Ω) (ht : p.1 ∈ test) :
    JetBound (dir p.1) (fun q => fOf s q * (fOf s p)⁻¹) p 1 := by
  refine JetBound.of_entry zero_le_one fun i j => ?_
  let v := ((fOf s p)⁻¹).col j
  have hv : ‖fOf s p *ᵥ v‖ ≤ 1 := by
    change ‖(fOf s p * (fOf s p)⁻¹).col j‖ ≤ 1
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hs.spot hp).det.ne')]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    by_cases he : a = j <;> simp [col, he]
  have regAt := hs.travel.regAt hp
  rw [hs.f_mulVec hp] at hv
  suffices JetBound (dir p.1) (fun q => fOf s q *ᵥ v) p 1 from this.apply i
  refine ((linearize regAt (0, v) ?_).mono hv).congr
    (eventually_of_mem (hs.travel.nhds hp) fun _ hq => hs.f_mulVec hq v)
  refine eventually_of_mem (hs.travel.nhds hp) fun q hq a e => ?_
  have eq : q.1 = p.1 := by simp [e]
  have e' : q = (p.1, q.2) := Prod.ext eq rfl
  rw [e']
  exact hm _ ht _ hq.2 _ hp.2

theorem relativeDensity (hp : p ∈ U ×ˢ Ω) (ht : p.1 ∈ test) :
    JetBound (dir p.1) (dOf s) p ‖dOf s p‖ :=
  relative_det (hs.relativeF hm hp ht) (hs.spot hp).det.ne'

theorem relativeNormal (hp : p ∈ U ×ˢ Ω) (ht : p.1 ∈ test) :
    JetBound (dir p.1) (fun q => (lOf s q).N) p ‖(lOf s p).N‖ := by
  have e q (hq : q ∈ U ×ˢ Ω) :
      (lOf s q).N = crossProduct ((fOf s q).col 0) ((fOf s q).col 1) :=
    (hs.spot hq).area
  rw [e p hp]
  exact (relative_area (hs.relativeF hm hp ht) (hs.spot hp).det.ne').congr
    (eventually_of_mem (hs.travel.nhds hp) e)

theorem projectJet (hp : p ∈ U ×ˢ Ω) (ht : p.1 ∈ test) :
    JetBound (dir p.1) (fun q => (lOf s q).proj) p 1 := by
  have hn : (lOf s p).N ≠ 0 := (hs.spot hp).lamp.ne
  have nj := hs.relativeNormal hm hp ht
  have uj : JetBound (dir p.1) (fun q => (lOf s q).n) p 1 := by
    have u := ((nj.clen hn le_rfl).inv (clen_pos.mpr hn).ne' (by simp)).smul nj
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)] at u
    exact u.congr (eventually_of_mem (hs.travel.nhds hp) fun _ hq => (hs.spot hq).lamp.unit)
  exact ((JetBound.const (1 : AsymptoticMatrix3)).sub (uj.vecMulVec uj)).mono (by simp)

end Scene
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
