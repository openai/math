module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
import Mathlib.Analysis.Complex.Convex

/-!
# Upper domains

Adapting the simpler convex-fiber proof
`OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Skies`, simplyConnected_fibers,
and credit chain there (in particular PeriodRelations.Six.CoastMorseTopology).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open scoped unitInterval ContinuousMap

variable {X : Type} [TopologicalSpace X] {dom : X → ℂ → Prop} {home : X → ℂ}

structure UpperDomain (dom : X → ℂ → Prop) (home : X → ℂ) : Prop where
  cont : Continuous home
  high {x τ} : (home x).im ≤ τ.im → dom x τ
  up {x τ} (h : dom x τ) (r : ℝ) (hr : 0 ≤ r) : dom x (τ + r * Complex.I)

namespace UpperDomain

variable (h : UpperDomain dom home)
include h

lemma mem (x) : dom x (home x) := h.high le_rfl

lemma simply [SimplyConnectedSpace X] :
    SimplyConnectedSpace {p : X × ℂ | dom p.1 p.2} := by
  let U := {p : X × ℂ | dom p.1 p.2}
  let f : C(U,X) := ⟨_,continuous_subtype_val.fst⟩
  let g : C(X,U) := ⟨_,(continuous_id.prodMk h.cont).subtype_mk h.mem⟩
  let z (p : U) := p.val.2
  let y (p : U) := home (f p)
  let d (p : U) := max 0 ((y p).im - (z p).im)
  have cz : Continuous z := continuous_subtype_val.snd
  have cy : Continuous y := h.cont.comp f.continuous
  have cd : Continuous d := by unfold d; fun_prop

  let w (p : U) := z p + d p * Complex.I
  have cw : Continuous w := by unfold w; fun_prop
  have hw p : (y p).im ≤ (w p).im := by
    have := le_max_right (0:ℝ) ((y p).im - (z p).im)
    simpa [w,d] using (show (y p).im ≤ (z p).im + d p by unfold d; linarith)
  let m : C(U,U) := ⟨_,(f.continuous.prodMk cw).subtype_mk (fun p => h.high (hw p))⟩
  have m1 : (g.comp f).Homotopic m := by
    refine ⟨⟨⟨fun p => ⟨(f p.2,(1-p.1.val) • y p.2 + p.1.val • w p.2),
      h.high (convex_halfSpace_im_ge _ (le_refl (y p.2).im) (hw p.2)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel ..))⟩,
      by fun_prop⟩, ?_, ?_⟩⟩
    · intro; simp [g,y]
    · intro; simp [m]
  have m2 : (ContinuousMap.id _).Homotopic m := by
    refine ⟨⟨⟨fun p => ⟨(f p.2,z p.2 + ((p.1.val * d p.2 : ℝ) : ℂ) * Complex.I),
      h.up p.2.prop _ (mul_nonneg p.1.prop.1 (le_max_left ..))⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro; simp [f,z]
    · intro; simp [m,w]
  let e : U ≃ₕ X := ⟨f,g,m1.trans m2.symm,.refl _⟩
  exact e.simplyConnectedSpace

lemma connected [SimplyConnectedSpace X] (x) : PathConnectedSpace {τ | dom x τ} := by
  have k : UpperDomain (fun (_ : X) => dom x) (fun _ => home x) :=
    ⟨continuous_const,fun e => h.high e,fun e => h.up e⟩
  let : SimplyConnectedSpace {p : X × ℂ // dom x p.2} := k.simply
  let f : {p : X × ℂ // dom x p.2} → {τ // dom x τ} := fun p => ⟨p.val.2,p.prop⟩
  have s : Function.Surjective f := fun y => ⟨⟨(x,y.val),y.prop⟩,rfl⟩
  exact s.pathConnectedSpace (continuous_subtype_val.snd.subtype_mk _)
