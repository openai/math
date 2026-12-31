module

public import OAI.NumberTheory.Langlands.FRep.FRepOp
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A separating tensor family detects representations and maps into a compact group -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC
open Function FRep _root_.MeasureTheory
open scoped TensorProduct

variable {G : Type} [Group G] [TopologicalSpace G]

public structure Palette (P : FRep ℂ G → Prop) : Prop where
  cont : ∀ {X}, P X → X.IsContinuous
  separates : ∀ (g : G), (∀ X, P X → X.ρ g = 1) → g = 1
  one : P 1
  prod : ∀ {X Y}, P X → P Y → P (X.prod Y)
  tensor : ∀ {X Y}, P X → P Y → P (X.tensor Y)
  dual : ∀ {X}, P X → P X.dual


namespace Palette

open MeasureTheory.Langlands

variable {X Y : FRep ℂ G}

def view (hx : X.IsContinuous) (a : X →ₗ[ℂ] ℂ) : X →ₗ[ℂ] C(G, ℂ) where
  toFun x := ⟨fun g => a (X.ρ g x), hx x a⟩
  map_add' x y := ContinuousMap.ext fun g => by simp
  map_smul' r x := ContinuousMap.ext fun g => by simp

lemma view_ρ (hx : X.IsContinuous) (a : X →ₗ[ℂ] ℂ) (x : X) (g h : G) :
    view hx a (X.ρ g x) h = view hx a x (h*g) := by
  change _ = a (X.ρ (h*g) x)
  rw [map_mul]; rfl

variable [CompactSpace G]

lemma star_coeff (hx : X.IsContinuous) (a : X →ₗ[ℂ] ℂ) (x : X) :
    ∃ (b : X.dual →ₗ[ℂ] ℂ) (y : X.dual), ∀ g,
      star (a (X.ρ g x)) = b (X.dual.ρ g y) := by
  obtain ⟨U,⟨e⟩⟩ := hx.unitary
  let c : U.Space →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (a ∘ₗ e.symm.toLinearEquiv.toLinearMap)
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℂ U.Space).surjective c
  have h z : inner ℂ y (e z : U.Space) = a z := by
    erw [← InnerProductSpace.toDual_apply_apply, hy]
    change a (e.symm (e z)) = a z
    simp

  refine ⟨Module.evalEquiv ℂ X (e.symm y),
    (InnerProductSpace.toDual ℂ U.Space (e x)).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap,
    fun g => ?_⟩
  change _ = @inner ℂ U.Space _ (e x : U.Space) (e (X.ρ g⁻¹ (e.symm y)))
  erw [← h, e.comm, e.comm, e.apply_symm_apply]
  exact (inner_conj_symm (U.act g (e x)) y).trans (U.inner_act g (e x) y)

variable {P : FRep ℂ G → Prop} (p : Palette P)

def album : StarSubalgebra ℂ C(G,ℂ) where
  carrier := {f | ∃ (X : FRep ℂ G) (_ : P X) (a : X →ₗ[ℂ] ℂ) (x : X), ∀ g, f g = a (X.ρ g x)}
  algebraMap_mem' r := ⟨_,p.one,LinearMap.id,r,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨X,hX,a,x,h⟩ ⟨Y,hY,b,y,k⟩
    exact ⟨_,p.prod hX hY,a.coprod b,(x,y), fun t => by
      rw [ContinuousMap.add_apply,h,k]; rfl⟩
  mul_mem' := by
    rintro f g ⟨X,hX,a,x,h⟩ ⟨Y,hY,b,y,k⟩
    exact ⟨_,p.tensor hX hY,X.dualDistrib Y (a ⊗ₜ[ℂ] b), x ⊗ₜ[ℂ] y,
      fun t => by rw [ContinuousMap.mul_apply,h,k]; exact mul_comm _ _⟩
  star_mem' := by
    rintro f ⟨X,hX,a,x,h⟩
    obtain ⟨b,y,k⟩ := star_coeff (p.cont hX) a x
    exact ⟨_,p.dual hX,b,y,fun t => by rw [ContinuousMap.star_apply,h,k]⟩

lemma view_mem (hx : P X) (a) (x) : view (p.cont hx) a x ∈ p.album :=
  ⟨_,hx,a,x,fun _ => rfl⟩

lemma dense : Dense (p.album : Set C(G,ℂ)) := by
  have e : p.album.topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro g h ne
    by_contra! k
    refine ne (mul_inv_eq_one.mp (p.separates _ fun X hX => ?_))
    have eq : X.ρ g = X.ρ h := by
      ext x
      refine (Module.evalEquiv ℂ X).injective (LinearMap.ext fun a => ?_)
      exact k _ ⟨_,p.view_mem hX a x,rfl⟩
    rw [map_mul,eq,← map_mul,mul_inv_cancel,map_one]
  intro f
  change f ∈ p.album.topologicalClosure
  rw [e]
  trivial

include p in
lemma of_view {Q : C(G,ℂ) → Prop} (h : IsClosed {f | Q f})
    (s : ∀ (X) (hx : P X) (a) (x), Q (view (p.cont hx) a x)) (f) : Q f := by
  refine closure_minimal ?_ h (p.dense f)
  rintro f ⟨X,hx,a,x,hf⟩
  rw [show f = view (p.cont hx) a x from ContinuousMap.ext hf]
  exact s X hx a x

variable [IsTopologicalGroup G]

section Haar
variable [MeasurableSpace G] [BorelSpace G]

lemma integrable (f : C(G,ℂ)) : Integrable f (haarProb G) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (G) in
def μ : C(G,ℂ) →L[ℂ] ℂ :=
  let L : C(G,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ g, f g ∂haarProb G
      map_add' := fun f g => integral_add (integrable f) (integrable g)
      map_smul' := fun r f => integral_smul r f }
  L.mkContinuous 1 (fun f => by
    change ‖∫ g, f g ∂haarProb G‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := haarProb G)
      (Filter.Eventually.of_forall f.norm_coe_le_norm))

lemma rotate (f f' : C(G,ℂ)) (g : G) (e : ∀ h, f h = f' (h*g)) :
    μ G f = μ G f' := by
  change (∫ h, f h ∂haarProb G) = ∫ h, f' h ∂haarProb G
  simp_rw [e]
  exact integral_mul_right_eq_self f' g

lemma μ_faithful (f : C(G,ℂ)) (h : μ G (f * star f) = 0) (g : G) : f g = 0 := by
  by_contra ne
  have val h : ((f * star f) h).re = Complex.normSq (f h) :=
    congrArg Complex.re (Complex.mul_conj _)
  have : 0 < (μ G (f * star f)).re := by
    change 0 < RCLike.re (∫ h, (f * star f) h ∂haarProb G)
    rw [← integral_re (integrable _)]
    exact integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp (f * star f).continuous) (integrable _).re
      (fun h => (Complex.normSq_nonneg _).trans_eq (val h).symm)
      ((val g).trans_ne (by simpa using ne))
  simp [h] at this

end Haar

def pair [MeasurableSpace G] [BorelSpace G] (hx : X.IsContinuous) (hy : Y.IsContinuous)
    (a : X →ₗ[ℂ] ℂ) (b : Y →ₗ[ℂ] ℂ) : Y.Hom X.dual :=
  let L : Y →ₗ[ℂ] (X →ₗ[ℂ] ℂ) :=
    { toFun := fun y =>
        (μ G).toLinearMap ∘ₗ LinearMap.mulLeft ℂ (view hy b y) ∘ₗ view hx a
      map_add' := by
        intro y z; ext x
        simp [add_mul]
      map_smul' := by
        intro r y; ext x
        simp }
  ⟨L, fun g => LinearMap.ext fun y => LinearMap.ext fun x =>
    rotate (view hy b (Y.ρ g y) * view hx a x) (view hy b y * view hx a (X.ρ g⁻¹ x)) g
      (by simp [view_ρ])⟩

/-- Any simple representation embeds into one of the family. -/
public lemma contains (p : Palette P) (hy : Y.IsContinuous) (sy : Y.Simple) :
    ∃ X, P X ∧ Y.Embeds X := by
  borelize G
  by_contra! k
  have vanish (b : Y →ₗ[ℂ] ℂ) (y : Y) : b y = 0 := by
    have van : ∀ f, μ G (view hy b y * f) = 0 := by
      apply p.of_view (isClosed_eq (by fun_prop) continuous_const)
      intro X hx a x
      have : pair (p.cont hx) hy a b = 0 := by
        by_contra ne
        exact k _ (p.dual hx) ⟨_,sy.injective ne⟩
      exact congrArg (fun F : Y.Hom X.dual => X.pair (F y) x) this
    have e : b (Y.ρ 1 y) = 0 := μ_faithful _ (van _) 1
    simpa using e
  have := sy.nontrivial
  obtain ⟨y,ne⟩ := exists_ne (0 : Y)
  apply ne
  refine (Module.evalEquiv ℂ Y).injective ?_
  rw [map_zero]
  exact LinearMap.ext fun b => vanish b y

/-- Surjectivity criterion: invariants in duals of the family detect
proper compact subgroups. -/
public lemma surjective (p : Palette P) [T2Space G]
    {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
    (i : H →* G) (c : Continuous i)
    (fixed : ∀ X, P X → ∀ (a : X →ₗ[ℂ] ℂ), (∀ h x, a (X.ρ (i h) x) = a x) →
      ∀ g x, a (X.ρ g x) = a x) :
    Surjective i := by
  borelize H
  intro g
  let s : C(H,G) := ⟨i,c⟩
  let t : C(H,G) := ⟨fun h => i h * g, c.mul continuous_const⟩
  let L := fun j : C(H,G) => (μ H).comp (ContinuousMap.compCLM ℂ ℂ j)
  have e : ∀ f, L t f = L s f := by
    apply p.of_view (isClosed_eq (L t).continuous (L s).continuous)
    intro X hx a x
    let v := view (p.cont hx) a
    let b := (L s).toLinearMap ∘ₗ v
    have hb h y : b (X.ρ (i h) y) = b y := by
      refine rotate ((v _).comp s) ((v _).comp s) h (fun k => ?_)
      exact (view_ρ (p.cont hx) ..).trans (congrArg (v y) (map_mul i k h).symm)
    refine Eq.trans ?_ (fixed X hx b hb g x)
    exact congrArg (μ H)
      (show (v x).comp t = (v (X.ρ g x)).comp s from
        ContinuousMap.ext fun h => (view_ρ (p.cont hx) ..).symm)

  by_contra! k
  have dj : Disjoint (Set.range s) (Set.range t) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,(h : i y * g = i x)⟩
    exact k (y⁻¹*x) (by rw [map_mul, map_inv, ← h, inv_mul_cancel_left])
  obtain ⟨f,h₀,h₁,-⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range s.continuous).isClosed (isCompact_range t.continuous).isClosed dj
  let z : C(G,ℂ) := ⟨_, Complex.continuous_ofReal.comp f.continuous⟩
  have ss (x) : z (s x) = 0 := by simpa [z] using h₀ (Set.mem_range_self x)
  have tt (x) : z (t x) = 1 := by simpa [z] using h₁ (Set.mem_range_self x)
  have : (∫ x, z (t x) ∂haarProb H) = (∫ x, z (s x) ∂haarProb H) := e z
  simp [tt,ss] at this

end Palette
end OAI.NumberTheory.Langlands.BlochKato.GCC
