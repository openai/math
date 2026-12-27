module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Polynomial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexDR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Filtration

/-!
# Smooth filtration and parameter families from an open line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

section
open Polynomial

variable {U V : Set ℂ}

namespace GM

structure Line (U : Set ℂ) where
  R : Type
  [commRing : CommRing R]
  [alg : Algebra ℂ[X] R]
  p : ℂ[X]
  loc : IsLocalization.Away p R
  σ : Param R U
  ev (z : U) (q : ℂ[X]) : σ z (algebraMap _ _ q) = q.eval (z : ℂ)

attribute [instance] Line.commRing Line.alg

namespace Line
variable (L : Line U)

/-! Basic operations -/

def t : L.R := algebraMap ℂ[X] L.R X

def c : ℂ →+* L.R := (algebraMap ℂ[X] L.R).comp Polynomial.C

lemma σ_c (z : U) (a : ℂ) : L.σ z (L.c a) = a :=
  (L.ev z _).trans (eval_C ..)

lemma σ_t (z : U) : L.σ z L.t = z :=
  (L.ev z _).trans eval_X

instance : Algebra ℂ L.R := L.c.toAlgebra
instance : IsScalarTower ℂ ℂ[X] L.R := .of_algebraMap_eq fun _ => rfl

def smaller (h : V ⊆ U) : Line V where
  R := L.R
  p := L.p
  loc := L.loc
  σ := L.σ.pull (Set.inclusion h) (continuous_inclusion _)
  ev := fun _ => L.ev _

attribute [local instance] Line.loc

variable {A : Type} [CommRing A]

lemma hom_ext {f g : L.R →+* A} (hc : ∀ a, f (L.c a) = g (L.c a))
    (ht : f L.t = g L.t) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers L.p) (Polynomial.ringHom_ext hc ht)

lemma isUnit : IsUnit (algebraMap ℂ[X] L.R L.p) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma eval_ne (z : U) : L.p.eval (z : ℂ) ≠ 0 := by
  rw [← L.ev]; exact (L.isUnit.map _).ne_zero

lemma fiber_test (f : L.R →+* A) (z : U) :
    f (L.t - L.c z) = 0 ↔ f = (f.comp L.c).comp (L.σ z) := by
  rw [map_sub, sub_eq_zero]
  constructor
  · intro h
    exact L.hom_ext (fun a => by rw [RingHom.comp_apply, L.σ_c]; rfl) (by
      rw [h, RingHom.comp_apply, L.σ_t]; rfl)
  · intro e
    exact (DFunLike.congr_fun e L.t).trans (by rw [RingHom.comp_apply, L.σ_t]; rfl)

end Line

lemma exists_line (p : ℂ[X]) (h : ∀ z : U, p.eval (z : ℂ) ≠ 0) :
    ∃ L : Line U, L.p = p := by
  let R := Localization.Away p
  let e (z : U) : R →+* ℂ :=
    IsLocalization.Away.lift p (g := evalRingHom z.val) (h z).isUnit
  have he (z : U) (q : ℂ[X]) : e z (algebraMap ℂ[X] R q) = q.eval (z : ℂ) :=
    IsLocalization.Away.lift_eq p _ _
  refine ⟨{ R := R
            p := p
            loc := inferInstance
            σ := .of e ?_
            ev := he }, rfl⟩
  intro r
  obtain ⟨n,q,hq⟩ := IsLocalization.Away.surj p r
  have hc (q : ℂ[X]) : Continuous (fun z : U => q.eval z.val) :=
    q.continuous.comp continuous_subtype_val
  refine ((hc q).div₀ ((hc p).pow n) (fun z => pow_ne_zero _ (h z))).congr ?_
  intro z
  apply (div_eq_iff (pow_ne_zero _ (h z))).mpr
  rw [← he, ← he, ← map_pow, ← map_mul, hq]

end GM

namespace Param

variable {R R' : Type} [CommRing R] [CommRing R']

/-- Parameter evaluations factored through the coordinate ring of a basic
open in the affine line over ℂ. -/
def OnLine (σ : Param R U) : Prop :=
  ∃ (L : GM.Line U) (f : R →+* L.R), ∀ z, (L.σ z).comp f = σ z

lemma OnLine.pre {σ : Param R U} (h : σ.OnLine) (f : R' →+* R) :
    (σ.pre f).OnLine := by
  obtain ⟨L, g, h⟩ := h
  exact ⟨L,g.comp f,fun z => congrArg (·.comp f) (h z)⟩

lemma OnLine.smaller {σ : Param R U} (h : σ.OnLine) (hV : V ⊆ U) :
    (σ.pull _ (continuous_inclusion hV)).OnLine := by
  obtain ⟨L,f,h⟩ := h
  exact ⟨L.smaller hV,f,fun _ => h _⟩

variable {k : Type} [CommRing k]

lemma onLine [Algebra k[X] R] (σ : Param R U)
    (p : k[X]) (c : k →+* ℂ) [IsLocalization.Away p R]
    (hc : ∀ z a, σ z (algebraMap k[X] R (Polynomial.C a)) = c a)
    (hz : ∀ z : U, σ z (algebraMap k[X] R X) = z) :
    σ.OnLine := by
  let f := mapRingHom c
  have e (z : U) : (σ z).comp (algebraMap k[X] R) = (evalRingHom z.val).comp f := by
    apply Polynomial.ringHom_ext
    · intro x; simp [f,hc]
    simp [f,hz]

  obtain ⟨L,hL⟩ := GM.exists_line (U:=U) (f p) (fun z => by
    change ((evalRingHom z.val).comp f) p ≠ 0
    rw [← e]
    exact ((IsLocalization.Away.algebraMap_isUnit p).map (σ z)).ne_zero)
  have hu : IsUnit (((algebraMap ℂ[X] L.R).comp f) p) := by
    rw [RingHom.comp_apply, ← hL]; exact L.isUnit
  refine ⟨L, IsLocalization.Away.lift p hu, fun z => ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers p)
  rw [e]
  exact RingHom.ext fun q => by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact L.ev z (f q)

end Param
end

open Sing

namespace Scene

variable {X₁ Y : Type} [TopologicalSpace X₁] [TopologicalSpace Y]
    (M : Scene X₁) (N : Scene Y)
    {p q : ℤ}

/-- The filtration on Betti obtained from smooth forms, filtered by left degree.
In general this need not agree with filtrations defined via a compactification. -/
def step (p : ℤ) : (Betti X₁ ℂ).Sub :=
  (M.dRF p).hIm.map M.per

instance (p) : (M.step p).Linear ℂ :=
  DG.Sub.linear_map M.per_linear

lemma per_mem_step {x} : M.per x ∈ M.step p ↔ x ∈ (M.dRF p).hIm := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (M.per_bijective.1 e) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

lemma step_anti : Antitone M.step := by
  intro p q h x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,DG.Sub.hIm_mono (M.dRF_anti h) hy,rfl⟩

lemma step_top (h : p ≤ 0) : M.step p = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨y,rfl⟩ := M.per_bijective.2 x
  simp [M.per_mem_step,M.dRF_top h]

lemma step_pull {f : X₁ → Y} (hf : M.Hol N f)
    {x} (hx : x ∈ N.step p) :
    bPull hf.continuous ℂ x ∈ M.step p := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [← M.per_dRPull N.toStage hf.smooth, M.per_mem_step]
  exact DG.Hom.hIm _ (fun _ => M.dRF_pull N hf) hy

lemma step_mul {x y} (hx : x ∈ M.step p) (hy : y ∈ M.step q) :
    bCup X₁ ℂ x y ∈ M.step (p+q) := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rw [← M.per_dRCup, M.per_mem_step]
  exact DG.Pair.hIm _ (fun _ ha _ hb => M.dRF_mul ha hb) hx hy

end Scene

open _root_.Topology Topology Filter
open scoped BSD.Common.Analytic

namespace GM

variable {U : Set ℂ} {R : Type} [CommRing R] (X : QP R) (σ : Param R U)

def SwingsWith (F : ∀ z : U, ℤ → (X.B (σ z) ℂ).Sub) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (L : ∀ z : U, X.B (σ z) ℂ →ₗ[ℂ] V),
    (∀ (a b : U) (q : Path a b) (x), L b (X.motion σ ℂ q x) = L a x) →
    ∀ (z : U) (p : ℤ), ∀ v ∈ L z '' (F z p),
      ∃ f : ℂ → V, f z = v ∧ AnalyticAt ℂ f (z : ℂ) ∧
        (∀ᶠ w : U in 𝓝 z, f w ∈ L w '' (F w p)) ∧
        deriv f (z : ℂ) ∈ L z '' (F z (p-1))

def Swings : Prop :=
  SwingsWith X σ (fun z => ((X.bc (σ z)).scene (.id ℂ)).step)

lemma swings_reset : Swings X σ.reset ↔ Swings X σ := Iff.rfl

lemma swings_pre {S : Type} [CommRing S] (ρ : Param S U) (a : R →+* S) :
    Swings X (ρ.pre a) ↔ Swings (X.bc a) ρ := Iff.rfl

lemma swings_open
    (h : ∀ z : U, ∃ D : Set ℂ, z.val ∈ D ∧ IsOpen D ∧ ∃ h : D ⊆ U,
      Swings X (σ.pull _ (continuous_inclusion h))) :
    Swings X σ := by
  intro V _ _ L hl z p v hv
  obtain ⟨D,hz,ho,i,H⟩ := h z
  let g := Set.inclusion i
  let y : D := ⟨z.val,hz⟩
  obtain ⟨f,hf,ha,he,hd⟩ := H (fun w => L (g w))
    (fun a b q => hl _ _ (q.map (continuous_inclusion i))) y p v hv
  refine ⟨f,hf,ha,?_,hd⟩
  have hh : Topology.IsOpenEmbedding g := .inclusion i (ho.preimage continuous_subtype_val)
  rw [show z = g y from rfl, ← hh.map_nhds_eq]
  exact he

lemma swings_iff :
    Swings X σ ↔ SwingsWith X σ (fun z => (X.scene (σ z)).step) := by
  unfold Swings
  exact Iff.rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM
