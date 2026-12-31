module

public import OAI.AlgebraicGeometry.Langlands.Betti.Standard
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
Criterion of local isomorphy and invariance of dimension.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology

section Standard
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [PlotSpace E] [Standard E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [PlotSpace F] [Standard F]
  {f : E → F} {x : E}

lemma Window.deriv_left (e : Window E F) (hx : x ∈ e.source) :
    Function.LeftInverse (fderiv ℂ e.symm (e x)) (fderiv ℂ e x) := by
  have h : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  have h' := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x (e.holoAt_symm (e.map_source hx)).analytic.differentiableAt
    (e.holoAt hx).analytic.differentiableAt, fderiv_id] at h'
  exact fun y => DFunLike.congr_fun h' y

lemma IsoAt.bijective (hf : IsoAt f x) : Function.Bijective (fderiv ℂ f x) := by
  obtain ⟨e, hx, he⟩ := hf
  rw [he.fderiv_eq]
  refine ⟨(e.deriv_left hx).injective, ?_⟩
  have h : Function.RightInverse (fderiv ℂ e.symm (e x))
      (fderiv ℂ e (e.symm (e x))) :=
    e.flip.deriv_left (e.map_source hx)
  rw [e.left_inv hx] at h
  exact h.surjective

lemma HoloAt.iso_of_bijective (hf : HoloAt f x)
    (h : Function.Bijective (fderiv ℂ f x)) : IsoAt f x := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ _
  let : CompleteSpace F := FiniteDimensional.complete ℂ _
  let L : E ≃L[ℂ] F :=
    (LinearEquiv.ofBijective (fderiv ℂ f x).toLinearMap h).toContinuousLinearEquiv
  have hd : HasFDerivAt f (L : E →L[ℂ] F) x := hf.analytic.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ⊤ f x := hf.analytic.contDiffAt
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph f hd hn
  have hx : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd hn
  refine IsoAt.of_inverse (g := e.symm) hf ?_ (e.eventually_left_inverse hx)
    (e.eventually_right_inverse (e.map_source hx))
  exact holoAt_of_analytic (hc.to_localInverse hd hn).analyticAt

def IsoAt.derivEquiv (hf : IsoAt f x) : E ≃L[ℂ] F :=
  (LinearEquiv.ofBijective (fderiv ℂ f x).toLinearMap hf.bijective).toContinuousLinearEquiv

lemma IsoAt.derivEquiv_coe (hf : IsoAt f x) :
    (hf.derivEquiv : E →L[ℂ] F) = fderiv ℂ f x := rfl

lemma IsoAt.dim_eq (hf : IsoAt f x) :
    Module.finrank ℂ E = Module.finrank ℂ F :=
  hf.derivEquiv.toLinearEquiv.finrank_eq

end Standard

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {m n : ℕ}

lemma patch_dim_eq {p : Patch X m} {q : Patch X n} {x}
    (hp : x ∈ p.target) (hq : x ∈ q.target) : m = n := by
  have h : IsoAt (q.symm ∘ p) (p.symm x) := by
    refine IsoAt.comp ?_ (p.isoAt (p.map_target hp))
    rw [p.right_inv hp]
    exact q.flip.isoAt hq
  simpa [V] using h.dim_eq

lemma PureDim.dim_eq (m n) [PureDim X m] [PureDim X n] (x : X) :
    m = n :=
  let ⟨_, hp⟩ := PureDim.patch (n := m) x
  let ⟨_, hq⟩ := PureDim.patch (n := n) x
  patch_dim_eq hp hq

lemma PureDim.param (m : ℕ) [PureDim X m] (x : X) :
    ∃ e : Patch X m, ∃ z ∈ e.source, e z = x := by
  obtain ⟨e, hx⟩ := PureDim.patch (n := m) x
  exact ⟨e, _, e.map_target hx, e.right_inv hx⟩

lemma PureDim.of_isoAtCover (m : ℕ)
    (h : ∀ x : X, ∃ f : X → V m, IsoAt f x) : PureDim X m where
  patch x :=
    let ⟨_, e, hx, _⟩ := h x
    ⟨e.flip, hx⟩

end OAI.AlgebraicGeometry.Langlands.Betti
