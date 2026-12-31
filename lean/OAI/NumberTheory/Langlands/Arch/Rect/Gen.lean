module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectGeneration
public import OAI.NumberTheory.Langlands.Arch.Rect.Lift
import OAI.NumberTheory.Langlands.Arch.Rect.Project
import OAI.NumberTheory.Langlands.Arch.Rect.Rank
import OAI.Analysis.Langlands.ZeroCutoff
import OAI.Analysis.Langlands.QuadraticGaussians
import OAI.NumberTheory.Langlands.HilbRep.Iso
import OAI.NumberTheory.Langlands.HilbRep.KFinite

/-!
# Generation of K-finite Whittaker functions

The Godement integral `D` on compact frame tests lies in the Whittaker model.
We also need generation by Gaussian-polynomial `D`. We do *not* prove model
membership on every test (or convergence of the corresponding inducing
section). Instead:
* Test divisible by a high power of a polynomial vanishing on lower rank ⇒
  approximate by compact frame tests in requisite finite order.
* Compact frame test ⇒ Schwartz approximate by Gaussians divisible as above.
* Therefore after K-projection, we have equality of spans (one a priori
  finite dimensional).
* Use the finite K-orbit **span** of Gaussian tests to unproject.
-/

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open _root_.MeasureTheory MGL HilbRep Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {m : ℕ}

local notation "G" => MGL (m+1) K
local notation "C" => maxK (m+1) K
local notation "S" => matGauss m (m+1) K

public structure GaussFacts (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsArch K] : Prop where
  dense : Dense (matGauss m (m+1) K : Set (Test m K))
  stable {Φ} : Φ ∈ matGauss m (m+1) K →
    ∀ k : maxK (m+1) K, pull 1 k.val Φ ∈ matGauss m (m+1) K
  orbit {Φ} : Φ ∈ matGauss m (m+1) K →
    (Submodule.span ℂ (Set.range (fun k : maxK (m+1) K => pull 1 k.val Φ))).FG

def DivTest (N : ℕ) (Φ : Test m K) : Prop :=
  ∃ p : Mat m K → ℂ, IsRealPoly p ∧ (∀ X, p X ≠ 0 → FullRank X) ∧
    ∃ f : Test m K, ∀ X, Φ X = p X ^ (N+1) * f X

lemma approx_frame {N : ℕ} {Φ : Test m K} (h : DivTest N Φ) :
    ∃ f : ℕ → Test m K, (∀ n : ℕ, Valid (f n)) ∧ Tendsto (fun n => schwartzBound N (Φ - f n)) atTop (𝓝 0) := by
  obtain ⟨p,hp,pnz,g,e⟩ := h
  obtain ⟨ε,-,pos,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf hs hb using fun n => schwartz_approx_off_zero (f:=g) hp.hasTemperateGrowth
    e (Nat.lt_succ_self N) (pos n)
  refine ⟨f,fun n => ⟨hf n,fun X hx => (full_iff _).mp (pnz X (hs n hx).2)⟩, ?_⟩
  exact squeeze_zero (fun _ => apply_nonneg _ _) (fun n => (hb n).le) l

lemma approx_div (facts : GaussFacts m K) (N : ℕ) {Φ : Test m K} (h : Valid Φ) :
    ∃ f : ℕ → Test m K, (∀ n : ℕ, f n ∈ S ∧ DivTest N (f n)) ∧
      Tendsto (fun n => schwartzBound N (Φ - f n)) atTop (𝓝 0) := by
  obtain ⟨p,hp,e⟩ := exists_rank_poly (m:=m) (K:=K)
  obtain ⟨g,eq⟩ := h.div_poly hp (fun X => (e X).mpr) (N+1)
  obtain ⟨f,hf,t⟩ := mem_closure_iff_seq_limit.mp (facts.dense g)
  have power : IsRealPoly (p^(N+1)) := (Algebra.adjoin ℂ _).pow_mem hp _
  let T := SchwartzMap.smulLeftCLM ℂ (p^(N+1))
  have mult (v : Test m K) X : T v X = p X ^ (N+1) * v X :=
    SchwartzMap.smulLeftCLM_apply_apply power.hasTemperateGrowth v X
  refine ⟨fun n => T (f n), fun n => ⟨?_, p, hp,
    fun X z => (full_iff _).mpr ((e X).mp z), f n, mult (f n)⟩, ?_⟩
  · obtain ⟨q,hq,eq⟩ := hf n
    refine ⟨_,power.mul hq,fun X => ?_⟩
    rw [mult,eq,← mul_assoc]
    rfl
  · have e : T g = Φ := by ext; rw [mult, ← eq]
    simpa [Function.comp_def,e] using ((continuous_schwartzBound N).tendsto _).comp
      (tendsto_const_nhds (x:=Φ) |>.sub ((T.continuous.tendsto _).comp t))

def coeffModel {n : ℕ} {π : HilbRep (MGL n K)} (L : π.Smooth →L[ℂ] ℂ)
    (U : Submodule ℂ (MGL n K → ℂ)) : Prop :=
  ∀ Y, Y ∈ U ↔ ∃ x : π.Smooth, π.KFinite (maxK n K) x ∧ Y = coeff L x

variable {ψ : AddCharacter K}

lemma coeffModel_of {n : ℕ} {π : HilbRep (MGL n K)} {L : π.Smooth →L[ℂ] ℂ}
    (hu : WhUnique π) (hψ : ψ ≠ 1) (h : L ∈ wh ψ π) (hne : L ≠ 0) :
    coeffModel L (KWhittaker ψ π) := by
  intro Y
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact coeff_mem_K h x hx⟩
  let V := (π.res (maxK n K)).finitePart.comap π.sVal.toLinearMap
  suffices KWhittaker ψ π ≤ V.map (coeff L).toLinearMap from
    fun hy => by obtain ⟨x,hx,rfl⟩ := this hy; exact ⟨x,hx,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,x,hx,rfl⟩
  obtain ⟨c,rfl⟩ := hu ψ hψ L h hne T hT
  exact ⟨c • x,V.smul_mem c hx,(map_smul (coeff L) _ _).trans (coeff_smul L x c).symm⟩

lemma coeffModel_recur [HasArchRecur] [PrincipalWh] (η : Fin (m+1) → LocalChar K)
    {L : (recur η).Smooth →L[ℂ] ℂ}
    (hψ : ψ ≠ 1) (h : L ∈ wh ψ _) (hne : L ≠ 0) :
    coeffModel L (KWhittaker ψ (principal η)) := by
  obtain ⟨e,he,-⟩ := HasArchRecur.recIso η
  let f := (smoothIso e he).toContinuousLinearMap
  have s : Function.Surjective f := (smoothIso e he).surjective
  have hw : L.comp f ∈ wh ψ _ := comp_mem_wh h (smoothIso_sρ e he)
  intro Y
  rw [coeffModel_of (PrincipalWh.unique η) hψ hw (whExact_of_dense s.denseRange L h hne) Y]
  have eq := coeff_comp L (f:=f) (smoothIso_sρ e he)
  have k (x) : (recur η).KFinite C (f x) ↔ (principal η).KFinite C x :=
    he.kFinite_iff e.injective C x.val
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨f x,(k x).mpr hx,eq x⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := s y
    exact ⟨x,(k x).mp hy,(eq x).symm⟩

variable [MeasurableSpace K] [BorelSpace K]


/-- Pass between frames and Gaussians. The vanishing exponent must work
uniformly for all K-types, rotations, and input W. -/
lemma passage [Bounds] (facts : GaussFacts m K) (hψ : ψ ≠ 1) (b : ℝ) (χ : LocalChar K)
    {π : HilbRep G} (ha : (π.res C).Admissible)
    {L : π.Smooth →L[ℂ] ℂ} {U : Submodule ℂ (G → ℂ)} (model : coeffModel L U)
    (V : Submodule ℂ (G → ℂ)) :
    ∃ N, ∀ W, Input m ψ b W →
      (∀ Φ : Test m K, Valid Φ → ∃ x, D ψ Φ W χ = coeff L x) →
      (∀ Φ ∈ S, D ψ Φ W χ ∈ V) →
      (∀ (τ : UDual C) (Φ : Test m K), Valid Φ → kav τ.projWeight (D ψ Φ W χ) ∈ V) ∧
      (∀ Φ ∈ S, DivTest N Φ → D ψ Φ W χ ∈ U) := by
  obtain ⟨N,ht⟩ := kav_tendsto (m:=m) χ hψ b
  refine ⟨N,fun W w packet hv => ?_⟩
  have both (τ : UDual C) {a : C → ℂ} (c : Continuous a)
      (iso : ∀ x, π.sCompactOp C a x ∈ (π.sProj C τ).range) :
      (∀ Φ, Valid Φ → kav a (D ψ Φ W χ) ∈ V) ∧
      (∀ Φ, DivTest N Φ → kav a (D ψ Φ W χ) ∈ U) := by
    let E := (π.sProj C τ).range.map (coeff L).toLinearMap
    have fd : E.FG := (fg_range_sProj _ _ ha τ).map _
    have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr fd
    have div (Φ) (p : DivTest N Φ) : kav a (D ψ Φ W χ) ∈ E := by
      obtain ⟨f,hf,t⟩ := approx_frame p
      refine E.closed_of_finiteDimensional.mem_of_tendsto (ht W w a c f Φ t)
        (Eventually.of_forall (fun n => ?_))
      obtain ⟨x,e⟩ := packet _ (hf n)
      rw [e,kav_coeff c]
      exact ⟨_,iso x,rfl⟩
    constructor
    · intro Φ p
      obtain ⟨f,hf,t⟩ := approx_div facts N p
      suffices kav a (D ψ Φ W χ) ∈ E ⊓ V from this.2
      have : FiniteDimensional ℂ ↥(E ⊓ V) :=
        Module.Finite.iff_fg.mpr (fd.of_le inf_le_left)
      refine Submodule.closed_of_finiteDimensional _ |>.mem_of_tendsto (ht W w a c f Φ t)
        (Eventually.of_forall (fun n => ?_))
      obtain ⟨g,d⟩ := hf n
      exact ⟨div _ d, (kav_finite χ hψ w _ (facts.orbit g) V).1
        (fun k => hv _ (facts.stable g k)) _ c⟩
    · intro Φ p
      obtain ⟨_,⟨x,rfl⟩,e⟩ := div Φ p
      exact (model _).mpr ⟨_,π.kFinite_sProj C τ x,e.symm⟩
  constructor
  · intro τ
    exact (both τ τ.continuous_projWeight (fun x => ⟨x,rfl⟩)).1
  · intro Φ g d
    apply (kav_finite χ hψ w _ (facts.orbit g) U).2
    intro τ i j
    have c := τ.continuous_matrixWeight i j
    refine (both τ c (fun x => ?_)).2 Φ d
    refine ⟨π.sCompactOp C (τ.matrixWeight i j) x, HilbRep.Smooth.ext ?_⟩
    change (π.sProj C τ (π.sCompactOp C (τ.matrixWeight i j) x)).val = _
    rw [π.val_sProj,π.val_sCompactOp C c]
    exact (π.res C).proj_matrixUnit τ i j x.val

public theorem generates_proof [Bounds] [IwasawaWeightIntegrable] [CrudeWh]
    [PrincipalWh] [HasArchRecur]
    (facts : GaussFacts m K) (hψ : ψ ≠ 1) (η : Fin (m+1) → LocalChar K) :
    Generates ψ η := by
  let σ := principalTail η
  let χ := η (Fin.last m)
  obtain ⟨T,hT,t⟩ := (wh ψ σ).ne_bot_iff.mp (PrincipalWh.ne_bot _ hψ)
  obtain ⟨b,w⟩ := coeff_inputs hψ hT
  have ha := recur_admissible η
  obtain ⟨L,hL,l,e⟩ := godement_lift χ ha hψ w t
  have model := coeffModel_recur η hψ hL l
  let V := Submodule.span ℂ {Y | ∃ W ∈ KWhittaker ψ σ,
    ∃ Φ ∈ S, Y = D ψ Φ W χ}
  obtain ⟨N,h⟩ := passage facts hψ b χ ha model V
  have h' := fun (v : σ.Smooth) (hv : σ.KFinite (maxK m K) v) =>
    h _ (w v) (fun Φ p => ⟨_,(e Φ p v).symm⟩)
      (fun Φ g => Submodule.subset_span ⟨_,coeff_mem_K hT v hv,Φ,g,rfl⟩)
  constructor
  · intro Y hY
    obtain ⟨x,hx,rfl⟩ := (model _).mp hY
    refine packet_total σ χ ha (V.comap (coeff L).toLinearMap) ?_ hx
    intro τ Φ p v hv
    have r := (h' v hv).1 τ Φ p
    rw [← e Φ p v, kav_coeff τ.continuous_projWeight] at r
    exact r
  · refine ⟨N+1, ?_⟩
    intro W hW Φ g p hp r d
    obtain ⟨v,hv,rfl⟩ :=
      ((coeffModel_of (PrincipalWh.unique _) hψ hT t) W).mp hW
    exact (h' v hv).2 Φ g ⟨p,hp,r,d⟩

end OAI.NumberTheory.Langlands.Arch.Rect
