module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Mixture
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Archimedean weights for gauges over any subfield
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

namespace Arch
open NumberField Meters

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable [Algebra K F]

def project (K : Type) [Field K] [Algebra K F] (e : F →+* ℂ) : InfinitePlace K :=
  .mk (e.comp (algebraMap K F))

def rep (F : Type) [Field F] [NumberField F] [Algebra K F]
    (v : InfinitePlace K) : F →+* ℂ := ComplexEmbedding.lift F v.embedding

theorem project_rep (v : InfinitePlace K) : project K (rep F v) = v := by
  rw [project,rep,ComplexEmbedding.lift_comp_algebraMap,InfinitePlace.mk_embedding]

theorem avg_res (f : (K →+* ℂ) → ℝ) :
    favg (fun e : F →+* ℂ => f (e.comp (algebraMap K F))) = favg f := by
  classical
  let ρ (e : F →+* ℂ) := e.comp (algebraMap K F)
  have count u : ({e | ρ e = u} : Finset _).card = Module.finrank K F := by
    let := u.toAlgebra
    let eq : (F →ₐ[K] ℂ) ≃ {e // ρ e = u} :=
      { toFun v := ⟨v.toRingHom, RingHom.ext fun x => v.commutes x⟩
        invFun v := { v.val with commutes' := RingHom.congr_fun v.property }
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← Fintype.card_subtype, ← Fintype.card_congr eq, AlgHom.card]
  have part u : (∑ e with ρ e = u, f (ρ e)) = Module.finrank K F * f u := by
    suffices (∑ e with ρ e = u, f (ρ e)) = ∑ _e with ρ _e = u, f u by simpa [count] using this
    exact Finset.sum_congr rfl (fun _ h => congrArg f (Finset.mem_filter.mp h).2)
  change favg (fun e => f (ρ e)) = _
  rw [favg_eq,favg_eq,Embeddings.card,Embeddings.card,
    ← Module.finrank_mul_finrank ℚ K F, ← Finset.sum_fiberwise _ ρ]
  simp_rw [part]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ),
    mul_div_mul_left _ _ (by exact_mod_cast Module.finrank_pos.ne')]


theorem weights (f : (F →+* ℂ) → ℝ)
    (h : ∀ e g, project K e = project K g → f e = f g) :
    favg f =
      ∑ v : InfinitePlace K, (v.mult / Module.finrank ℚ K : ℝ) * f (rep F v) := by
  classical
  let r := fun u : K →+* ℂ => f (rep F (.mk u))
  have eq : favg f = favg r :=
    (congrArg favg (funext fun e => h e (rep F (project K e)) (project_rep _).symm)).trans
      (avg_res (F := F) r)
  rw [eq,favg_eq,Embeddings.card, ← Finset.sum_fiberwise _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (rep F v)) (by
    intro u hu; simp [r,(Finset.mem_filter.mp hu).2]),
    Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul, div_mul_eq_mul_div]


variable {N L : Type} {r : Cluster N L} [Algebra K r.F]

/-- Data chosen over subfield K. -/
structure Defined (K : Type) [Field K] [Algebra K r.F] (u : r.Mixture) : Prop where
  D (i e g) : project K e = project K g → u.D i e = u.D i g
  y (i x) : r.y i x ∈ Set.range (algebraMap K r.F)
  poly (i b) : (u.g.Q i).coeff b ∈ Set.range (algebraMap K r.F)

variable {u : r.Mixture} (h : Defined K u) {e g : r.F →+* ℂ}

omit [NumberField K] in
private theorem mirror (eq : project K e = project K g) :
    ∃ j : ℂ ≃+* ℂ, (∀ z, ‖j z‖ = ‖z‖) ∧
      ∀ z ∈ Set.range (algebraMap K r.F), g z = j (e z) := by
  rcases InfinitePlace.mk_eq_iff.mp eq with a|a
  · refine ⟨.refl _, fun _ => rfl, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact (RingHom.congr_fun a z).symm
  · refine ⟨Complex.conjAe.toRingEquiv, Complex.norm_conj, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact (RingHom.congr_fun a z).symm

include h

omit [NumberField K] in
lemma Defined.tail (π i) (eq : project K e = project K g) :
    r.tailRMS π u.D i e = r.tailRMS π u.D i g := by
  obtain ⟨_,hn,q⟩ := mirror eq
  simp_rw [Cluster.tailRMS, h.D i e g eq, fun x => q _ (h.y i x), hn]

omit [NumberField K] in
private theorem send (eq : project K e = project K g) (i x) :
    u.value i e '' u.zone e x ⊆ u.value i g '' u.zone g x := by
  obtain ⟨j,hn,q⟩ := mirror eq
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨j ∘ z, fun k => ?_, ?_⟩
  · rw [Function.comp_apply, q _ (h.y k x), ← map_sub, hn, ← h.D k e g eq]
    exact hz k
  · have hp : (u.g.Q i).map g = ((u.g.Q i).map e).map (j : ℂ →+* ℂ) := by
      ext b : 1
      rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map,MvPolynomial.coeff_map]
      exact q _ (h.poly i b)
    unfold Cluster.Mixture.value
    erw [hp, ← MvPolynomial.map_eval (j : ℂ →+* ℂ), hn]


omit [NumberField K] in
lemma Defined.Y (eq : project K e = project K g) (i) :
    u.Y i e = u.Y i g := by
  funext x
  unfold Cluster.Mixture.Y Cluster.Mixture.maximum
  rw [Set.Subset.antisymm (send h eq i x) (send h eq.symm i x), h.D i e g eq]

open Classical in
/-- Archimedean sums may be computed over K. -/
theorem Defined.weights (d : r.Param) :
    let av (f : (r.F →+* ℂ) → ℝ) :=
      ∑ v : InfinitePlace K, (v.mult / Module.finrank ℚ K : ℝ) * f (rep r.F v)
    u.cost d =
      ∑ i, if i ∈ u.plain then
        d.2 i * av (u.D i) +
        2 * r.m.A i * (Real.log (5 + 2 * (u.active i).card) + av (r.tailRMS d.1 u.D i))
      else
        u.G i + av (fun σ => d.2 i * u.D i σ + r.m.A i * Psi.quantile d.1 (u.Y i σ)) := by
  intro av
  unfold Cluster.Mixture.cost
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [Arch.weights _ (h.D i), Arch.weights _ (fun _ _ => h.tail d.1 i)]
  · rw [Arch.weights (K := K)]
    intro e g eq
    rw [h.D i e g eq, h.Y eq]

end Arch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
