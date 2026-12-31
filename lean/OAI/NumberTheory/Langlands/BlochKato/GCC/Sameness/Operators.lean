module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Isometries as a topological group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

namespace Operators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Iso" => (E ≃ₗᵢ[ℂ] E)

open Topology

/-- Pointwise topology on self-isometries. -/
scoped instance isoTopology : TopologicalSpace Iso :=
  .induced (fun u : Iso => (u : E → E)) inferInstance

lemma embedding : IsEmbedding (fun u : Iso => (u : E → E)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

scoped instance : T2Space Iso := embedding.t2Space

variable {X : Type*} [TopologicalSpace X]

lemma continuous_iff {f : X → Iso} :
    Continuous f ↔ ∀ v, Continuous (fun x => f x v) :=
  embedding.continuous_iff.trans continuous_pi_iff

lemma eval {f : X → Iso} (hf : Continuous f) {v : X → E} (hv : Continuous v) :
    Continuous (fun x => f x (v x)) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  let g y := dist (v y) (v x) + dist (f y (v x)) (f x (v x))
  apply squeeze_zero (fun _ => dist_nonneg) (g := g)
  · intro y
    dsimp only [g]
    rw [← (f y).dist_map (v y)]
    exact dist_triangle _ _ _
  · have : Continuous g :=
      (hv.dist continuous_const).add (((continuous_iff.mp hf) _).dist continuous_const)
    rw [show 0 = g x by simp [g]]
    exact this.continuousAt

scoped instance : IsTopologicalGroup Iso where
  continuous_mul := continuous_iff.mpr fun _ =>
    eval continuous_fst (continuous_iff.mp continuous_snd _)
  continuous_inv := continuous_iff.mpr fun v => by
    refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_dist_tendsto_zero.mpr ?_
    change Filter.Tendsto (fun w : Iso => dist (w.symm v) (u.symm v)) _ _
    have e (w : Iso) : dist (w.symm v) (u.symm v) =
        dist (w (u.symm v)) (u (u.symm v)) := by
      rw [← w.dist_map, w.apply_symm_apply, u.apply_symm_apply, dist_comm]
    simp_rw [e]
    exact tendsto_iff_dist_tendsto_zero.mp
      ((continuous_iff.mp continuous_id (u.symm v)).continuousAt (x := u))

variable (E) in
def scalar : Circle →* Iso where
  toFun z :=
    ⟨LinearEquiv.smulOfNeZero ℂ E z (by simp), fun x => by
      change ‖(z:ℂ) • x‖ = _
      simp [norm_smul]⟩
  map_one' := LinearIsometryEquiv.ext fun x => one_smul ℂ x
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => mul_smul (α := ℂ) ..

lemma scalar_apply (z : Circle) (x : E) : scalar E z x = (z:ℂ) • x := rfl

lemma scalar_central (z : Circle) (a : Iso) : scalar E z * a = a * scalar E z :=
  LinearIsometryEquiv.ext fun x => (map_smul a (z:ℂ) x).symm

lemma scalar_cont : Continuous (scalar E) :=
  continuous_iff.mpr fun _ => continuous_subtype_val.smul continuous_const

lemma scalar_inj [Nontrivial E] : Function.Injective (scalar E) := by
  obtain ⟨x, hx⟩ := exists_ne (0:E)
  exact fun _ _ e => Subtype.ext (smul_left_injective ℂ hx (DFunLike.congr_fun e x))

lemma scalar_embedding [Nontrivial E] : IsEmbedding (scalar E) :=
  (scalar_cont.isClosedEmbedding scalar_inj).isEmbedding

lemma in_scalar [Nontrivial E] (a : Iso) (z : ℂ) (h : ∀ x, a x = z • x) :
    a ∈ Set.range (scalar E) := by
  obtain ⟨x, hx⟩ := exists_ne (0:E)
  have n : ‖z‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    rw [one_mul, ← norm_smul, ← h, LinearIsometryEquiv.norm_map]
  exact ⟨⟨z, by simpa [Submonoid.unitSphere] using n⟩, LinearIsometryEquiv.ext fun _ => (h _).symm⟩

end Operators
end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
