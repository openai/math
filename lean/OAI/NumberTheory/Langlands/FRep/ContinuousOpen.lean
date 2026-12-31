module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Continuity at the identity and open kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Filter Topology

variable {k : Type} [Field k] [TopologicalSpace k]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {X : FRep k G}

section
variable [ContinuousMul G]

theorem isContinuous_of_one
    (h : ∀ (x : X) (l : X →ₗ[k] k), Tendsto (fun g => l (X.ρ g x)) (𝓝 1) (𝓝 (l x))) :
    X.IsContinuous := by
  intro x l
  rw [continuous_iff_continuousAt]
  intro g
  have h' : Tendsto (fun g' => g' * g⁻¹) (𝓝 g) (𝓝 1) :=
    (mul_inv_cancel g) ▸ (continuous_id.mul continuous_const).continuousAt
  apply ((h (X.ρ g x) l).comp h').congr'
  filter_upwards with a
  change l (X.ρ (a * g⁻¹) (X.ρ g x)) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

theorem IsContinuous.of_comp (f : H →* G) (hf : IsOpenMap f)
    (h : (X.comp f).IsContinuous) : X.IsContinuous := by
  apply isContinuous_of_one
  intro x l
  have h' : 𝓝 (1 : G) ≤ Filter.map f (𝓝 1) := by simpa using hf.nhds_le 1
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) h'
  simpa [ContinuousAt] using! (h x l).continuousAt (x := 1)

end

variable [T1Space k]

lemma IsContinuous.isClosed_fiber (h : X.IsContinuous) (a : Module.End k X) :
    IsClosed {g | X.ρ g = a} := by
  let b := Module.finBasis k X
  have : {g | X.ρ g = a} =
      ⋂ (x : X) (l : X →ₗ[k] k), {g | l (X.ρ g x) = l (a x)} := by
    ext g
    simp only [Set.mem_ofPred, Set.mem_iInter]
    exact ⟨fun e x l => by rw [e], fun e => LinearMap.ext fun x => b.repr.injective
      (Finsupp.ext fun i => e x (b.coord i))⟩
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun l => isClosed_singleton.preimage (h x l)

theorem IsContinuous.openKer_of_finite (h : X.IsContinuous) (hX : (Set.range X.ρ).Finite) :
    X.OpenKer := by
  rw [OpenKer, ← isClosed_compl_iff]
  have : (X.ρ.ker : Set G)ᶜ = ⋃ a ∈ Set.range X.ρ \ {1}, {g | X.ρ g = a} := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [this]
  exact hX.sdiff.isClosed_biUnion fun a _ => h.isClosed_fiber a

end OAI.NumberTheory.Langlands.FRep
