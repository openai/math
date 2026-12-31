module

public import OAI.NumberTheory.Langlands.FRep.Germ
public import OAI.NumberTheory.Langlands.FRep.OpenKer

/-!
# Evaluation on an Artin twist

The germ space of Hom(τ,X) identifies with Hom(τ,germs of X), since τ is
constant near 1. The same holds for any subspace construction that respects
maps intertwining near 1. Consequently fixed vectors identify with
intertwining maps out of τ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Topology Filter

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]

section
variable {X Y : FRep k G}

/-- Apply to coefficients a map intertwining near 1. -/
def postGerm (f : X →ₗ[k] Y)
    (hf : ∀ᶠ g in 𝓝 1, ∀ x, f (X.ρ g x) = Y.ρ g (f x)) :
    X.Germ →ₗ[k] Y.Germ :=
  X.mapGerm id tendsto_id f (fun x => hf.mono (fun _ h => h x))

@[simp] lemma postGerm_germ (f : X →ₗ[k] Y) (hf) (c) :
    postGerm f hf (X.germ c) = Y.germ (fun g => f (c g)) := rfl

end

variable (X : FRep k G) {τ : FRep k G} (h : τ.OpenKer)

include h

lemma OpenKer.eventually_inv_eq_one : ∀ᶠ g in 𝓝 (1 : G), τ.ρ g⁻¹ = 1 := by
  filter_upwards [h.eventually] with g hg
  simpa [hg] using (τ.ρ.map_mul g⁻¹ g).symm

/-- Evaluation on a vector. -/
def evalGermAt (t : τ) : (τ.linHom X).Germ →ₗ[k] X.Germ :=
  postGerm (LinearMap.applyₗ t) (by
    filter_upwards [h.eventually_inv_eq_one] with g hg' f
    change τ →ₗ[k] X at f
    change X.ρ g (f (τ.ρ g⁻¹ t)) = X.ρ g (f t)
    rw [hg']; rfl)

@[simp] lemma evalGermAt_germ (t : τ) (c : G → τ →ₗ[k] X) :
    X.evalGermAt h t ((τ.linHom X).germ c) = X.germ (fun g => c g t) := rfl

def evalGerm : (τ.linHom X).Germ →ₗ[k] (τ →ₗ[k] X.Germ) where
  toFun z := {
    toFun := fun t => X.evalGermAt h t z
    map_add' t u := by
      induction z using Germ.inductionOn
      rw [evalGermAt_germ, evalGermAt_germ, evalGermAt_germ, ← map_add]
      exact congrArg _ (funext (fun _ => map_add _ _ _))
    map_smul' a t := by
      induction z using Germ.inductionOn
      rw [evalGermAt_germ, evalGermAt_germ, ← map_smul]
      exact congrArg _ (funext (fun _ => map_smul _ _ _))
  }
  map_add' z w := LinearMap.ext fun t => map_add (X.evalGermAt h t) z w
  map_smul' a z := LinearMap.ext fun t => map_smul (X.evalGermAt h t) a z

lemma evalGerm_apply (z) (t) : X.evalGerm h z t = X.evalGermAt h t z := rfl

/-- Insert into a rank-one direction. -/
def insertGerm (l : τ →ₗ[k] k) : X.Germ →ₗ[k] (τ.linHom X).Germ :=
  postGerm (LinearMap.smulRightₗ l) (by
    filter_upwards [h.eventually_inv_eq_one] with g hg x
    refine LinearMap.ext fun t => ?_
    change l t • X.ρ g x = X.ρ g (l (τ.ρ g⁻¹ t) • x)
    rw [hg, map_smul]
    rfl)

lemma evalGerm_insert (l : τ →ₗ[k] k) (z : X.Germ) (t : τ) :
    X.evalGerm h (X.insertGerm h l z) t = l t • z := by
  induction z using Germ.inductionOn
  rw [← map_smul]
  rfl

open Module

lemma sum_insert_eval {ι : Type} [Fintype ι] (b : Basis ι k τ) (z) :
    ∑ i, X.insertGerm h (b.coord i) (X.evalGerm h z (b i)) = z := by
  induction z using Germ.inductionOn with
  | mk c =>
    change G → τ →ₗ[k] X at c
    let d (i) : G → τ →ₗ[k] X := fun g => (b.coord i).smulRight (c g (b i))
    have hd : ∑ i, d i = c := by
      funext g
      refine LinearMap.ext fun t => ?_
      rw [Finset.sum_apply, LinearMap.sum_apply]
      simpa only [map_sum, map_smul] using! congrArg (c g) (b.sum_repr t)
    change ∑ i, (τ.linHom X).germ (d i) = _
    rw [← map_sum]
    exact congrArg _ hd

lemma bijective_evalGerm : Function.Bijective (X.evalGerm h) := by
  let b := finBasis k τ
  constructor
  · intro z w e
    rw [← X.sum_insert_eval h b z, ← X.sum_insert_eval h b w, e]
  · intro f
    refine ⟨∑ i, X.insertGerm h (b.coord i) (f (b i)), LinearMap.ext fun t => ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    simp_rw [evalGerm_insert]
    simpa only [map_sum, map_smul] using! congrArg f (b.sum_repr t)

lemma evalGerm_action [IsTopologicalGroup G] (g : G) (z) (t : τ) :
    X.evalGerm h ((τ.linHom X).germRep g z) (τ.ρ g t) = X.germRep g (X.evalGerm h z t) := by
  induction z using Germ.inductionOn with
  | mk c =>
    change G → τ →ₗ[k] X at c
    change X.germ (fun a => X.ρ g (c _ (τ.ρ g⁻¹ (τ.ρ g t)))) = _
    simp_rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl

lemma evalGerm_mem_iff
    (m : (Y : FRep k G) → Submodule k Y.Germ)
    (hm : ∀ {Y Z : FRep k G} (f : Y →ₗ[k] Z) (hf) {z}, z ∈ m Y → postGerm f hf z ∈ m Z)
    (z) :
    z ∈ m (τ.linHom X) ↔ ∀ t, X.evalGerm h z t ∈ m X := by
  constructor
  · intro hz t
    rw [evalGerm_apply, evalGermAt]
    exact hm _ _ hz
  · intro hz
    rw [← X.sum_insert_eval h (finBasis k τ) z]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [insertGerm]
    exact hm _ _ (hz _)

lemma evalGerm_fixed_iff [IsTopologicalGroup G] (z) :
    (∀ g, (τ.linHom X).germRep g z = z) ↔
      ∀ g t, X.evalGerm h z (τ.ρ g t) = X.germRep g (X.evalGerm h z t) := by
  simp_rw [← evalGerm_action]
  constructor
  · exact fun hz g t => by rw [hz]
  · intro he g
    refine (X.bijective_evalGerm h).1 (LinearMap.ext fun t => ?_)
    have e : τ.ρ g (τ.ρ g⁻¹ t) = t := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact (e ▸ (he g (τ.ρ g⁻¹ t)).symm)

end OAI.NumberTheory.Langlands.FRep
