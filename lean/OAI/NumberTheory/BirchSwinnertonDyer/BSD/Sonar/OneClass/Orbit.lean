module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character

/-!
# Filling an orbit of twists

For isogeny-class recovery of the opening fourfold X. Use this for
ρ the representation from the elliptic curve; σ from X or a competing
variety.

We will have ρ+σ invariant under twisting by certain chars; and
on their common kernel, ρ only has scalar endomorphisms. Thus the
multiplicity argument here: ρ certainly occurs in ρ+σ. So all its
twists occur. They're pairwise orthogonal, so all occur together;
this exhausts the dimension. Thus the character of σ is determined.

This does the orbit argument after adding ρ (restoring the omitted
member), rather than virtually.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function _root_.Representation Representation
open scoped RepNotation

variable {k Γ ι V W : Type} [Field k] [Group Γ]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k Γ V) (σ : Representation k Γ W)
    (χ : ι → Γ →* k)

def ScalarCentralizer : Prop :=
  ∀ f : Module.End k V, (∀ g, (∀ i, χ i g = 1) → Commute f (ρ g)) → ∃ c : k, f = c • 1

lemma orthogonal (hs : ScalarCentralizer ρ χ)
    {i j : ι} (hne : χ i ≠ χ j) (f : ρ.twist (χ i) →ᵣ ρ.twist (χ j)) (v : V) :
    f v = 0 := by
  obtain ⟨c,e⟩ := hs f.toLinearMap fun g hg => by
    have h := f.isIntertwining' g
    rw [twist_apply, twist_apply, hg, hg, one_smul] at h
    exact h
  have ef (x : V) : f x = c • x := DFunLike.congr_fun e x
  by_contra hn
  apply hne
  ext g
  have h : χ i g • f v = χ j g • f v := by
    have t := f.comm g (ρ g⁻¹ v)
    rw [twist_apply, twist_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      ef, ef, map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at t
    simpa [ef] using t
  exact smul_left_injective k hn h

variable [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]

lemma split (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (hv : ∀ i g, χ i g ≠ 1 → (ρ.prod σ).character g = 0) (i : ι) :
    ∃ (j : ρ.twist (χ i) →ᵣ ρ.prod σ) (p : ρ.prod σ →ᵣ ρ.twist (χ i)), LeftInverse p j := by
  let T := (ρ.prod σ).twist (χ i)
  have h : T.character = (ρ.prod σ).character := by
    funext g
    rw [character_twist]
    by_cases hg : χ i g = 1
    · rw [hg, one_mul]
    · rw [hv i g hg, mul_zero]
  obtain ⟨e⟩ := ((hρ.prod hσ).twist (χ i)).equiv_of_character_eq (hρ.prod hσ) h
  let j : ρ.twist (χ i) →ᵣ T :=
    .ofLinearMap (LinearMap.inl k V W) (by intro g v; simp [T])
  let p : T →ᵣ ρ.twist (χ i) := .ofLinearMap (LinearMap.fst k V W) (fun _ _ => rfl)
  refine ⟨e.toIntertwiningMap.comp j, p.comp e.symm.toIntertwiningMap, fun v => ?_⟩
  exact congrArg p (e.symm_apply_apply (j v))

lemma orbit_fill [Fintype ι] (hd : Injective χ) (hs : ScalarCentralizer ρ χ)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (hv : ∀ i g, χ i g ≠ 1 → (ρ.prod σ).character g = 0)
    (size : (ρ.prod σ).character 1 = Fintype.card ι * ρ.character 1) :
    (ρ.prod σ).character = (pi fun i => ρ.twist (χ i)).character := by
  choose j p h using split ρ σ χ hρ hσ hv
  let f : ρ.prod σ →ᵣ pi (fun i => ρ.twist (χ i)) :=
    .ofLinearMap (LinearMap.pi fun i => (p i).toLinearMap)
      (fun g v => funext fun i => (p i).comm g v)
  have hf : Surjective f := by
    intro x
    refine ⟨∑ i, j i (x i), ?_⟩
    funext b
    change p b (∑ i, j i (x i)) = _
    rw [map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · exact h b _
    · intro a _ ne
      exact orthogonal ρ χ hs (hd.ne ne) ((p b).comp (j a)) _
  refine char_iso (f.ofBijective ⟨?_, hf⟩)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) ?_).mpr hf
  rw [char_one, char_one] at size
  apply Nat.cast_injective (R := k)
  simpa [Module.finrank_pi_fintype] using size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
