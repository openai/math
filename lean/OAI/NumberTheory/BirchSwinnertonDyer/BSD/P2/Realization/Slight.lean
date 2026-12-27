module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
import Mathlib.Logic.Equiv.Fintype

/-!
## Imitation on finite sets of blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

variable (R : Realization)

def affected (g : R.Γ) := { b : Option R.Ω × ℝ | g b.1 b.2 ≠ b.2 }

/-- The subgroup moving only finitely many blocks. -/
def slight : Subgroup R.Γ where
  carrier := { g | (R.affected g).Finite }
  one_mem' := by simp [affected]
  mul_mem' {f g} hf hg := (Set.Finite.union hf hg).subset (by
    rintro ⟨c,x⟩ (ne : f c (g c x) ≠ x)
    by_cases h : g c x = x
    · rw [h] at ne
      exact .inl ne
    exact .inr h)
  inv_mem' {g} hg := Set.Finite.subset hg (by
    rintro ⟨c,x⟩ (ne : (g c)⁻¹ x ≠ x) (eq : g c x = x)
    exact ne ((congrArg (g c).symm eq.symm).trans ((g c).symm_apply_apply x)))

theorem affected_none {g : R.Γ} (h : g ∈ R.slight) : {i | g none i ≠ i}.Finite :=
  (Set.Finite.image Prod.snd h).subset fun i hi => ⟨(none,i),hi,rfl⟩

theorem imitate (g : R.Γ) {D : Set (Option R.Ω × ℝ)} (hD : D.Finite) :
    ∃ k ∈ R.slight, ∀ c x, (c,x) ∈ D → k c x = g c x := by
  classical
  let T := D ∪ (fun b => (b.1, g b.1 b.2)) '' D
  have move (c : Option R.Ω) : ∃ p : Equiv.Perm ℝ,
      (∀ x, (c,x) ∉ T → p x = x) ∧ ∀ x, (c,x) ∈ D → p x = g c x := by
    let A := {x | (c,x) ∈ D}
    let B := {x | (c,x) ∈ T}
    have : Finite A := ((hD.image Prod.snd).subset (show A ⊆ _ from
      fun x hx => ⟨(c,x),hx,rfl⟩)).to_subtype
    let i : A → B := fun x => ⟨_, .inl x.2⟩
    let j : A → B := fun x => ⟨_, .inr ⟨_,x.2,rfl⟩⟩
    obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair i j
      (fun _ _ e => Subtype.ext (congrArg (fun b : B => b.val) e))
      (fun _ _ e => Subtype.ext ((g c).injective (congrArg (fun b : B => b.val) e)))
    exact ⟨p.subtypeCongr 1, fun x h => Equiv.Perm.subtypeCongr.right_apply p 1 (a := x) h,
      fun x hx => (Equiv.Perm.subtypeCongr.left_apply_subtype p 1 (i ⟨x,hx⟩)).trans
        (congrArg (fun b : B => b.val) (h _))⟩
  choose k small h using move
  refine ⟨k, (show T.Finite from hD.union (hD.image _)).subset ?_, h⟩
  exact fun _ ne => not_not.mp fun hn => ne (small _ _ hn)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
