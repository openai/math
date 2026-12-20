module

public import OAI.NumberTheory.BSD.C06.Pair.Row
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width

/-!
# Row coordinates
Bridge Color-uniform scopes reindexed by arbitrary types,
and comparison with `diagW`.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C06.Pair.Row
open scoped ComplexOrder

public section

variable {c : Color} {J : Scope} {ι : Type}

@[expose] def ofEquiv (u : Uniform J c) (e : ι ≃ J) : Row c ι where
  get i := e i
  inj := Subtype.val_injective.comp e.injective
  color i := u.1 (e i).property
  div i := u.2 (e i).property
  scope := J
  mem_scope_iff := by
    intro x
    constructor
    · intro hx
      exact ⟨e.symm ⟨_, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property

lemma ofEquiv_equiv (u : Uniform J c) (e : ι ≃ J) :
    (ofEquiv u e).equiv = e :=
  Equiv.ext fun _ => rfl

lemma diag_eq_diagW (r : Row c ι) (a) :
    r.diag a = diagW (a ∘ r.equiv.symm) :=
  eq_diagW (r.diag_in _) (fun _ _ => r.diag_off a) (r.diag_showQ a)

lemma ofEquiv_diag (u : Uniform J c) (e : ι ≃ J) (a) :
    (ofEquiv u e).diag a = diagW (a ∘ e.symm) := by
  rw [diag_eq_diagW, ofEquiv_equiv]
  rfl

lemma ofEquiv_refl_diag (u : Uniform J c) (a) :
    (ofEquiv u (Equiv.refl J)).diag a = diagW a :=
  ofEquiv_diag u _ a

end
end OAI.NumberTheory.BSD.C06.Pair.Row
