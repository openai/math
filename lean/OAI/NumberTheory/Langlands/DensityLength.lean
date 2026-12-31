module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

public section

namespace OAI.NumberTheory.Langlands

variable {C D : Ac} [Abel D] {F : AF C D} {G : Type*}
  [AddCommMonoid G] [PartialOrder G]

/-- Length via presentation as a subquotient. -/
theorem Length.presentation (ℓ : Length D G)
    {U Y X : D} {i : Mor U X} {p : Mor U Y} (hi : i.Monic) (hp : p.Epic) :
    ℓ.sb (i.push p.ker) + ℓ Y = ℓ.sb i.range := by
  rw [ℓ.sb_push_monic hi, ← ℓ.rk_epic hp, ℓ.ker_add_rk]
  exact (ℓ.rk_monic hi).symm

namespace AF.SubquotDense

variable (d : F.SubquotDense) {ℓ : Length D G}

include d

/-- Subquotient density lets one test lengths on subobjects of wires. -/
theorem length_ext [IsCancelAdd G] {ℓ' : Length D G}
    (h : ∀ {X} (p : Sb (F X)), ℓ.sb p = ℓ'.sb p) : ℓ = ℓ' := by
  ext Y
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  exact add_left_cancel (a := ℓ.sb (i.push p.ker)) (by
    rw [ℓ.presentation hi hp, h, h, ℓ'.presentation hi hp])

theorem length_faithful (h : ∀ X, StrictMono (ℓ.sb (X := F X))) : ℓ.Faithful := by
  intro Y hy
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  have hp0 : p.ker = ⊤ := by
    by_contra hn
    have hl : i.push p.ker < i.push ⊤ :=
      (i.push_mono le_top).lt_of_ne (fun e => hn (hi.push_injective e))
    have := (h X) hl
    rw [Mor.push_top, ← ℓ.presentation hi hp, hy, add_zero] at this
    exact lt_irrefl _ this
  refine Mor.ext fun y => ?_
  obtain ⟨u,rfl⟩ := hp y
  have : u ∈ p.ker := by simp [hp0]
  simpa using this

end AF.SubquotDense
end OAI.NumberTheory.Langlands
