module

public import OAI.NumberTheory.Langlands.ED.PencilBasic
public import OAI.NumberTheory.Langlands.ED.PencilExtension

/-! # Consequences of full faithfulness over completions -/

public section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

universe u

variable [Division] [PencilExtension.{u}]
variable {d : Type} [Fintype d] {D : Set (Width d)}
variable {C : Ac.{u}} {T : Target C}
variable {A B : Diagram d C}

/-- Isomorphism property extends. -/
theorem completed_isIso (ht : T.Effective) (hd : IsDomain D)
    (ha : IsPencil T (completed D) A) (hb : IsPencil T (completed D) B)
    {u : ∀ W, Mor (A W) (B W)} (hu : A.Natural B (completed D) u)
    (h : ∀ W ∈ D, (u W).IsIso) :
    ∀ W ∈ completed D, (u W).IsIso := by
  obtain ⟨v,hv,e⟩ := (hu.mono subset_completed).exists_inv h
  obtain ⟨x,hx,ex⟩ := PencilExtension.full ht hd hb ha hv
  have e₁ := PencilExtension.faithful ht hd ha ha (hu.seq hx) .aid
    (by intro W hw; rw [ex W hw, (e W hw).1])
  have e₂ := PencilExtension.faithful ht hd hb hb (hx.seq hu) .aid
    (by intro W hw; rw [ex W hw, (e W hw).2])
  exact fun W hw => ⟨_, e₁ W hw, e₂ W hw⟩

theorem isoOn_completed (ht : T.Effective) (hd : IsDomain D)
    (ha : IsPencil T (completed D) A) (hb : IsPencil T (completed D) B)
    (e : A.IsoOn B D) : A.IsoOn B (completed D) := by
  obtain ⟨u,_,hu,_,h⟩ := e
  obtain ⟨x,hx,ex⟩ := PencilExtension.full ht hd ha hb hu
  apply hx.isoOn
  apply completed_isIso ht hd ha hb hx
  intro W hw
  rw [ex W hw]
  exact ⟨_, h W hw⟩

theorem IsPencil.twist_univ (ha : IsPencil T Set.univ A) (ht : T.Effective) (W : Width d) :
    IsPencil T Set.univ (A.twist W) :=
  PencilExtension.twist ht ha .univ (by simp)

theorem IsPencil.subst_univ {e : Type} [Fintype e]
    (ha : IsPencil T Set.univ A) (ht : T.Effective) (L : Matrix e d GaussRat) :
    IsPencil T Set.univ (A.subst L) :=
  PencilExtension.subst ht ha .univ (by simp)

end OAI.NumberTheory.Langlands.ED
