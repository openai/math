module

public import OAI.NumberTheory.Langlands.ED.ExtensionBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # A constant-object family via zero marks -/

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

universe u

variable [Division] [Division.Laws] {C : Ac.{u}} {T : Target C}

private theorem empty_family (ht : T.Effective) (X : C) :
    ∃ A : Diagram Empty C, IsPencil T Set.univ A ∧ ∀ W, A W = X := by
  have sub (W V : Width Empty) : W = V :=
    Width.ext (fun i => Empty.elim i)
  have ex (W V : Width Empty) (f : Division.Arrow W V) :
      ∃ x : Mor X X, ∀ a : K0,
        Division.castArrow rfl (sub V W) f = a • Division.id W →
          x = T.scalar a X := by
    obtain rfl := sub W V
    obtain ⟨a,rfl⟩ := (Division.Laws.scalar_bijective W).2 f
    refine ⟨T.scalar a X, fun b h => ?_⟩
    have : a = b := (Division.Laws.scalar_bijective W).1 h
    rw [this]
  choose m hm using ex
  let A : Diagram Empty C := ⟨fun _ => X, fun {W V} => m W V⟩
  have eq W (a : K0) : A.map (a • Division.id W) = T.scalar a (A W) :=
    hm W W _ _ rfl
  refine ⟨A,⟨.univ, ?_, ?_, ?_, fun W _ => eq W, fun _ _ i => Empty.elim i⟩, fun _ => rfl⟩
  · intro W _
    simpa [ht.scalar_one] using eq W 1
  · intro W V U _ _ _ f g
    obtain rfl := sub W V
    obtain rfl := sub W U
    obtain ⟨a,rfl⟩ := (Division.Laws.scalar_bijective W).2 f
    obtain ⟨b,rfl⟩ := (Division.Laws.scalar_bijective W).2 g
    rw [Division.Laws.smul_comp, Division.id_comp, smul_smul, eq, eq, eq, ht.scalar_mul]
  · intro W V _ _ f g
    obtain rfl := sub W V
    obtain ⟨a,rfl⟩ := (Division.Laws.scalar_bijective W).2 f
    obtain ⟨b,rfl⟩ := (Division.Laws.scalar_bijective W).2 g
    rw [← add_smul, eq, eq, eq, ht.scalar_add]

/-- Every object underlies an all-width family with constant values. -/
public theorem exists_constant_pencil [PencilExtension.{u}]
    (ht : T.Effective) (X : C) (d : Type) [Fintype d] :
    ∃ A : Diagram d C, IsPencil T Set.univ A ∧ ∀ W, A W = X := by
  obtain ⟨A,h,e⟩ := empty_family ht X
  exact ⟨_, h.subst_univ ht 0, fun _ => e _⟩

end OAI.NumberTheory.Langlands.ED
