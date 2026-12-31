module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tether.Chain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! Addition as shear. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point
open Set
open scoped Pointwise

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

theorem Tether.shear {A B C T : Set X}
    (hu : E.Tether A {0}) (x : E.Stone X)
    (a : E.Stable A) (b : E.Compact B) (na : A.Nonempty) (nb : B.Nonempty)
    (ab : ∀ u ∈ A, ∀ v ∈ B, u+v ∈ C)
    (c : E.Compact T) :
    E.h A (T-B) + E.h B T ≤ E.h C T := by
  let f : X × X → X := fun p => p.1+p.2
  have e : E.Equivar f := fun m p => (smul_add ..).symm
  let R := f ⁻¹' T ∩ Prod.snd ⁻¹' B
  have r : E.Compact R := (x.prod x).inter
    ((x.prod x).preimage x e c) ((x.prod x).preimage x equivar_snd b)
  have l : Prod.fst '' R ⊆ T-B := by
    rintro _ ⟨⟨u,v⟩,⟨h,k⟩,rfl⟩
    exact ⟨u+v,h,v,k,add_sub_cancel_right ..⟩
  have h : Prod.snd '' (R ∩ Prod.fst ⁻¹' {0}) ⊆ T := by
    rintro _ ⟨⟨u,v⟩,⟨⟨h,_⟩,k⟩,rfl⟩
    change u = 0 at k
    change u+v ∈ T at h
    rwa [k, zero_add] at h
  refine (add_le_add (E.h_mono .rfl l) (E.h_mono .rfl h)).trans <|
    (hu.chain x x a b.stable na nb r).trans ?_
  calc
    _ ≤ E.h (A ×ˢ B) ((A ×ˢ B) ∩ f ⁻¹' T) :=
      E.h_mono .rfl (fun _ w => show _ ∈ R from ⟨w.2,w.1.2⟩)
    _ ≤ _ := by
      rw [(a.prod b.stable).h_local, e.h_preimage]
      refine E.h_mono ?_ .rfl
      rintro _ ⟨p,w,rfl⟩
      exact ab _ w.1 _ w.2

end Point

end OAI.NumberTheory.Langlands.BlochKato.TP
