module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.LinearAlgebra.Semisimple
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.CommonPower

/-! # Similarity test -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep
variable {k U V W : Type} [Field k]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]
  {A : End k U} {B : End k V} {C : End k W}

def Similar (A : End k U) (B : End k V) : Prop :=
  ∃ e : U ≃ₗ[k] V, ∀ x, e (A x) = B (e x)

theorem Similar.trans : Similar A B → Similar B C → Similar A C
  | ⟨e,h⟩, ⟨f,k⟩ => ⟨e.trans f, by simp [h, k]⟩

theorem Similar.symm : Similar A B → Similar B A
  | ⟨e,h⟩ => ⟨e.symm, fun x => e.injective <| by simp [h]⟩

variable {G : Type*} [Group G] {a b : G} {X Y : FRep k G}

theorem similar_iso (e : X.Iso Y) (a : G) : Similar (X.ρ a) (Y.ρ a) :=
  ⟨e.some.toLinearEquiv, e.some.comm a⟩

theorem Similar.ss : Similar A B → (A.IsSemisimple ↔ B.IsSemisimple)
  | ⟨e,h⟩ => e.isSemisimple_iff _ _ (LinearMap.ext h)

theorem Similar.trace : Similar A B → LinearMap.trace k U A = LinearMap.trace k V B
  | ⟨e,h⟩ => by
    have : e.conj A = B := LinearMap.ext fun y => by simp [h]
    rw [← this, LinearMap.trace_conj']

def Aligned (A : End k U) (B : End k V) : Prop :=
  Similar A B ∧ B.IsSemisimple

private theorem ss (X : FRep k G) (a : G) :
    End.IsSemisimple (X.ρ a) ↔ (X.comp (Subgroup.zpowers a).subtype).Semisimple := by
  let g : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers _⟩
  refine (semisimple_iff_cyclic (X.comp (Subgroup.zpowers a).subtype) g ?_).symm
  rintro ⟨y,n,rfl⟩
  exact ⟨n,(map_zpow _ g n).symm⟩

theorem aligned_of_simple (hs : X.Semisimple)
    (h : ∀ Y : FRep k G, Y.Embeds X → Y.Simple → Aligned (Y.ρ a) (Y.ρ b)) :
    Aligned (X.ρ a) (X.ρ b) := by
  let P (X : FRep k G) := (∀ Y : FRep k G, Y.Embeds X → Y.Simple → Aligned (Y.ρ a) (Y.ρ b)) →
    Aligned (X.ρ a) (X.ρ b)
  refine hs.induction (P := P) ?_ ?_ ?_ h
  · intro X X' e ih h
    obtain ⟨i,j⟩ := ih (fun Y f => h Y (f.trans e.embeds))
    exact ⟨(similar_iso e.symm _).trans (i.trans (similar_iso e _)), (similar_iso e _).ss.mp j⟩
  · exact fun _ => ⟨⟨.refl .., fun _ => Subsingleton.elim _ _⟩, (ss _ _).mpr semisimple_zero⟩
  · intro X Y hx _ ih h
    obtain ⟨⟨e,j⟩,p⟩ := h X ⟨X.inl Y, fun _ _ h => congrArg Prod.fst h⟩ hx
    obtain ⟨⟨f,k⟩,q⟩ := ih (fun Z g => h Z (g.trans ⟨X.inr Y, fun _ _ h => congrArg Prod.snd h⟩))
    refine ⟨⟨e.prodCongr f, fun x => Prod.ext (j x.1) (k x.2)⟩,(ss _ _).mpr ?_⟩
    exact ((ss _ _).mp p).prod ((ss _ _).mp q)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
