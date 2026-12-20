module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

namespace FiniteEnum

section
variable {A : Type*} (s : Finset A)

abbrev Seq := Fin s.card
def equiv : Seq s ≃ s := s.equivFin.symm
def emb : Seq s ↪ A := ⟨fun i => equiv s i,Subtype.val_injective.comp (equiv s).injective⟩

theorem emb_mem (i) : emb s i ∈ s := (equiv s i).2
theorem hits {a} (h : a ∈ s) : ∃ i, emb s i = a :=
  ⟨(equiv s).symm ⟨a,h⟩, by simp [emb]⟩
end

variable {I : Obj} (s : HFinset I)

@[internal] def idx : Obj.{0} := ★(Seq s)
@[internal] def atIdx : idx s ⟶ᵢ I := ★(fun i => emb s i)

instance : HFinite (idx s) := by standardize; infer_instance
instance (G : Scale) [G.Light s] : G.Small (idx s) := by
  have e : hcard (idx s) = HFinset.card s := by standardize; simp [Seq]
  exact ⟨inferInstance, e.symm ▸ G.light_mod s⟩

theorem inj : Function.Injective (atIdx s) := by
  intro i j; standardize; exact fun h => (emb s).injective h

theorem mem (i) : atIdx s i ∈ s := by standardize; exact emb_mem ..

theorem cover {a} (h : a ∈ s) : ∃ i, atIdx s i = a := by standardize with h; exact hits s h
