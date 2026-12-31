module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Amp

/-! # Finite and separating families -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

namespace Amp

variable {R : Type} [Ring R] (F : Amp R)
  {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem detect {ι : Type*} {X : ι → Type} [∀ i, AddCommGroup (X i)] (p : ∀ i, A →+ X i)
    (sep : ∀ a, (∀ i, p i a = 0) → a = 0)
    {x y : F.obj A} (h : ∀ i, F.map (p i) x = F.map (p i) y) : x = y :=
  sub_eq_zero.mp (F.separate p sep _ (fun i => by rw [map_sub, h, sub_self]))

theorem separate_two (p : A →+ B) (q : A →+ C)
    (sep : ∀ a, p a = 0 → q a = 0 → a = 0)
    {x : F.obj A} (h : F.map p x = 0) (k : F.map q x = 0) : x = 0 := by
  obtain ⟨T,_,_,i,t,rfl,ht⟩ := F.tag x
  rw [← F.comp] at h k
  have : i = 0 := AddMonoidHom.ext (fun a =>
    sep _ (DFunLike.congr_fun (ht _ h) a) (DFunLike.congr_fun (ht _ k) a))
  simp [this]

theorem pi_lift {ι : Type} [Finite ι] {X : ι → Type} [∀ i, AddCommGroup (X i)]
    (x : ∀ i, F.obj (X i)) :
    ∃ y, ∀ i, F.map (Pi.evalAddMonoidHom X i) y = x i := by
  classical
  cases nonempty_fintype ι
  open AddMonoidHom in
    refine ⟨∑ i, F.map (single X i) (x i), fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have : (Pi.evalAddMonoidHom X i).comp (AddMonoidHom.single X i) = .id _ :=
      AddMonoidHom.ext fun x => Pi.single_eq_same i x
    rw [← F.comp, this, F.id]
  · intro j _ h
    have : (Pi.evalAddMonoidHom X i).comp (AddMonoidHom.single X j) = 0 :=
      AddMonoidHom.ext fun _ => Pi.single_eq_of_ne h.symm _
    rw [← F.comp,this,F.zero,LinearMap.zero_apply]

theorem tag_many {ι : Type*} (x : ι → F.obj A) (h : (Set.range x).Finite) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (j : ι → T →+ A) (t : F.obj T),
      F.Universal t ∧ ∀ i, F.map (j i) t = x i := by
  have := h.fintype
  obtain ⟨y,e⟩ := F.pi_lift (X := fun _ => A) (fun i : Set.range x => i.val)
  obtain ⟨T,_,_,j,t,rfl,ht⟩ := F.tag y
  refine ⟨T,_,inferInstance,fun i => (Pi.evalAddMonoidHom _ (Set.rangeFactorization x i)).comp j,
    t,ht,fun i => ?_⟩
  rw [F.comp,e]; rfl

end Amp
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
