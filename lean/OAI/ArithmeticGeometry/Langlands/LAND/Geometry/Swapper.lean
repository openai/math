module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room

/-!
# Swap construction
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Equiv (Perm)

variable {E I J : Type}

private def flip {J : Type} (n : ℕ) : Perm ((Fin n ⊕ Fin n) ⊕ J) :=
  (Equiv.sumComm ..).sumCongr (.refl _)

theorem swapper [NormedAddCommGroup E] [Fintype I] (y : I → E) (a b : E) (n : ℕ)
    (h : n • (({a} : Multiset E) + {b}) ≤ hist y) :
    ∃ (σ : Perm I) (t : Profile E), energy t = 0 ∧
      profileOf y 1 σ = n • exchange a b + t ∧
      Function.Involutive σ ∧
      (∀ i, σ i ≠ i → y i = a ∧ y (σ i) = b ∨ y i = b ∧ y (σ i) = a) ∧
      (a ≠ b → Nat.card {i // σ i ≠ i ∧ y i = a} = n) := by
  obtain ⟨m,hm⟩ := exists_add_of_le h
  obtain ⟨J,_,z,rfl⟩ := histogram m
  let w : (Fin n ⊕ Fin n) ⊕ J → E := Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) z
  obtain ⟨d,hd⟩ := align (show hist w = hist y by
    rw [hm,hist_sum,hist_sum]
    simp [w,hist_const,← smul_add])
  let σ := d.symm.trans ((flip n).trans d)
  have hs : ∀ i, σ (d i) = d (flip n i) := by simp [σ]
  refine ⟨σ, hist (fun j => (z j,z j)), ?_, ?_, ?_, ?_, ?_⟩
  · exact energy_diagonal z _
  · rw [profileOf, ← hist_equiv d, hist_sum, hist_sum]
    simp [hs,hd,w,flip,hist_const,exchange,stroke,← smul_add]
  · intro i
    obtain ⟨((j|j)|j),rfl⟩ := d.surjective i <;> rw [hs,hs] <;> rfl
  · intro i
    obtain ⟨((j|j)|j),rfl⟩ := d.surjective i
    · simp [hs,hd,w,flip]
    · simp [hs,hd,w,flip]
    · simp [hs,flip]
  · intro ne
    let f (i : Fin n) : {i // σ i ≠ i ∧ y i = a} :=
      ⟨d (.inl (.inl i)), by simp [hs,hd,w,flip]⟩
    have inj : Function.Injective f := fun i j h => by simpa [f] using h
    have surj : Function.Surjective f := by
      rintro ⟨i,hi⟩
      obtain ⟨((j|j)|j),rfl⟩ := d.surjective i
      · exact ⟨j,rfl⟩
      · simp [hd,w,ne.symm] at hi
      · simp [hs,flip] at hi
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)]
    simp

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
