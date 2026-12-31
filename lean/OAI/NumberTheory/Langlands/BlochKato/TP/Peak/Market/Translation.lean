module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Slide

/-! Spare variable and translation comparison. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

namespace Market

def shift : Mono R →+ Mono (Option R) := Finsupp.mapDomain.addMonoidHom some

def move : Signal A R →+* Signal A (Option R) :=
  AddMonoidAlgebra.mapDomainRingHom A shift

theorem shift_inj : Function.Injective (shift (R := R)) :=
  Finsupp.mapDomain_injective (Option.some_injective R)

theorem coeff_move (f : Signal A R) (k) : (move f).coeff (shift k) = f.coeff k :=
  Finsupp.mapDomain_apply_of_injective shift_inj f.coeff k

theorem coeff_out (f : Signal A R) {l} (h : l ∉ Set.range shift) :
    (move f).coeff l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ h

theorem avoid_move (f : Signal A R) : Avoid none (move f) := by
  intro k ne
  have : k ∈ Set.range shift := by_contra fun h => ne (coeff_out f h)
  obtain ⟨l,rfl⟩ := this
  exact Finsupp.mapDomain_of_notMem_range (f := some) l none (by simp)

def carry (t : Entry ι A R) : Entry ι A (Option R) := (move t.1,t.2)

variable {S : Scene ι A R}

theorem legal_carry (h : Legal S) : Legal (carry '' S) where
  positive := by
    rintro _ ⟨t,ht,rfl⟩
    change (move t.1).coeff 0 = 0
    rw [← map_zero (shift (R := R)),coeff_move,h.positive _ ht]
  commute := by
    rintro _ ⟨_,ht,rfl⟩ _ ⟨_,hu,rfl⟩
    exact (h.commute _ ht _ hu).map move

variable [Algebra ℚ A] (w : Market ι A Ω)

theorem carry_pair (hs : S.Finite) :
    ∃ I, ∃ F : Table Ω I, ∃ u, w.Chart S F u ∧ w.Chart (carry '' S) F (fun i => move (u i)) := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨_,_,_,w.blank,?_⟩
    simp only [Set.image_empty,map_one]; exact w.blank
  | @insert t _ _ _ ih =>
    obtain ⟨_,_,_,c,c'⟩ := ih
    refine ⟨_,_,_,c.insert t,?_⟩
    simp only [Set.image_insert_eq,map_mul,map_pow]
    exact c'.insert (carry t)

theorem press_carry {Z} (hs : Zone.OK Z S) : w.P (carry '' S) = w.P S := by
  obtain ⟨_,F,u,c,c'⟩ := w.carry_pair hs.fin
  rw [c.eq hs.legal,c'.eq (legal_carry hs.legal)]
  have score (i) (k : Mono R) :
      (F.prod w.row).s (i,shift k) = (F.prod w.row).s (i,k) := by
    have d : Finsupp.degree (shift k) = Finsupp.degree k := Finsupp.degree_mapDomain some k
    change F.s i + -w.rent * Finsupp.degree (shift k) = _
    rw [d]
    rfl
  apply le_antisymm
  · apply w.rates.gate (fun j => j.2 ∈ Set.range shift)
      (fun j => (j.1,Function.invFun shift j.2))
    · exact fun _ _ h => by rw [(Format.single_eqAt ..).mp h.2 rfl]
    · exact fun _ _ _ h => ⟨h.1, (Format.single_eqAt ..).mpr
        (fun e => congrArg (Function.invFun shift) ((Format.single_eqAt ..).mp h.2 e))⟩
    · rintro ⟨i,l⟩ ⟨k,(rfl : shift _ = l)⟩
      dsimp only
      rw [Function.leftInverse_invFun shift_inj k]
      exact ⟨score i k,coeff_move _ k⟩
    · exact fun _ h => coeff_out _ h
  · exact w.rates.copy (fun j => (j.1,shift j.2)) (fun _ _ _ h =>
      ⟨h.1, (Format.single_eqAt ..).mpr (fun e =>
        congrArg shift ((Format.single_eqAt ..).mp h.2 e))⟩)
      (fun _ => (score ..).ge) (fun _ => (coeff_move ..).symm)

public theorem translate {Z} (hs : Zone.OK Z S) {f} (hf : Z.good f) (B : Book ι)
    (old : B.taps f ⊆ S) (d : Offer ι) :
    w.P (insert (f,d) S) + w.premium B ≤ w.P S + w.premium (B.cons d) := by
  have ht := hs.insert d hf
  rw [← w.press_carry hs, ← w.press_carry ht, Set.image_insert_eq]
  obtain ⟨Z',h⟩ := Zone.exists_zone (legal_carry ht.legal) (ht.fin.image _)
  rw [Set.image_insert_eq] at h
  have hf' : Z'.good (move f) := h.mem (Set.mem_insert _ _)
  refine w.translate_fresh (h.subset (Set.subset_insert _ _)) hf' B ?_ ?_ (avoid_move f) d
  · rintro _ ⟨j,rfl⟩; exact ⟨_, old (B.mem f j), rfl⟩
  · rw [fresh_iff]; rintro _ ⟨t,-,rfl⟩; exact avoid_move _

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
