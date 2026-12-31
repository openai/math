module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Drift

/-!
# Rolls of actors (finite families freely forgetting their indices)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open Multiset

variable {I J X Y : Type*}

noncomputable def roll [Finite I] (f : I → X) : Multiset X :=
  letI := Fintype.ofFinite I
  Finset.univ.val.map f

lemma roll_eq [Fintype I] (f : I → X) : roll f = Finset.univ.val.map f := by
  dsimp [roll]
  congr
  exact Subsingleton.elim ..

variable [Finite I] [Finite J] (f : I → X)

lemma map_roll (g : X → Y) : (roll f).map g = roll (fun i => g (f i)) := by
  simp [roll]

@[simp] lemma mem_roll (x : X) : x ∈ roll f ↔ ∃ i, f i = x := by
  let := Fintype.ofFinite I
  simp [roll_eq]

lemma on_roll (i) : f i ∈ roll f := (mem_roll ..).mpr ⟨i,rfl⟩

@[simp] lemma card_roll : (roll f).card = Nat.card I := by
  let := Fintype.ofFinite I
  simp [roll_eq,Nat.card_eq_fintype_card]

lemma sum_roll [AddCommMonoid X] : (roll f).sum = ∑ᶠ i, f i := by
  let := Fintype.ofFinite I
  rw [roll_eq,finsum_eq_sum_of_fintype]
  rfl

lemma roll_singletons : (∑ᶠ i, ({f i} : Multiset X)) = roll f := by
  rw [← sum_roll, ← map_roll]
  generalize roll f = s
  induction s using Multiset.induction_on <;> simp_all


lemma roll_sigma {K : I → Type*} [∀ i, Finite (K i)] (g : Sigma K → X) :
    roll g = ∑ᶠ i, roll (fun k => g ⟨i,k⟩) := by
  let := Fintype.ofFinite I
  let : ∀ i, Fintype (K i) := fun _ => Fintype.ofFinite _
  simp_rw [← roll_singletons,finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

lemma roll_sum (g : I ⊕ J → X) :
    roll g = roll (fun i => g (.inl i)) + roll (fun j => g (.inr j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp_rw [← roll_singletons,finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

lemma roll_prod (g : I × J → X) :
    roll g = ∑ᶠ i, roll (fun j => g (i,j)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp_rw [← roll_singletons,finsum_eq_sum_of_fintype]
  exact Fintype.sum_prod_type _

lemma roll_equiv (e : I ≃ J) (g : J → X) (h : ∀ i, f i = g (e i)) :
    roll f = roll g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp_rw [← roll_singletons,finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ (by simp [h])


lemma roll_pick (g : Y → X) {s : Multiset Y} {t}
    (h : s.map g = roll f + t) :
    ∃ (l : I → Y), ∃ u, s = roll l + u ∧ (∀ i, g (l i) = f i) ∧ u.map g = t := by
  classical
  let := Fintype.ofFinite I
  have h0 (i : I) : Nonempty Y := by
    have k : f i ∈ s.map g := h.symm ▸ mem_add.mpr (.inl (on_roll f i))
    exact ⟨(mem_map.mp k).choose⟩
  rw [roll_eq] at h
  simp only [roll_eq]
  suffices ∀ (w : Finset I) (s : Multiset Y), s.map g = w.val.map f + t →
      ∃ (l : I → Y), ∃ u, s = w.val.map l + u ∧ (∀ i ∈ w, g (l i) = f i) ∧ u.map g = t by
    simpa using this _ _ h
  intro w
  induction w using Finset.induction_on with
  | empty =>
    intro s e
    exact ⟨fun i => (h0 i).some,s,by simpa using e⟩
  | insert i w hi ih =>
    intro s e
    rw [← Finset.cons_eq_insert _ _ hi, Finset.cons_val] at e ⊢
    rw [map_cons,cons_add] at e
    obtain ⟨y,my,hy,k⟩ := (map_eq_cons ..).mpr e
    obtain ⟨l,u,es,a,b⟩ := ih _ k
    refine ⟨Function.update l i y,u,?_,?_,b⟩
    · rw [map_cons,cons_add,Function.update_self]
      refine (cons_erase my).symm.trans ?_
      rw [es,map_congr rfl (g := Function.update l i y) (fun j hj =>
        (Function.update_of_ne (ne_of_mem_of_not_mem (s := w) hj hi) _ _).symm)]
    · intro j hj; rcases Finset.mem_cons.mp hj with rfl | hj
      · simpa
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact a j hj


lemma roll_void [IsEmpty I] : roll f = 0 := by
  let := Fintype.ofFinite I
  simp [← roll_singletons,finsum_eq_sum_of_fintype]

lemma roll_single [Unique I] : roll f = {f default} := by
  simp [← roll_singletons,finsum_eq_sum_of_fintype]

lemma roll_option (g : Option I → X) :
    roll g = g none ::ₘ roll (fun i => g (some i)) := by
  let := Fintype.ofFinite I
  simp_rw [← roll_singletons,finsum_eq_sum_of_fintype,Fintype.sum_option]
  simp

lemma exists_roll (s : Multiset X) :
    ∃ (I : Type) (_ : Fintype I) (f : I → X), roll f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨Empty,inferInstance,Empty.elim,roll_void _⟩
  | cons x s ih =>
    obtain ⟨J,_,g,rfl⟩ := ih
    exact ⟨Option J,inferInstance,(fun j => j.elim x g),roll_option _⟩

variable {L : Type} (d : I → Step L)

lemma Drift.cast_roll : Drift.cast (roll d) = roll (fun i => (d i).1) := map_roll ..

lemma Drift.slope_roll : Drift.slope (roll d) = ∑ᶠ i, (d i).2 * (d i).1.e := by
  rw [Drift.slope,map_roll,sum_roll]

variable [VerticalSystem] {V : Venue} [Finite L] {A : Stack V L} {R U : Cast L}

lemma Ready.pin_of_mem (h : Ready A R) {a} (ha : a ∈ R) : Pin A a.b a.x := by
  obtain ⟨_,rfl⟩ := exists_cons_of_mem ha
  exact h.pin


lemma Ready.right (h : Ready A (R + U)) : Ready A U := by
  induction R using Multiset.induction_on with
  | empty => simpa using h
  | cons _ _ ih => rw [cons_add] at h; exact ih h.retire

lemma Ready.left (h : Ready A (R + U)) : Ready A R :=
  Ready.right ((add_comm R U) ▸ h : Ready A (U + R))

lemma Ready.combine {b : Post} {x : I → Code L} {e : I → ℝ}
    (h : Ready A (roll (fun i => (⟨b,x i,e i⟩ : Actor L)) + R)) :
    Ready A (⟨b,⨆ i, x i,∑ᶠ i, e i⟩ ::ₘ R) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ (s : Finset I) (U : Cast L),
      Ready A (s.val.map (fun i => (⟨b,x i,e i⟩ : Actor L)) + U) →
      Ready A (⟨b,s.sup x,∑ i ∈ s, e i⟩ ::ₘ U) by
    rw [roll_eq] at h
    simpa [Finset.sup_eq_iSup,finsum_eq_sum_of_fintype] using this _ _ h
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using fun _ h => Ready.add_bot h b
  | insert i s hi ih =>
    intro U k
    rw [← Finset.cons_eq_insert _ _ hi,Finset.cons_val,map_cons,cons_add,← add_cons] at k
    have w := ih _ k
    rw [cons_swap] at w
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact w.merge


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
