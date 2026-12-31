module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Bundle

/-!
# Composition and whiskering on lifted matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

omit [Wires.ExtensionKit] in
private lemma sum₂ {D E : Type} [AddCommGroup D] [AddCommGroup E]
    {r : D → E → Prop} (z : r 0 0)
    (ad : ∀ {d e d' e'}, r d e → r d' e' → r (d + d') (e + e'))
    {ι : Type} (s : Finset ι) {f : ι → D} {g : ι → E}
    (h : ∀ i, r (f i) (g i)) : r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ad (h i) ih

variable {q w} {a b c : q.PP} {u u' : q.EMat w a b} {v v' : q.EMat w b c}

lemma NearM.seq (p : q.NearM w u u') (r : q.NearM w v v') :
    q.NearM w (u.seq v) (u'.seq v') := by
  intro j k
  rw [Mat.seq_at, Mat.seq_at]
  apply sum₂ ((q.veil w).refl _) Graded.Veil.Near.add
  intro i
  exact (p j i).thenTo (r i k) _

lemma LiftDM.seq {f : q.DMat a b} {g : q.DMat b c}
    (p : q.LiftDM w f u) (r : q.LiftDM w g v) :
    q.LiftDM w (f.seq g) (u.seq v) := by
  intro j k
  rw [Mat.seq_at, Mat.seq_at]
  apply sum₂ (q.liftD_zero ..) LiftD.add
  intro i
  exact (p j i).thenTo (r i k) _

omit [Wires.ExtensionKit] in
private lemma sum₃ {I : Type} {D : I → Type} {E : Type}
    [∀ i, AddCommGroup (D i)] [AddCommGroup E]
    {r : (∀ i, D i) → E → Prop} (z : r (fun _ => 0) 0)
    (ad : ∀ {d e d' e'}, r d e → r d' e' → r (fun i => d i + d' i) (e + e'))
    {ι : Type} (s : Finset ι) {f : ∀ i, ι → D i} {g : ι → E}
    (h : ∀ j, r (fun i => f i j) (g j)) :
    r (fun i => ∑ j ∈ s, f i j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact ad (h j) ih

lemma LiftAM.seq {f : q.AMat a b} {g : q.AMat b c}
    (p : q.LiftAM w f u) (r : q.LiftAM w g v) :
    q.LiftAM w (fun i => (f i).seq (g i)) (u.seq v) := by
  intro j k
  simp only [Mat.seq_at]
  refine sum₃ (q.liftA_zero ..) LiftA.add (Finset.univ (α := b.idx)) ?_
  intro i
  exact (p j i).thenTo (r i k) _

private lemma shift {X Y : q.N} {g h : PIT.Grade} {f f' : q.ECar w g X Y}
    (p : q.Near w f f') (e : g = h) :
    q.Near w (f.regrade e) (f'.regrade e) := by
  subst h; exact p

lemma NearM.wl (p : q.NearM w u u') (z : q.PP) :
    q.NearM w (a := z.mul a) (b := z.mul b)
      (u.wl (q.pE z)) (u'.wl (q.pE z)) := by
  rintro ⟨i,j⟩ ⟨i',k⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wl, onlyAt, dite_true]
    exact shift ((p j k).left (q.endpt (z.term i).aux)) _
  · simp only [Mat.at, Mat.wl, onlyAt, dite_eq_right h]
    exact (q.veil w).refl _

lemma LiftDM.wl {f : q.DMat a b} (p : q.LiftDM w f u) (z : q.PP) :
    q.LiftDM w (a := z.mul a) (b := z.mul b)
      (f.wl z) (u.wl (q.pE z)) := by
  rintro ⟨i,j⟩ ⟨i',k⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wl, onlyAt, dite_true]
    exact ((p j k).whiskL (z.term i).aux).regrade
      (add_sub_add_left_eq_sub _ _ (z.term i).g).symm
  · simp only [Mat.at, Mat.wl, onlyAt, dite_eq_right h]
    exact q.liftD_zero ..

lemma LiftAM.wl {f : q.AMat a b} (p : q.LiftAM w f u) (z : q.PP) :
    q.LiftAM w (a := z.mul a) (b := z.mul b)
      (fun i => (f i).wl (q.pA z i)) (u.wl (q.pE z)) := by
  rintro ⟨i,j⟩ ⟨i',k⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wl, onlyAt, dite_true]
    exact ((p j k).whiskL (z.term i).aux).regrade
      (add_sub_add_left_eq_sub _ _ (z.term i).g).symm
  · simp only [Mat.at, Mat.wl, onlyAt, dite_eq_right h]
    exact q.liftA_zero ..

lemma NearM.wr (p : q.NearM w u u') (z : q.PP) :
    q.NearM w (a := a.mul z) (b := b.mul z)
      (u.wr (q.pE z)) (u'.wr (q.pE z)) := by
  rintro ⟨j,i⟩ ⟨k,i'⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wr, onlyAt, dite_true]
    exact shift ((p j k).right (q.endpt (z.term i).aux)) _
  · simp only [Mat.at, Mat.wr, onlyAt, dite_eq_right h]
    exact (q.veil w).refl _

lemma LiftDM.wr {f : q.DMat a b} (p : q.LiftDM w f u) (z : q.PP) :
    q.LiftDM w (a := a.mul z) (b := b.mul z)
      (f.wr z) (u.wr (q.pE z)) := by
  rintro ⟨j,i⟩ ⟨k,i'⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wr, onlyAt, dite_true]
    exact ((p j k).whiskR (z.term i).aux).regrade
      (add_sub_add_right_eq_sub _ _ (z.term i).g).symm
  · simp only [Mat.at, Mat.wr, onlyAt, dite_eq_right h]
    exact q.liftD_zero ..

lemma LiftAM.wr {f : q.AMat a b} (p : q.LiftAM w f u) (z : q.PP) :
    q.LiftAM w (a := a.mul z) (b := b.mul z)
      (fun i => (f i).wr (q.pA z i)) (u.wr (q.pE z)) := by
  rintro ⟨j,i⟩ ⟨k,i'⟩
  by_cases h : i = i'
  · subst i'
    simp only [Mat.at, Mat.wr, onlyAt, dite_true]
    exact ((p j k).whiskR (z.term i).aux).regrade
      (add_sub_add_right_eq_sub _ _ (z.term i).g).symm
  · simp only [Mat.at, Mat.wr, onlyAt, dite_eq_right h]
    exact q.liftA_zero ..

variable (q w)

lemma liftDM_id (a : q.PP) :
    q.LiftDM w (a := a) (b := a)
      (Mat.id _ _ _) (Mat.id _ _ _) := by
  intro j k
  by_cases h : j = k
  · subst k
    simp only [Mat.id_same]
    exact (q.liftD_pure w (q.seesD_id w (a.term j).aux)).regrade
      (sub_self (a.term j).g).symm
  · simp only [Mat.id, Mat.rows, Mat.at, onlyAt, dite_eq_right h]
    exact q.liftD_zero ..

lemma liftAM_id (a : q.PP) :
    q.LiftAM w (a := a) (b := a)
      (fun _ => Mat.id _ _ _) (Mat.id _ _ _) := by
  intro j k
  by_cases h : j = k
  · subst k
    simp only [Mat.id_same]
    exact (q.liftA_pure w (q.seesA_id w (a.term j).aux)).regrade
      (sub_self (a.term j).g).symm
  · simp only [Mat.id, Mat.rows, Mat.at, onlyAt, dite_eq_right h]
    exact q.liftA_zero ..

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
