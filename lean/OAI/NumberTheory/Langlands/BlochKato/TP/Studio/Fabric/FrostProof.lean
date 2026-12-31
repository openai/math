module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill.Mend
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Proof of polishing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Chill DC

variable {E : Point}

private lemma calm_shift {A B C : DC E.R} {f : A ⟶d B} {g : B ⟶d C}
    (s : Short f g) (a : Calm A) (b : Calm B) : Calm C :=
  ⟨fun i hi => s.van_right i (b.1 i hi) (a.1 _ (by omega)),
    a.2.cokernel b.2 (s.exact_H _) (fun z =>
      (s.exact_H_δ 0 1 rfl z).mp ((a.1 _ (by decide)).elim _ _))⟩


variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {t : Bed P S B} {F : Fabric E.R (Twist P S)}

private lemma late_calm (al : F.Alit t) (ice : ∀ d, t.Wide d → Ice E (F.W d))
    {K : Set D} (hK : K.Finite) (hr : F.Reg K) (d : D) :
    ∃ v : ℕ →₀ B, 0 ≤ v ∧ ∀ e : D, e.2 = d.2 →
      (∀ i, t.w d i + v i ≤ t.w e i) → Calm (F.slot K e) := by
  induction K, hK using Set.Finite.induction_on generalizing d with
  | empty =>
    obtain ⟨v,hv,w⟩ := al.ok.hot_after d
    refine ⟨v,hv,fun e ee he => ?_⟩
    have we := w e ee he
    have q := Hom.quasi_of_bijective _ (F.rf_empty_bij e)
    refine ⟨q.atMost_iff.mp (al.wide we),?_⟩
    exact (ice_equiv (((F.Wcycles e).trans
      (LinearEquiv.ofBijective _ (al.pos.w e).bij)).trans (q.equiv _))).mp (ice e we)
  | @insert a K ha _ ih =>
    have h := hr.subset (Set.subset_insert ..)
    obtain ⟨v,hv,f⟩ := ih h d
    obtain ⟨w,_,g⟩ := ih h (d-a)
    refine ⟨v ⊔ w,hv.trans le_sup_left,fun e ee he =>
      calm_shift ((hr.monic ha).short e) (g _ (by simp [ee]) ?_) (f e ee ?_)⟩
    · intro i
      rw [t.w_sub,t.w_sub,sub_add_eq_add_sub,sub_le_sub_iff_right]
      exact (add_le_add le_rfl ((le_sup_right (a := v) (b := w)) i)).trans (he i)
    · exact fun i => (add_le_add le_rfl ((le_sup_left (a := v) (b := w)) i)).trans (he i)

private lemma chilled (al : F.Alit t) (ice : ∀ d, t.Wide d → Ice E (F.W d))
    {K : Set D} (hK : K.Finite) (hr : F.Reg K) (d : D) :
    (F.slot K d).Polished := by
  obtain ⟨v,hv,h⟩ := late_calm al ice hK hr d
  let X : Film E.R D := ⟨F.slot K,F.up K,F.up_self K,F.up_up K⟩
  exact reach al.ok X (fun i _ _ _ _ e => (al.covered i e).square hK hr) d v hv
    (fun e he we => ⟨al.pos.slot K e,h e he we⟩)

private lemma polished_of_alit (al : F.Alit t) (ice : ∀ d, t.Wide d → Ice E (F.W d)) :
    F.Polished := by
  have w d := (polished_quasi (Hom.quasi_of_bijective _ (F.rf_empty_bij d))).mpr
    (chilled al ice Set.finite_empty (fun _ h => h.elim) d)
  have i d : Ice E (F.W d) :=
    ((polished_iff _).mp (w d)).1 0 |>.of_equiv
      ((F.Wcycles d).trans (LinearEquiv.ofBijective _ (al.pos.w d).bij))
  exact ⟨w,fun d => (i d).1,fun d => (i d).2,chilled al ice⟩

theorem frostTheorem : FrostTheorem := polished_of_alit

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
