module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Fitting
import OAI.NumberTheory.BSD.RADCOM.C08.Split.FittingOp
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint

/-!
# Assembling Fitting labels
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Fitting
open Sheet Label

section

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] {X : C.Ob}
  {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]


private theorem run (char : ℚ →+* (1 : C.Ob).End)
    (d : X.End) (n : I ↪ ℕ) :
    ∃ P : Label X.End I,
      (∀ i, (d - ↑(n i)).arr.ker ≤ P.cut {i}) ∧
      ∀ {Y : C.Ob} (s : Slot X Y) (g : Y.End), Commute (s.op d) g →
        ∀ A, Commute (s.op (P.event A)) g := by
  classical
  let f (i : I) := d - ↑(n i)
  have c (i j) : Commute (f i) (f j) :=
    ((Commute.refl d).sub_right (Nat.cast_commute ..).symm).sub_left (Nat.cast_commute ..)
  obtain ⟨B, e⟩ := exists_bit (fun i => nilProj (f i)) (fun i => idem _)
    (fun i j _ => commute _ (commute _ (c j i)).symm)
  let dec (x : I → Bool) := Classical.epsilon (fun i => x i = true)
  refine ⟨B.map dec, ?_, ?_⟩
  · intro i
    let A (j : I) := if j = i then bit j else (bit j)ᶜ
    have hi (j : I) : (f i).arr.ker ≤ B.cut (A j) := by
      unfold A
      split
      · next h =>
          subst j
          rw [cut, proj, e, (isProj (f i)).im]
          exact ker_le_nil _
      · next h =>
          rw [← ker_proj _ (measurableSet_bit _), proj, e, ker]
          apply le_stable _ (c j i)

          let s : Slot (1 : C.Ob) X :=
            (Slot.ofEq (one_mul _)).comp (Slot.right _ X)
          have u : IsUnit ((n j : ℚ) - (n i : ℚ)) :=
            isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast n.injective.ne h))
          unfold f
          rw [sub_sub_sub_cancel_left]
          simpa only [map_sub, map_natCast] using (u.map char).map s.op
    have all (t : Finset I) : (f i).arr.ker ≤ B.cut (⋂ j ∈ t, A j) := by
      induction t using Finset.induction_on with
      | empty =>
        simpa using (f i).arr.ker_le_full
      | insert j _ _ ih =>
        rw [Finset.set_biInter_insert, cut_inter _ .of_discrete .of_discrete]
        exact le_inf (hi j) ih
    rw [cut_map _ (measurable_of_finite dec) (measurableSet_singleton _)]
    refine (all Finset.univ).trans (B.cut_mono .of_discrete ?_)
    intro x hx
    have h j : x ∈ A j := Set.mem_iInter₂.mp hx j (Finset.mem_univ _)
    change dec x = i
    by_contra hne
    have pos : x ∈ bit i := by simpa [A] using h i
    have neg := h (dec x)
    simp only [A, ite_eq_right hne] at neg
    exact neg (Classical.epsilon_spec (p := fun i => x i = true) ⟨i, pos⟩)
  · intro Y s g hg A
    obtain ⟨t, ht⟩ := B.event_map_mem dec A
    rw [← ht, ← Slot.event_lab]

    refine (s.lab B).event_induction gen_bit (Commute · g) ?_ (.zero_left _)
      (fun _ h => (Commute.one_left g).sub_left h)
      (fun _ _ h k => h.mul_left k) ?_ t
    · exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    · rintro _ ⟨i, rfl⟩
      rw [Slot.event_lab, e, natural]
      apply commute
      simp only [f, map_sub, map_natCast]
      exact hg.sub_left (Nat.cast_commute ..)

end

public theorem build : FittingTask where
  decode := by
    intros
    apply run
    assumption

end OAI.NumberTheory.BSD.RADCOM.Split.Fitting
