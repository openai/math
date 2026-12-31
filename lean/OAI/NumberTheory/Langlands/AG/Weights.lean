module

public import OAI.NumberTheory.Langlands.AG.Homogeneous

/-!
# Homogeneity via Vandermonde and leading projections
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


variable {ι : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Vandermonde in arbitrary ℚ-space. -/
lemma vanishing_weights (w : ι → ℚ) (hw : Function.Injective w) (v : ι → M)
    (s : Finset ι) (h : ∀ n : ℕ, ∑ i ∈ s, w i ^ n • v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i s hi ih =>
    have g := ih (fun j => (w j - w i) • v j) (fun n => by
      have z : ∑ j ∈ insert i s, w j ^ n • (w j - w i) • v j = 0 := by
        calc
          _ = ∑ j ∈ insert i s, (w j ^ (n+1) • v j - w i • w j ^ n • v j) :=
            Finset.sum_congr rfl fun j _ => by
              rw [pow_succ, mul_smul, sub_smul, smul_sub, smul_comm _ (w i)]
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h, h, smul_zero, sub_zero]
      simpa [Finset.sum_insert hi] using z)
    have vs (j) (hj : j ∈ s) : v j = 0 := by
      have hz : w j - w i ≠ 0 := sub_ne_zero.mpr (hw.ne (fun e => hi (e ▸ hj)))
      rw [← one_smul ℚ (v j), ← inv_mul_cancel₀ hz,mul_smul,g j hj,smul_zero]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa only [pow_zero,one_smul,Finset.sum_insert hi,Finset.sum_eq_zero vs,add_zero] using h 0
    · exact vs j hj

lemma vanishing_weights' (w : ι → ℚ) (hw : Function.Injective w) (v : ι → M)
    (h : ∀ n : ℕ, ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ i ∈ t, w i ^ n • v i = 0)
    (i : ι) : v i = 0 := by
  classical
  obtain ⟨s,hs⟩ := h 0
  simp only [pow_zero, one_smul] at hs
  have hoff (j : ι) (hj : j ∉ s) : v j = 0 := by
    have e := hs _ (Finset.subset_insert j s)
    rwa [Finset.sum_insert hj, hs _ (by rfl), add_zero] at e
  by_cases hi : i ∈ s
  · refine vanishing_weights w hw v s (fun n => ?_) i hi
    obtain ⟨t,ht⟩ := h n
    rw [← ht (s ∪ t) Finset.subset_union_right]
    exact Finset.sum_subset Finset.subset_union_left (fun j _ hj => by rw [hoff j hj, smul_zero])
  · exact hoff _ hi

variable {C : Type 1} [Category.{1} C] [BM C]
variable {X Y Z L : C} {f : Y ⟶ X} {g : L ⟶ Z}

namespace Raw

/-- A filtered raw operation. -/
def Filtered (α : Raw f) (d : ℤ) : Prop :=
  ∀ ⦃T U : C⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u), FiltMap (grade T) (grade U) d (α.act s)

variable [GradeLaw C]
variable {α : Raw f} {β : Raw g}
open GradeLaw

lemma Commutes.leading (h : α.Commutes β) (hf : BRep f)
    {d e : ℤ} (ha : α.Filtered d) (hb : β.Filtered e) :
    (α.part d).Commutes (β.part e) := by
  intro T U V W _ _ _ u v p i j q a b s t r x
  have := hf (r.paste_horiz s)
  have l := r.paste_horiz s
  have m := r.flip.paste_horiz t
  have E : (α.act l).comp (β.act t) = (β.act m).comp (α.act s) :=
    LinearMap.ext (h s t r)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    part_act, part_act, part_act, part_act,
    (ha l).leading_comp (hb t) (split T) (split V) (split W),
    (hb m).leading_comp (ha s) (split T) (split U) (split W),
    E, add_comm e d]

lemma part_commutes (w : ℤ → ℚ) (hw : Function.Injective w) (P : Raw f → Prop)
    (ha : P α) (hf : BRep f)
    (hs : ∀ a, P a → ∃ a', P a' ∧ ∀ i, a'.part i = w i • a.part i)
    (hc : ∀ a, P a → a.Commutes β) (d : ℤ) :
    (α.part d).Commutes β := by
  have exists_scaled (n : ℕ) : ∃ a, P a ∧ ∀ i, a.part i = w i ^ n • α.part i := by
    induction n with
    | zero => exact ⟨_,ha, by simp⟩
    | succ n ih =>
      obtain ⟨a,pa,h⟩ := ih
      obtain ⟨a',pa',h'⟩ := hs _ pa
      exact ⟨_,pa',fun i => by rw [h',h,← mul_smul, pow_succ']⟩
  intro T U V W _ _ _ u v p i j q a b s t r x
  have := hf (r.paste_horiz s)
  have l := r.paste_horiz s
  have m := r.flip.paste_horiz t
  refine sub_eq_zero.mp (vanishing_weights' w hw
    (fun i => (α.part i).act l (β.act t x) - β.act m ((α.part i).act s x)) (fun n => ?_) d)
  obtain ⟨a',pa',sc⟩ := exists_scaled n
  obtain ⟨A,hA⟩ := (split V).finite_sum_part (split W) (a'.act l) (β.act t x)
  obtain ⟨B,hB⟩ := (split T).finite_sum_part (split U) (a'.act s) x
  refine ⟨A ∪ B,fun D e => ?_⟩
  rw [← sub_eq_zero.mpr (hc a' pa' s t r x),
    ← hA D (Finset.subset_union_left.trans e),
    ← hB D (Finset.subset_union_right.trans e), map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [← part_act, ← part_act, sc, smul_sub, ← map_smul (β.act m)]; rfl)

end Raw

variable (C) in
/-- Filtered bivariant inputs. For a degree-`none` input we will keep all components.
For a degree-`some d` input we will keep only its leading component in degree d. -/
structure FilteredInputs where
  w : ℤ → ℚ
  hw : Function.Injective w
  ok {X Y : C} {f : Y ⟶ X} : Raw f → Option ℤ → Prop
  valid {X Y : C} {f : Y ⟶ X} {a : Raw f} {i} : ok a i → BRep f ∧ a.Natural
  comm {X Y Z L : C} {f : Y ⟶ X} {g : L ⟶ Z} {a : Raw f} {b : Raw g} {i j} :
    ok a i → ok b j → a.Commutes b
  filt {X Y : C} {f : Y ⟶ X} {a : Raw f} {i} : ok a (some i) → a.Filtered i
  scale {X Y : C} {f : Y ⟶ X} {a : Raw f} :
    ok a none → ∃ b, ok b none ∧ ∀ i, b.part i = w i • a.part i

namespace FilteredInputs
variable (s : FilteredInputs C) [GradeLaw C] {a : Raw f} {b : Raw g}

lemma comm1 {j} (ha : s.ok a none) (hb : s.ok b j) (i) : (a.part i).Commutes b :=
  Raw.part_commutes s.w s.hw _ ha (s.valid ha).1
    (fun _ => s.scale) (fun _ h => s.comm h hb) i

lemma comm2 {j} (ha : s.ok a none) (hb : s.ok b j) (i k) :
    (a.part i).Commutes (b.part k) :=
  ((s.comm1 ha hb i).symm.part (s.valid hb).1 (a.part_homogeneous (s.valid ha).1 i) k).symm

lemma comm3 (i j) (ha : s.ok a none ∨ s.ok a (some i)) (hb : s.ok b none ∨ s.ok b (some j)) :
    (a.part i).Commutes (b.part j) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact s.comm2 ha hb _ _
  · exact s.comm2 ha hb _ _
  · exact (s.comm2 hb ha _ _).symm
  · exact (s.comm ha hb).leading (s.valid ha).1 (s.filt ha) (s.filt hb)

lemma exists_biv [BMLaws C] :
    ∃ _ : Biv C, HomogeneousSeeds C ∧
      (∀ {X Y : C} {f : Y ⟶ X} {a : Raw f}, s.ok a none → a.Valid) ∧
      (∀ {X Y : C} {f : Y ⟶ X} {a : Raw f} {i}, s.ok a (some i) → (a.part i).Valid) := by
  let : Biv C := {
    laws := inferInstance
    seed := fun a => ∃ b i, (s.ok b none ∨ s.ok b (some i)) ∧ a = b.part i
  }
  have r {X Y : C} {f : Y ⟶ X} (b : Raw f) (i) (h : s.ok b none ∨ s.ok b (some i)) :
      BRep f ∧ b.Natural := h.elim (fun h => s.valid h) (fun h => s.valid h)
  have v {X Y : C} {f : Y ⟶ X} (b : Raw f) (i) (h : s.ok b none ∨ s.ok b (some i)) :
      (b.part i).Valid := by
    obtain ⟨rb,nb⟩ := r b i h
    refine Raw.Valid.of_seed rb (nb.part rb _) ⟨b,i,h,rfl⟩ ?_
    rintro _ _ _ _ _ _ ⟨a,j,ha,rfl⟩
    exact s.comm3 i j h ha
  refine ⟨inferInstance,⟨?_⟩,?_,fun h => v _ _ (.inr h)⟩
  · rintro _ _ _ _ ⟨b,i,h,rfl⟩
    exact ⟨i,b.part_homogeneous (r b i h).1 i⟩
  · intro _ _ _ _ h
    exact Raw.valid_of_parts (s.valid h).1 (s.valid h).2 (fun _ => v _ _ (.inl h))

end FilteredInputs
end OAI.NumberTheory.Langlands.AG
