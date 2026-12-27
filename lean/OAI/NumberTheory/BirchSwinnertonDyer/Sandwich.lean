module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!
# Scaling: MapsTo/FM API and sandwich completeness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Subobject
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : C} {p : ℕ} {S S' : Subobject A} {T : Subobject B} {f : A ⟶ B}

open BSD.SharedCat.Adic in
lemma CategoryTheory.Subobject.MapsTo.scale (h : MapsTo f S T) (p : ℕ) (i : ℤ) :
    MapsTo f (scale p i S) (scale p i T) :=
  (push_scale_le ..).trans (scale_mono _ _ h)

namespace BSD.SharedCat.Adic

lemma mapsTo_scale_iff (h : Epi (p • 𝟙 A)) (g : TF p B) (i : ℤ) :
    MapsTo f (scale p i S) (scale p i T) ↔ MapsTo f S T := by
  constructor
  · intro H
    exact (H.scale p (-i)).mono (by simpa using scale_scale_ge h (-i) i S)
      (by simpa using g.scale_scale_le (-i) i T)
  · exact fun H => H.scale p i

lemma mapsTo_scale_nat (n : ℕ) :
    MapsTo f (scale p n S) T ↔ MapsTo (p ^ n • f) S T := by
  rw [scale_nat, ←MapsTo.comp_push, nsmul_comp, id_comp]

lemma mapsTo_scale_neg_nat (n : ℕ) :
    MapsTo f S (scale p (-n) T) ↔ MapsTo (p ^ n • f) S T := by
  rw [scale_neg_nat, ←MapsTo.comp_pull, comp_nsmul, comp_id]

open FM

private lemma ap_id_aux (n : ℕ) (x : El A) : ap (n • 𝟙 A) x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ap_add, ih, succ_nsmul, ap_id]

@[simp] lemma mem_scale_nat (n : ℕ) (x : El A) :
    x ∈ scale p n S ↔ ∃ y ∈ S, p ^ n • y = x := by
  simp [scale_nat, ap_id_aux]

@[simp] lemma mem_scale_neg_nat (n : ℕ) (x : El A) :
    x ∈ scale p (-n) S ↔ p ^ n • x ∈ S := by
  simp [scale_neg_nat, ap_id_aux]

lemma pown_mem_scale {i : ℤ} {x : El A} (h : x ∈ scale p i S) (n : ℕ) :
    p ^ n • x ∈ scale p (n + i) S :=
  mem_of_le (scale_nat_scale_le ..) ((mem_scale_nat _ _).mpr ⟨x,h,rfl⟩)

lemma of_pown_mem_scale {i : ℤ} {n : ℕ} (g : TF p A) {x : El A}
    (h : p ^ n • x ∈ scale p i S) : x ∈ scale p (-n + i) S :=
  mem_of_le (g.scale_scale_le ..) ((mem_scale_neg_nat _ _).mpr h)

section
variable [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
  [HasExactLimitsOfShape (Discrete ℕ) C]

lemma Complete.of_coker_sep (h : Complete p B) (f : A ⟶ B) [Mono f]
    (g : Separated p (cokernel f)) : Complete p A := by
  have z : h.desc f ≫ cokernel.π f = 0 := g.hat_ext (by simp)
  exact complete_of_retraction (Abelian.monoLift f _ z) (by simp [← cancel_mono f])

lemma Complete.of_sandwich_map (h : Complete p B) (f : A ⟶ B) [Mono f] (g : B ⟶ A)
    (n : ℕ) (e : g ≫ f = p ^ n • 𝟙 B) : Complete p A := by
  apply h.of_coker_sep f
  apply separated_of_killed n
  rw [← cancel_epi (cokernel.π f), comp_nsmul, comp_id, comp_zero]
  simpa [nsmul_comp] using ((reassoc_of% e) (cokernel.π f)).symm

lemma Complete.of_sandwich (h : Complete p (S' : C)) (g : TF p A) (m n : ℕ)
    (l : scale p m S ≤ S') (r : scale p n S' ≤ S) :
    Complete p (S : C) := by
  rw [scale_nat] at l r
  change MapsTo _ _ _ at l r
  have := (g.pow m).mono
  apply h.of_sandwich_map l.restrict r.restrict (n+m)
  rw [← cancel_mono S'.arrow, assoc, MapsTo.restrict_arrow, MapsTo.restrict_arrow_assoc]
  rw [nsmul_comp, id_comp, comp_nsmul, comp_nsmul, comp_id, nsmul_comp, id_comp, pow_add, mul_smul]

lemma Close.complete {α : Type*} {u : α → ℝ} {A : α → C} {S T : ∀ i, Subobject (A i)}
    (h : Close p u S T) (i : α) (g : TF p (A i)) (c : Complete p (S i : C)) :
    Complete p (T i : C) := by
  obtain ⟨a,-,k⟩ := h.big.choose_poly
  exact c.of_sandwich g _ _ (k i).2 (k i).1

lemma Complete.scale (c : Complete p (S : C)) (g : TF p A) (i : ℤ) :
    Complete p (scale p i S : C) :=
  c.of_sandwich g i.natAbs i.natAbs
    ((scale_nat_scale_le ..).trans (scale_le _ (by omega) _))
    (scale_anti _ (by omega) _)

end

end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
