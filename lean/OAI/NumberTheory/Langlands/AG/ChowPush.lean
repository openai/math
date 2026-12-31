module

public import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Pushforward of cycles

Defined via supported classes, including for perfected spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI locus

variable {k : Type} [Field k] [ChowBM k]
variable {X Y Z : Space k}

/-- Generic weight for pushforward of cycles. In the ordinary case,
the residue field degree (0 if dimension drops). -/
def pushWeight (f : X ⟶ Y) (x : X.Pt) : ℚ :=
  Classical.epsilon fun r =>
    push (ofPt f x) (ChowBM.germ x) = r • ChowBM.germ (ptMap f x)

variable [BMLaws (Space k)] [CycleAPI k]
variable [Good X] [Good Y] [Good Z] {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.Pt} {i : ℤ}

private lemma push_germ_zero (hf : BProper f) (h : iDim (ptMap f x) < iDim x) :
    push (ofPt f x) (ChowBM.germ x) = 0 := by
  have := push_grade (proper_ofPt hf x) (germ_grade x)
  rwa [locus.grade_eq_bot isClosed_closure (fun y hy =>
    ((iDim_le (dim_finite Y) (pt_le_iff.mpr hy)).trans_lt h).ne)] at this

lemma push_germ (hf : BProper f) (x : X.Pt) :
    push (ofPt f x) (ChowBM.germ x) =
      pushWeight f x • ChowBM.germ (ptMap f x) := by
  refine Classical.epsilon_spec (p := fun r : ℚ =>
    push (ofPt f x) (ChowBM.germ x) = r • ChowBM.germ (ptMap f x)) ?_
  rcases (ptMap_le f x).eq_or_lt with h|h
  · obtain ⟨r,-,hr⟩ := pos hf h
    exact ⟨r,hr⟩
  refine ⟨0, ?_⟩
  rw [zero_smul]
  exact push_germ_zero hf h

lemma pushWeight_eq (hf : BProper f) {r : ℚ}
    (h : push (ofPt f x) (ChowBM.germ x) =
      r • ChowBM.germ (ptMap f x)) : pushWeight f x = r := by
  rw [push_germ hf x] at h
  exact smul_left_injective ℚ (germ_ne_zero _) h

lemma pushWeight_pos (hf : BProper f) (h : iDim (ptMap f x) = iDim x) :
    0 < pushWeight f x := by
  obtain ⟨r,hr,e⟩ := pos hf h
  rwa [pushWeight_eq hf e]

lemma pushWeight_zero (hf : BProper f) (h : iDim (ptMap f x) ≠ iDim x) :
    pushWeight f x = 0 := by
  apply pushWeight_eq hf
  rw [zero_smul]
  exact push_germ_zero hf ((ptMap_le _ _).lt_of_ne h)

lemma pushWeight_nonneg (hf : BProper f) (x : X.Pt) : 0 ≤ pushWeight f x := by
  by_cases h : iDim (ptMap f x) = iDim x
  · exact (pushWeight_pos hf h).le
  · exact (pushWeight_zero hf h).ge

lemma pushWeight_eq' (hf : BProper f) {y : Y.Pt} (e : ptMap f x = y)
    (l : Set.MapsTo (ptMap f) (closure {x}) (closure {y}))
    {r : ℚ} (h : push (locus.map f l) (ChowBM.germ x) = r • ChowBM.germ y) :
    pushWeight f x = r := by
  subst y
  exact pushWeight_eq hf h

lemma pushWeight_comp (hf : BProper f) (hg : BProper g) (x : X.Pt) :
    pushWeight (f ≫ g) x = pushWeight f x * pushWeight g (ptMap f x) := by
  have l : Set.MapsTo (ptMap (f ≫ g)) (closure {x}) (closure {ptMap g (ptMap f x)}) := by
    simpa using maps_closure (f ≫ g) x
  apply pushWeight_eq' (hf.comp hg) (ptMap_comp ..) l
  change push (ofPt f x ≫ ofPt g _) _ = _
  rw [push_comp (proper_ofPt hf _) (proper_ofPt hg _), push_germ hf, map_smul,
    push_germ hg, mul_smul]

lemma pushWeight_id (x : X.Pt) : pushWeight (𝟙 X) x = 1 := by
  have l : Set.MapsTo (ptMap (𝟙 X)) (closure {x}) (closure {x}) := by
    simpa using maps_closure (𝟙 X) x
  apply pushWeight_eq' (.id X) (ptMap_id ..) l
  rw [one_smul]
  exact push_id _

namespace Cy

variable {s : Set X.Pt} {t : Set Y.Pt} {z : Cy X}

/-- Proper pushforward of cycles. -/
def push (f : X ⟶ Y) : Cy X →ₗ[ℚ] Cy Y :=
  lift fun x => pushWeight f x • gen (ptMap f x)

section
omit [BMLaws (Space k)] [CycleAPI k] [Good X] [Good Y]

lemma push_gen (f : X ⟶ Y) (x : X.Pt) :
    push f (gen x) = pushWeight f x • gen (ptMap f x) :=
  lift_gen _ _

lemma push_supported (h : Set.MapsTo (ptMap f) s t)
    (hz : z ∈ supported s) : push f z ∈ supported t := by
  refine maps_supported _ ?_ hz
  intro x hx
  rw [push_gen]
  exact (supported t).smul_mem _ (gen_supported.mpr (h hx))
end

lemma push_graded (hf : BProper f) (hz : z ∈ graded X i) :
    push f z ∈ graded Y i := by
  refine maps_supported _ ?_ hz
  intro x (hx : iDim x = i)
  subst i
  rw [push_gen]
  by_cases e : iDim (ptMap f x) = iDim x
  · exact (graded _ _).smul_mem _ (gen_mem_graded.mpr e)
  · rw [pushWeight_zero hf e, zero_smul]
    exact (graded _ _).zero_mem

lemma push_comp (hf : BProper f) (hg : BProper g) (z : Cy X) :
    push (f ≫ g) z = push g (push f z) := by
  induction z using Cy.inductionOn with
  | gen x =>
    rw [push_gen, pushWeight_comp hf hg, mul_smul, push_gen, map_smul, push_gen, ptMap_comp]
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma push_id (z : Cy X) : push (𝟙 X) z = z := by
  induction z using Cy.inductionOn <;> simp [*, push_gen, pushWeight_id]

lemma push_nonneg (hf : BProper f) (hn : 0 ≤ z) : 0 ≤ push f z := by
  refine nonneg_induction supported_univ hn ?_ ?_ ?_ ?_
  · rw [map_zero]
  · intro a b ha hb; rw [map_add]; exact add_nonneg ha hb
  · intro r hr a ha; rw [map_smul]; exact smul_nonneg hr ha
  · intro x _
    rw [push_gen]
    exact smul_nonneg (pushWeight_nonneg hf x) (gen_nonneg _)

lemma push_mono (hf : BProper f) : Monotone (push f) := by
  intro z w h
  have := push_nonneg hf (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this

omit [Good X] in
lemma carrier_push (hf : BProper f) (z : Cy X) :
    carrier (push f z) ⊆ ptMap f '' carrier z :=
  (carrier_subset (closedMap hf _ (closed_carrier z))).mpr
    (push_supported (Set.mapsTo_image _ _) (supported_carrier _))

lemma mem_support_push (hf : BProper f) (hn : 0 ≤ z) (hx : x ∈ z.support)
    (h : iDim (ptMap f x) = iDim x) :
    ptMap f x ∈ (push f z).support := by
  obtain ⟨r,hr,e⟩ := smul_mem hn hx
  have := push_mono hf e
  rw [map_smul, push_gen] at this
  have hle := this (ptMap f x)
  simp only [Finsupp.smul_apply, smul_eq_mul, gen_self, mul_one] at hle
  exact Finsupp.mem_support_iff.mpr ((mul_pos hr (pushWeight_pos hf h)).trans_le hle).ne'

lemma rep_push (hf : BProper f) (hs : IsClosed s) (ht : IsClosed t)
    (h : Set.MapsTo (ptMap f) s t) (hz : z ∈ supported s) :
    rep t (push f z) = AG.push (locus.map f h) (rep s z) := by
  have := good hs
  have := good ht
  refine supported_induction hz ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro r a ha; simp only [map_smul, ha]
  · intro x hx
    rw [push_gen, map_smul, rep_of_mem hs hx, rep_of_mem ht (h hx), ← map_smul,
      ← push_germ hf x]
    rw [← BMLaws.push_comp (proper_ofPt hf x) (proper_sub isClosed_closure _)]
    exact (push_push_eq (proper_sub isClosed_closure _) (proper_map hs hf _) rfl _).symm

lemma classMap_push (hf : BProper f) (z : Cy X) :
    classMap Y (push f z) = AG.push f (classMap X z) := by
  have h : Set.MapsTo (ptMap f) Set.univ Set.univ := fun _ _ => trivial
  rw [← push_rep isClosed_univ supported_univ,
    rep_push hf isClosed_univ isClosed_univ h supported_univ,
    ← push_rep isClosed_univ supported_univ,
    ← BMLaws.push_comp (proper isClosed_univ) hf]
  exact push_push_eq (proper_map isClosed_univ hf _) (proper isClosed_univ) rfl _

end Cy

lemma push_cl (hf : BProper f) (x : X.Pt) :
    push f (cl X x) = pushWeight f x • cl Y (ptMap f x) := by
  rw [← Cy.classMap_gen, ← Cy.classMap_push hf, Cy.push_gen, map_smul, Cy.classMap_gen]

end OAI.NumberTheory.Langlands.AG
