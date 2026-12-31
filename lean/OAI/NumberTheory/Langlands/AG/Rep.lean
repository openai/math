module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.BivBasic

/-!
# Supported cycle representatives
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

lemma BProper.of_comp_mono {C : Type 1} [Category.{1} C] [BM C] [BMLaws C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono g] (h : BProper (f ≫ g)) :
    BProper f := by
  apply h.base (u := g) (v := 𝟙 _)
  refine IsPullback.mk' (Category.id_comp _)
    (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
  intro _ a b e
  exact ⟨a, Category.comp_id _, (cancel_mono g).mp (by rw [Category.assoc, e])⟩

variable {k : Type} [Field k] [ChowBM k] [BMLaws (Space k)] [CycleAPI k]
variable {X Y : Space k} {s t : Set X.Pt}

namespace locus

lemma proper (hs : IsClosed s) : BProper (incl s) :=
  CycleAPI.bproper_locus hs

lemma proper_map {r : Set Y.Pt} (hs : IsClosed s) {f : X ⟶ Y}
    (hf : BProper f) (h : Set.MapsTo (ptMap f) s r) : BProper (map f h) :=
  BProper.of_comp_mono (g := incl r) ((proper hs).comp hf)

lemma proper_sub (hs : IsClosed s) (h : s ⊆ t) : BProper (sub h) :=
  proper_map hs (.id _) _

lemma proper_ofPt {f : X ⟶ Y} (hf : BProper f) (x : X.Pt) :
    BProper (ofPt f x) :=
  proper_map isClosed_closure hf _

lemma good [Good X] (hs : IsClosed s) : Good (locus s) :=
  (proper hs).rep.source

instance [Good X] (s : Set X.Pt) : Good (locus (closure s)) :=
  good isClosed_closure

instance [Good X] : Good (locus (Set.univ : Set X.Pt)) :=
  good isClosed_univ

end locus

variable [Good X] {x : X.Pt} {z z' : Cy X} {i : ℤ}

lemma cl_grade (x : X.Pt) : cl X x ∈ grade X (iDim x) :=
  push_grade (locus.proper isClosed_closure) (CycleAPI.germ_grade _)

namespace Cy

open locus CycleAPI

lemma rep_germ (x : X.Pt) :
    rep _ (gen x) = ChowBM.germ x := by
  rw [rep_gen (Set.Subset.refl _), sub_refl, push_id]

omit [BMLaws (Space k)] [CycleAPI k] [Good X] in
lemma rep_of_mem (hs : IsClosed s) (hx : x ∈ s) :
    rep s (gen x) = push (sub (closure_minimal (Set.singleton_subset_iff.mpr hx) hs))
      (ChowBM.germ x) := rep_gen _

lemma push_rep_sub (hs : IsClosed s) (ht : IsClosed t)
    (h : s ⊆ t) (hz : z ∈ supported s) :
    push (sub h) (rep s z) = rep t z := by
  have := good hs
  have := good ht
  refine supported_induction hz ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro r a ha; simp only [map_smul, ha]
  · intro x hx
    rw [rep_of_mem hs hx, rep_of_mem ht (h hx)]
    exact push_push_eq (proper_sub isClosed_closure _) (proper_sub hs h) rfl _

lemma push_rep (hs : IsClosed s) (hz : z ∈ supported s) :
    push (incl s) (rep s z) = classMap X z := by
  have := good hs
  refine supported_induction hz ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro r a ha; simp only [map_smul, ha]
  · intro x hx
    rw [rep_of_mem hs hx, classMap_gen, cl]
    exact push_push_eq (proper_sub isClosed_closure _) (proper hs) rfl _

lemma rep_grade (hs : IsClosed s) (hz : z ∈ graded X i) : rep s z ∈ grade _ i := by
  have := good hs
  refine maps_supported (rep s) ?_ hz
  intro x (hx : iDim x = i)
  subst i
  simp only [rep, lift_gen]
  split
  · exact push_grade (proper_sub isClosed_closure _) (germ_grade x)
  · exact (grade _ _).zero_mem

lemma classMap_grade (hz : z ∈ graded X i) :
    classMap X z ∈ grade X i := by
  rw [← push_rep isClosed_univ supported_univ]
  exact push_grade (proper isClosed_univ) (rep_grade isClosed_univ hz)

lemma rep_inj (hs : IsClosed s) (h : s ⊆ dimLE X i)
    (hz : z ∈ supported s) (hi : z ∈ graded X i)
    (hz' : z' ∈ supported s) (hi' : z' ∈ graded X i)
    (e : rep s z = rep s z') : z = z' :=
  sub_eq_zero.mp <| rep_eq_zero hs h
    ((supported _).sub_mem hz hz') ((graded _ _).sub_mem hi hi')
    (by rw [map_sub, e, sub_self])

lemma classMap_surj {w : CH X} (hw : w ∈ grade X i) :
    ∃ z ∈ graded X i, classMap X z = w := by
  obtain ⟨z, hz, hi, he⟩ := rep_surj isClosed_univ
    (push_grade (.iso (inv (incl Set.univ))) hw)
  exact ⟨z, hi, by rw [← push_rep isClosed_univ hz, he, inv_push]⟩

lemma classMap_surjective (X : Space k) [Good X] : Function.Surjective (classMap X) := by
  intro w
  induction w using (split X).inductionOn with
  | homog i w hw =>
    obtain ⟨z,-,hz⟩ := classMap_surj hw
    exact ⟨z,hz⟩
  | add a b ha hb =>
    obtain ⟨y,rfl⟩ := ha
    obtain ⟨z,rfl⟩ := hb
    exact ⟨y+z,map_add _ _ _⟩

lemma classMap_inj (h : Set.univ ⊆ dimLE X i)
    (hi : z ∈ graded X i) (hi' : z' ∈ graded X i)
    (e : classMap X z = classMap X z') : z = z' := by
  apply rep_inj isClosed_univ h supported_univ hi supported_univ hi'
  apply (push_bijective (incl Set.univ)).1
  rwa [push_rep isClosed_univ supported_univ, push_rep isClosed_univ supported_univ]

end Cy

lemma germ_ne_zero (x : X.Pt) : ChowBM.germ x ≠ 0 := by
  rw [← Cy.rep_germ]
  intro h
  apply Cy.gen_ne_zero x
  exact CycleAPI.rep_eq_zero isClosed_closure (dimLE_closurePt (CycleAPI.dim_finite X) x)
    (Cy.gen_supported.mpr (subset_closure rfl)) (Cy.gen_mem_graded.mpr rfl) h

@[elab_as_elim]
lemma ch_induction {P : CH X → Prop} (w : CH X)
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (cl : ∀ x, P (cl X x)) : P w := by
  obtain ⟨z,rfl⟩ := Cy.classMap_surjective X w
  induction z using Cy.inductionOn with
  | zero => simpa
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | smul r a ha => rw [map_smul]; exact smul _ _ ha
  | gen x => rw [Cy.classMap_gen]; exact cl x

lemma ch_grade_span (i : ℤ) :
    grade X i = Submodule.span ℚ ((cl X) '' {x | iDim x = i}) := by
  apply le_antisymm
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Cy.classMap_surj hw
    refine Cy.maps_supported (Cy.classMap X) ?_ hz
    intro x hx
    exact Submodule.subset_span ⟨x,hx,(Cy.classMap_gen _).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x,(hx : iDim x = i),rfl⟩
    subst i
    exact cl_grade x

lemma grade_eq_bot (h : ∀ x : X.Pt, iDim x ≠ i) : grade X i = ⊥ := by
  rw [ch_grade_span]
  simp [h]

lemma locus.grade_eq_bot (hs : IsClosed s) (h : ∀ x ∈ s, iDim x ≠ i) :
    grade (locus s) i = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  obtain ⟨z,hz,hi,rfl⟩ := CycleAPI.rep_surj hs hw
  refine Cy.maps_supported (Cy.rep s) ?_ (Cy.supported_graded.mpr ⟨hz,hi⟩)
  rintro x ⟨hx,he⟩
  exact (h x hx he).elim

end OAI.NumberTheory.Langlands.AG
