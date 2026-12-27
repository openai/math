module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tint

/-!
# Contractions from removals

Cube contraction through any degree below top, also respecting colors. Clear
directions in order. We allow the step clearing a direction to require the
previous residual for goodness, a refinement used to control transfers modulo
small arrows when a set of directions gets priority.

We compute the single-direction homotopy by output cells. A simplification:
an endomorphism of the cube complex is determined by its projections onto
the cells containing the vertex in question. Indeed, at such a cell one can
recover the projection to the corresponding face missing the vertex from the
chain property and injectivity of the insertion. This also eliminates any extra
square sign checks beyond `d^2 = 0`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive
open CochainComplex HomComplex

namespace BSD.SharedCat.Removals

variable {I : Type*} [LinearOrder I] {J : Finset I} {i : I} {s t : Subsets J}
  {C : Type*} [Category* C] [Preadditive C]
  {X : Subsets J ⥤ C} (R : Removals X)

private theorem inc_sq (h : AddsFr i s t) :
    (cubeFr J).inc s t * (cubeFr J).inc s t = 1 := by
  rw [h.inc, Cube.sign, ← mul_pow]
  simp

variable [(cubeFr J).HasCochain C]

private lemma d_single (h : AddsFr i s t) {n m} (p : n + 1 = m)
    {A : C} (f : A ⟶ ((cubeFr J).cochain X).X n)
    (hf : ∀ u : Subsets J, i ∈ u.1 → f ≫ (cubeFr J).π X n u = 0) :
    f ≫ ((cubeFr J).cochain X).d n m ≫ (cubeFr J).π X m t =
      (cubeFr J).inc s t • ((f ≫ (cubeFr J).π X n s) ≫ X.map h.hom) := by
  subst m
  rw [Cell.d_π, Cell.comp_δ, Cell.δ, Finset.sum_eq_single s]
  · rw [Cell.edge_of_le _ _ h.le, comp_zsmul]
  · intro u hu ne
    obtain ⟨j,hj⟩ := cubeFr_inc_ne_zero.mp ((cubeFr J).mem_faces.mp hu)
    have hij : i ≠ j := by
      rintro rfl
      exact ne (hj.src_unique h)
    rw [hf _ (hj.pred_mem_iff.mpr ⟨hij,h.mem⟩), zero_comp]
  · exact fun nh => (nh ((cubeFr J).mem_faces.mpr h.inc_ne)).elim

include R in
private lemma eq_zero (hi : i ∈ J) {A : CochainComplex C ℤ}
    (f : Cochain A ((cubeFr J).cochain X) 0) (cf : δ 0 1 f = 0)
    (hf : ∀ n (t : Subsets J), i ∈ t.1 →
      f.v n n (add_zero _) ≫ (cubeFr J).π X n t = 0) :
    f = 0 := by
  refine Cochain.ext₀ _ _ fun n => (cubeFr J).π_ext X ?_
  intro s _
  rw [Cochain.zero_v, zero_comp]
  by_cases hs : i ∈ s.1
  · exact hf _ _ hs
  obtain ⟨t,h⟩ := AddsFr.of_notMem hi hs
  have e := (PMor.closed_iff f).mp (EqLE.of_eq cf) n (n+1) le_rfl =≫ (cubeFr J).π X (n+1) t
  rw [Category.assoc, Category.assoc, hf _ _ h.mem, comp_zero,
    d_single h rfl _ (hf n)] at e
  have e' := congrArg ((cubeFr J).inc s t • ·) (e =≫ R.r h)
  simpa only [zero_comp, zsmul_comp, Category.assoc, R.retract h,
    Category.comp_id, smul_smul, inc_sq h, one_smul, smul_zero] using e'

section step

variable (i) (f : X ⟶ X)

open Classical in
private def clear :
    Cochain ((cubeFr J).cochain X) ((cubeFr J).cochain X) (-1) :=
  Cochain.mk fun n m _ => (cubeFr J).lift X m fun s _ =>
    if h : ∃ t, AddsFr i s t then
      (cubeFr J).inc s h.choose •
        ((cubeFr J).π X n h.choose ≫ f.app h.choose ≫ R.r h.choose_spec)
    else 0

private lemma clear_zero (n m) (p) (hs : i ∈ s.1) :
    (clear i R f).v n m p ≫ (cubeFr J).π X m s = 0 := by
  by_cases e : (cubeFr J).deg s = m
  · unfold clear
    rw [Cochain.mk_v, Cell.lift_π _ _ _ _ e, _root_.dite_eq_right]
    exact fun ⟨t,h⟩ => h.notMem hs
  · rw [Cell.π_zero _ _ e, comp_zero]

private lemma clear_π (n m) (p) (h : AddsFr i s t) :
    (clear i R f).v n m p ≫ (cubeFr J).π X m s =
      (cubeFr J).inc s t • ((cubeFr J).π X n t ≫ f.app t ≫ R.r h) := by
  by_cases e : (cubeFr J).deg s = m
  · have h' : ∃ t, AddsFr i s t := ⟨_,h⟩
    obtain rfl := h.tgt_unique h'.choose_spec
    rw [clear, Cochain.mk_v, Cell.lift_π _ _ _ _ e, _root_.dite_eq_left h']
  · have d := (cubeFr J).step h.inc_ne
    rw [Cell.π_zero _ _ e, Cell.π_zero _ _ (by omega), zero_comp, comp_zero, smul_zero]

private lemma diff_π (n) (h : AddsFr i s t) :
    (δ (-1) 0 (clear i R f)).v n n (add_zero _) ≫ (cubeFr J).π X n t =
      (cubeFr J).π X n t ≫ f.app t ≫ R.r h ≫ X.map h.hom := by
  rw [δ_v _ _ (by decide) _ _ _ _ _ _ rfl rfl, Int.negOnePow_zero, one_smul,
    add_comp, Category.assoc _ ((clear i R f).v ..), clear_zero _ _ _ _ _ _ h.mem,
    comp_zero, add_zero, Category.assoc, d_single h (by omega) _
      (fun _ hu => clear_zero _ _ _ _ _ _ hu),
    clear_π _ _ _ _ _ _ h, zsmul_comp, smul_smul, inc_sq h, one_smul]
  simp

private lemma diff (hi : i ∈ J) :
    δ (-1) 0 (clear i R f) = Cochain.ofHom ((cubeFr J).cochainMap f)
      - Cochain.ofHom ((cubeFr J).cochainMap (f ≫ R.proj i)) := by
  rw [← sub_eq_zero]
  apply eq_zero R hi
  · simp only [δ_sub, δ_δ, δ_ofHom, sub_self]
  · intro n t ht
    obtain ⟨s,h⟩ := AddsFr.of_mem ht
    rw [Cochain.sub_v, Cochain.sub_v, Cochain.ofHom_v, Cochain.ofHom_v, sub_comp, sub_comp,
      diff_π _ _ _ _ h, Cell.cochainMap_π, Cell.cochainMap_π, NatTrans.comp_app, R.proj_eq h]
    simp

end step

variable {B : Type*} {T : B → C} {k : ℤ} {x : Tint T X}

/-- Homotopy for a single clearing step. -/
theorem same_step (hi : i ∈ J) {f : X ⟶ X}
    (hg : ∀ ⦃s t⦄ (h : AddsFr i s t),
      Color.Good (x.app t) (x.app s) (f.app t ≫ R.r h)) :
    PMor.Same ((cubeFr J).palette x) ((cubeFr J).palette x)
      (PMor.ofHom k ((cubeFr J).cochainMap f))
      (PMor.ofHom k ((cubeFr J).cochainMap (f ≫ R.proj i))) := by
  refine PMor.Same.mk (EqLE.of_eq (diff i R f hi)) ?_
  intro n m p
  rw [Cell.good_iff_π]
  intro s
  by_cases hs : i ∈ s.1
  · rw [clear_zero _ _ _ _ _ _ hs]; exact Color.Good.zero
  · obtain ⟨t,h⟩ := AddsFr.of_notMem hi hs
    rw [clear_π _ _ _ _ _ _ h]
    exact (((cubeFr J).good_π x n t).comp (hg h)).zsmul _

/-- Control needed during clearing along the list: the removal after residual
projection of previous steps is good. -/
@[expose]
def Controlled (x : Tint T X) (l : List I) : Prop :=
  ∀ b i a, l = b ++ i :: a → ∀ ⦃s t⦄ (h : AddsFr i s t),
    Color.Good (x.app t) (x.app s) ((R.residual b).app t ≫ R.r h)

theorem same_residual {l : List I} (hl : ∀ i ∈ l, i ∈ J) (hg : R.Controlled x l) :
    PMor.Same ((cubeFr J).palette x) ((cubeFr J).palette x)
      (PMor.ofHom k (𝟙 _))
      (PMor.ofHom k ((cubeFr J).cochainMap (R.residual l))) := by
  induction l using List.reverseRecOn with
  | nil =>
    have e : (cubeFr J).cochainMap (𝟙 X) = 𝟙 _ := (cubeFr J).cochainFunctor.map_id X
    rw [residual_nil, e]
  | append_singleton l i ih =>
    have hg' : R.Controlled x l := fun b j a e =>
      hg b j (a ++ [i]) (by simp [e])
    rw [residual_append, residual_singleton]
    exact (ih (fun j hj => hl j (by simp [hj])) hg').trans
      (R.same_step (hl i (by simp)) (hg l i [] rfl))

theorem contractible_ordered (l : List I) (hl : ∀ i ∈ l, i ∈ J)
    (hk : k < (l.toFinset.card : ℤ)) (hg : R.Controlled x l) :
    (cubeFr J).Contractible k x := by
  refine (R.same_residual hl hg).trans (PMor.Same.ofEqLE ?_)
  intro n m p d
  obtain rfl : n = m := by omega
  rw [PMor.coe_ofHom, PMor.coe_zero, Cochain.ofHom_v, Cochain.zero_v]
  apply Cell.π_ext
  intro t ht
  have hn : ¬ l.toFinset ⊆ t.1 := fun h => by
    rw [cubeFr_deg] at ht
    have := Finset.card_le_card h
    omega
  obtain ⟨i,hi,nt⟩ := Finset.not_subset.mp hn
  rw [Cell.cochainMap_π, R.residual_zero (List.mem_toFinset.mp hi) nt,
    comp_zero, zero_comp]

omit [(cubeFr J).HasCochain C] in
theorem good_proj (hg : ∀ ⦃s t⦄ (h : AddsFr i s t), Color.Good (x.app t) (x.app s) (R.r h)) :
    x.Good x (R.proj i) := by
  intro t
  by_cases ht : i ∈ t.1
  · obtain ⟨s,h⟩ := AddsFr.of_mem ht
    rw [R.proj_eq h]
    exact Color.Good.id.sub ((hg h).comp (x.map _))
  · rw [R.proj_zero ht]
    exact Color.Good.zero

omit [(cubeFr J).HasCochain C] in
theorem good_residual {l : List I}
    (hg : ∀ i ∈ l, ∀ ⦃s t⦄ (h : AddsFr i s t), Color.Good (x.app t) (x.app s) (R.r h)) :
    x.Good x (R.residual l) := by
  induction l with
  | nil => rw [residual_nil]; exact Tint.Good.id
  | cons i l ih =>
    rw [residual_cons]
    exact (R.good_proj (hg i (by simp))).comp (ih fun j hj => hg j (by simp [hj]))

theorem contractible (hk : k < (J.card : ℤ))
    (hg : ∀ ⦃i s t⦄ (h : AddsFr i s t), Color.Good (x.app t) (x.app s) (R.r h)) :
    (cubeFr J).Contractible k x :=
  R.contractible_ordered J.toList (by simp) (by simpa) fun _ _ _ _ _ t h =>
    (R.good_residual (fun _ _ _ _ h' => hg h') t).comp (hg h)

end BSD.SharedCat.Removals

end OAI.NumberTheory.BirchSwinnertonDyer
