module

public import OAI.NumberTheory.Langlands.AG.PushPull
public import OAI.NumberTheory.Langlands.AG.SplitOpen
import OAI.NumberTheory.Langlands.AG.Op.Rebase

/-!
# Localization of support comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EO

open Set _root_.CategoryTheory AG Space

open locus

variable {k : Type} [Field k]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : Set X.Pt} {t : Set Y.Pt}
  [ChowBM k] [Biv (Space k)]

abbrev observe (u : Set X.Pt) :
    EO G s →ₗ[ℚ] EO (G.restrict (incl u)) (ptMap (incl u) ⁻¹' s) :=
  pull (G.restrictMap (incl u)) rfl

private lemma observe_local {P : Profile G Y} (e : P.Cut s t)
    {u v} (vu : P.Cut u v) {x y : EO G s}
    (h : observe u x = observe u y) :
    (P.act e x).base (pb _ v) = (P.act e y).base (pb _ v) := by
  have eu := e.base (incl v)
  have h₁ := congrArg ((P.focus vu).act (vu.focus e)) h
  change (P.base _).act eu x = (P.base _).act eu y at h₁
  have a := (P.over_base (incl v)).act eu e rfl
  rw [← a, ← a] at h₁
  have b := change (incl v) (show ptMap (incl v) ⁻¹' t = _ from rfl)
  rw [← Op.rebase_base _ b (Category.id_comp _), ← Op.rebase_base _ b (Category.id_comp _) (P.act e y)]
  exact congrArg _ h₁

section
variable [BMLaws (Space k)] [CycleAPI k]

lemma eq_zero_empty (x : EO G ∅) : x = 0 := by
  apply ext'
  intro Y P t e
  apply Op.ext
  intro T U _ _ v _ sq _
  let : IsEmpty U.Pt := ⟨fun p => by
    have h := mem (ptMap v p)
    obtain ⟨q,hq⟩ := P.surj.fpqc.pt (ptMap (incl t) (ptMap v p))
    exact (e.iff q).mp (hq.symm ▸ h)⟩
  have : Good U := (Carries.of_closed (e.closed isClosed_empty)).rep sq
  exact (Cy.classMap_surjective U).subsingleton.elim _ _

lemma pullLE_zero {f : Y ⟶ X} (m : GD.Map H G f) (sub : ptMap f ⁻¹' s ⊆ t)
    (e : ptMap f ⁻¹' s = ∅) (x : EO G s) :
    pullLE m sub x = 0 := by
  rw [pullLE_via _ e (empty_subset _), eq_zero_empty (pull m e x), map_zero]

omit [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k] in
lemma Profile.Cut.compl {P : Profile G Y} (h : P.Cut s t) : P.Cut sᶜ tᶜ :=
  congrArg (·ᶜ) h

lemma observe_pull (hs : Support G s) (ht : Support H t)
    {f : Y ⟶ X} (m : GD.Map H G f) (sub : ptMap f ⁻¹' s ⊆ t) (x : EO G s) (u) :
    observe u (pullLE m sub x) =
      pullLE ((H.restrictMap (incl u)).trans m)
        (show ptMap (incl u ≫ f) ⁻¹' s ⊆ ptMap (incl u) ⁻¹' t from fun y h => sub (by simpa using h)) x := by
  rw [pullLE_trans hs ht (ht.preimage (H.restrictMap (incl u))) (H.restrictMap (incl u)) m subset_rfl sub,
    pullLE_of_eq ht _ rfl]

lemma observe_eq (hs : Support G s) (ht : Support H t)
    {f g : Y ⟶ X} {m : GD.Map H G f} {n : GD.Map H G g}
    (sf : ptMap f ⁻¹' s ⊆ t) (sg : ptMap g ⁻¹' s ⊆ t) {u : Set Y.Pt}
    (e : GD.Transform ((H.restrictMap (incl u)).trans m)
      ((H.restrictMap (incl u)).trans n)) (x) :
    observe u (pullLE m sf x) = observe u (pullLE n sg x) := by
  rw [observe_pull hs ht, observe_pull hs ht]
  exact DFunLike.congr_fun (pullLE_eq hs e _ _) _

lemma observe_zero (hs : Support G s) (ht : Support H t)
    {f : Y ⟶ X} (m : GD.Map H G f) (sub : ptMap f ⁻¹' s ⊆ t)
    {u : Set Y.Pt} (not : ptMap f ⁻¹' s ⊆ uᶜ) (x : EO G s) :
    observe u (pullLE m sub x) = 0 := by
  rw [observe_pull hs ht]
  refine pullLE_zero _ _ (eq_empty_of_forall_notMem fun y h => not ?_ (mem y)) _
  simpa using h

end

variable [Orientation k] [FlatAPI k] [FlatCyclesAPI k]
  [ProjLineAPI k] [CycleRelAPI k]

lemma observe_pair (hs : Support G s) {a b : Set X.Pt}
    (ha : Support G a) (hb : Support G b) (sep : ∀ x ∈ s, x ∈ a ↔ x ∉ b)
    {x y : EO G s} (h : observe aᶜ x = observe aᶜ y)
    (i : observe bᶜ x = observe bᶜ y) : x = y := by
  apply ext'
  intro T P t e
  have au := P.cut ha.stable
  have bv := P.cut hb.stable
  refine Op.eq_of_base_cover_overlap_empty (Carries.of_closed (e.closed hs.closed)).rep
    (au.closed ha.closed).isOpen_compl (bv.closed hb.closed).isOpen_compl ?_
    (observe_local e au.compl h) (observe_local e bv.compl i)
  ext p
  have hm := mem p
  obtain ⟨q,hq⟩ := P.surj.fpqc.pt (ptMap (incl t) p)
  simp only [mem_preimage, mem_compl_iff, not_not, ← hq, au.iff, bv.iff]
  exact (sep _ ((e.iff q).mp (hq.symm ▸ hm))).symm

end OAI.NumberTheory.Langlands.AG.EO
