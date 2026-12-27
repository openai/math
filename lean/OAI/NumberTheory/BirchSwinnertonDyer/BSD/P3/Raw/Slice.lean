module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Presents

/-!
Sector partitions at a star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {n m : Node} {live : Set ℝ}

namespace Venue

variable (Q : Venue live C m) (h : n ≤ m)

/-- Use a venue on a smaller domain. -/
abbrev narrowTo : Venue live C n where
  V a := Q.V (upSite h a)
  add _ := Q.add _
  res i := Q.res i
  res_id _ := Q.res_id _
  res_comp i j := Q.res_comp i j
  act a := Q.act (upSite h a)
  act_const a := Q.act_const (upSite h a)
  act_add a _ _ _ _ e d := Q.act_add (upSite h a) (e.mono h le_rfl) (d.mono h le_rfl)
  act_comp a _ _ _ _ _ e d := Q.act_comp (upSite h a) (e.mono h le_rfl) (d.mono h le_rfl)
  act_res i _ _ _ e := Q.act_res i (e.mono h le_rfl)
  act_ext a _ _ _ _ e d := Q.act_ext (upSite h a) (e.mono h le_rfl) (d.mono h le_rfl)

abbrev widenFlow : (Q.narrowTo h).Flow Q where
  le := h
  push _ _ := 𝟙 _
  res_push _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_push _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable {Q}

/-- Restrict both venues of a flow. -/
abbrev Flow.narrowTo {k} {R : Venue live C k}
    (p : Q.Flow R) (h : n ≤ m) :
    (Q.narrowTo h).Flow (R.narrowTo (h.trans p.le)) where
  le := le_rfl
  push a := p.push (upSite h a)
  res_push i := p.res_push i
  act_push _ _ _ _ e := p.act_push _ (e.mono h le_rfl)

end Venue

namespace Transport

variable (X : Transport n) (Q : Venue live C m) (h : n ≤ m)
  (a : n.Site live)

/-- An arrow out of a sector picks a component, with projector
on the full sections given by the label d at the wider node. -/
def Slot {Z : C} (u : (X.system (Q.narrowTo h)).obj a ⟶ Z)
    (d : Paint → (X.A ⟶ X.A)) : Prop :=
  ∃ v, v ≫ u = 𝟙 _ ∧
    (X.split (Q.narrowTo h) a).π ≫ u ≫ v ≫ (X.split (Q.narrowTo h) a).ι =
      Q.act (upSite h a) d

variable {X}

/-- Recognize a component using a coefficient-level inverse on its
target sector. -/
lemma Hom.slot {Y : Transport m} (f : X.Hom Y)
    (c : Paint → (Y.A ⟶ X.A)) (hc : m.Label a.val.face c)
    {d : Paint → (X.A ⟶ X.A)}
    (hu : ∀ x, Y.turn a.val.face a.val.root a.val.root x ≫ c x ≫
      f.coeff a.val.face a.val.root x = Y.turn a.val.face a.val.root a.val.root x)
    (hd : ∀ x, f.coeff a.val.face a.val.root x ≫ c x ≫
      X.turn a.val.face a.val.root a.val.root x = d x) :
    X.Slot Q h a (f.app (Q.widenFlow h) a) d := by
  let P := Q.narrowTo h
  let b := upSite h a
  have eq : f.entry (Q.widenFlow h) a = Q.act b (f.coeff a.val.face a.val.root) :=
    Category.id_comp _
  have hi := a.val.root_mem
  have hf := f.label hi
  have hx := (X.label hi hi).mono h le_rfl
  refine ⟨(Y.split Q b).ι ≫ Q.act b c ≫ (X.split P a).π, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Hom.π_app,
      ← cancel_epi (Y.split Q b).π, IdemSplit.π_ι_assoc, eq,
      Q.act_comp_assoc b hc hf, Category.comp_id]
    unfold projector
    rw [Q.act_comp_assoc b (Y.label hi hi) (hc.zip hf (· ≫ ·)),
      Q.act_eq _ hu]
    exact (Y.split Q b).e_π
  · rw [Category.assoc, Category.assoc, Hom.π_app_assoc, IdemSplit.π_ι_assoc,
      entry_projector_assoc, eq, IdemSplit.π_ι]
    change _ ≫ _ ≫ Q.act b _ = _
    rw [Q.act_comp b hc hx, Q.act_comp b hf (hc.zip hx (· ≫ ·))]
    exact Q.act_eq _ hd

variable {Q h a}

omit [Abelian C] in
private lemma sandwich_ext {A : C} {e : A ⟶ A} (E : IdemSplit e)
    {f : E.obj ⟶ E.obj} (h : E.π ≫ f ≫ E.ι = e) : f = 𝟙 _ := by
  rw [← cancel_epi E.π, ← cancel_mono E.ι, Category.comp_id, E.π_ι, Category.assoc, h]

lemma Slot.isIso {Z : C} {u : (X.system (Q.narrowTo h)).obj a ⟶ Z}
    (e : X.Slot Q h a u (X.turn a.val.face a.val.root a.val.root)) :
    IsIso u := by
  obtain ⟨v,hv,hw⟩ := e
  refine ⟨v,?_,hv⟩
  apply sandwich_ext (X.split (Q.narrowTo h) a)
  rw [Category.assoc, hw]
  rfl

lemma Slot.presents {I : Type*} [Fintype I] {Z : I → C}
    {u : ∀ i, (X.system (Q.narrowTo h)).obj a ⟶ Z i}
    (d : I → Paint → (X.A ⟶ X.A))
    (e : ∀ i, X.Slot Q h a (u i) (d i))
    (l : ∀ i, m.Label a.val.face (d i))
    (o : ∀ i j, i ≠ j → ∀ x, d i x ≫ d j x = 0)
    (t : ∀ x, ∑ i, d i x = X.turn a.val.face a.val.root a.val.root x) :
    Presents u := by
  choose v hv hw using e
  let E := X.split (Q.narrowTo h) a
  let b := upSite h a
  refine ⟨⟨v,u,hv,fun {i j} ne => ?_,Finset.univ,?_⟩,rfl⟩
  · have z : Q.act b (d i) ≫ Q.act b (d j) = 0 := by
      rw [Q.act_comp b (l i) (l j), Q.act_eq _ (o i j ne), Q.act_zero]
    have h1 : (v i ≫ E.ι) ≫ Q.act b (d i) = v i ≫ E.ι := by
      rw [← hw i, Category.assoc, IdemSplit.ι_π_assoc, ← Category.assoc, hv,
        Category.id_comp]
    have h2 : Q.act b (d j) ≫ E.π ≫ u j = E.π ≫ u j := by
      rw [← hw j]
      simp only [E, Category.assoc, IdemSplit.ι_π_assoc, hv, Category.comp_id]
    rw [← E.ι_π_assoc (u j), ← Category.assoc, ← h1, ← h2, Category.assoc]
    rw [← Category.assoc (Q.act b (d i)), z, zero_comp, comp_zero]
  · apply sandwich_ext E
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, E, hw]
    rw [← Q.act_sum b (fun i _ => l i), Q.act_eq _ t]
    rfl

lemma Slot.presents_disjoint {I : Type*} [Finite I] {Z : I → C}
    {u : ∀ i, (X.system (Q.narrowTo h)).obj a ⟶ Z i}
    (d : I → Paint → (X.A ⟶ X.A))
    (e : ∀ i, X.Slot Q h a (u i) (d i))
    (l : ∀ i, m.Label a.val.face (d i))
    (k : ∀ x,
      (X.turn a.val.face a.val.root a.val.root x = 0 ∧ ∀ i, d i x = 0) ∨
      ∃ i, d i x = X.turn a.val.face a.val.root a.val.root x ∧ ∀ j, j ≠ i → d j x = 0) :
    Presents u := by
  let := Fintype.ofFinite I
  refine presents d e l (fun i j n x => ?_) (fun x => ?_)
  · rcases k x with ⟨_,h⟩|⟨t,_,h⟩
    · rw [h, zero_comp]
    obtain rfl|m := eq_or_ne i t
    · rw [h j n.symm, comp_zero]
    rw [h i m, zero_comp]
  · rcases k x with ⟨w,h⟩|⟨t,w,h⟩
    · simp [h,w]
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun i _ n => h i n), w]

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
