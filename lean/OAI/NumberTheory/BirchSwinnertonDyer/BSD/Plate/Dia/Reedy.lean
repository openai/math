module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Inside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap

/-!
# Reedy compactification of diagrams

Over a characteristic-zero field $k$. Given a finite diagram as in
`Dia (QP k)`, one can compactify its vertices simultaneously so that
its differential extends to the SNC diagram. Moreover one can arrange
that finitely many specified maps into already compactified diagrams
all extend.

Indeed choose by increasing vertex degree; at each step only finitely
many **actual arrows** to previously chosen compactifications need to be
accommodated. As the interior functor is faithful, compatibilities
(such as $d^2=0$) are automatic.

Thus any interior-level diagram map between compactified diagrams admits
a roof: modify the source so a compactified arrow exists.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Dia

open Filter CategoryTheory QP QP.Wrap
universe u

variable {k : Type} [Field k] [CharZero k]

namespace Reedy

/-! ### Choosing compactifications recursively -/

/-- General dependent version of choosing each vertex after predecessors. -/
private lemma choose_wf {I : Type} (r : I → I → Prop) (h : WellFounded r)
    (X : I → Type*) (P : ∀ i, (∀ j, r j i → X j) → X i → Prop)
    (step : ∀ i x, ∃ y, P i x y) :
    ∃ f : ∀ i, X i, ∀ i, P i (fun j _ => f j) (f i) := by
  choose next hn using step
  refine ⟨h.fix next, fun i => ?_⟩
  rw [h.fix_eq next i]
  exact hn ..

variable {I : Type} {U : QP k} {V : I → QP k}

private lemma word_eventually {α : Type*} {β : Type*}
    (w : Word α) (P : β → α → Prop) (l : Filter β)
    (h : ∀ a, ∀ᶠ b in l, P b a) :
    ∀ᶠ b in l, w.All (P b) := by
  induction w using Word.induction_on with
  | zero => exact Eventually.of_forall fun _ => .zero
  | single a => exact (h a).mono fun _ ha => .single ha
  | add _ _ ih jh => exact (ih.and jh).mono fun _ hg => hg.1.add hg.2
  | neg _ ih => exact ih.mono fun _ hg => hg.neg

private lemma fits_after
    (w : Word (Σ i, U ⟶ V i)) {r : I → Prop} (K : ∀ i, r i → (V i).Wrap) :
    ∀ᶠ L in atTop, w.All fun a => ∀ h : r a.1, Fits L (K a.1 h) a.2 := by
  apply word_eventually
  intro a
  by_cases h : r a.1
  · exact (eventually_fits (K _ h) a.2).mono fun _ hg _ => hg
  · exact Eventually.of_forall fun _ h' => False.elim (h h')

private lemma choose_vertices [Finite I]
    (p : I → ℤ) (δ : DMat V V) (hd : δ.Deg p p 1)
    (R : ∀ i, (V i).Wrap → Prop) (hr : ∀ i, ∀ᶠ K in atTop, R i K) :
    ∃ K : ∀ i, (V i).Wrap, (∀ i, (δ i).All fun a => Fits (K i) (K a.1) a.2) ∧ ∀ i, R i (K i) := by
  let r j i := p j < p i
  have hw : WellFounded r := by
    have : IsTrans I r := ⟨fun _ _ _ => lt_trans⟩
    have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨K,h⟩ := choose_wf r hw (fun i => (V i).Wrap)
    (fun i K L => ((δ i).All fun a => ∀ h : r a.1 i, Fits L (K a.1 h) a.2) ∧ R i L)
    (fun i K => ((fits_after (δ i) K).and (hr i)).exists)
  refine ⟨K, fun i => ?_, fun i => (h i).2⟩
  refine ((h i).1.and (hd i)).mono fun a ha => ha.1 ?_
  unfold r
  rw [ha.2]
  exact lt_add_one _

/-! ### Lifting the matrices -/

omit [CharZero k] in
private lemma lift_dmat {J : Type} {U : I → QP k} {V : J → QP k}
    {p : I → ℤ} {q : J → ℤ} {n : ℤ}
    (m : DMat U V) (hd : m.Deg p q n)
    (K : ∀ i, (U i).Wrap) (L : ∀ j, (V j).Wrap)
    (h : ∀ i, (m i).All fun a => Fits (K i) (L a.1) a.2) :
    ∃ M : DMat (fun i => (K i).snc) (fun j => (L j).snc),
      M.Deg p q n ∧ M.map (SNC.inside k) = m := by
  have aux (i : I) :
      ∃ t : Word (Σ j, (K i).snc ⟶ (L j).snc),
        (t.All fun a => p i = q a.1 + n) ∧
        t.map (fun a => (⟨a.1,a.2.inner⟩ : Σ j, U i ⟶ V j)) = m i :=
    ((h i).and (hd i)).lift fun a ha => ⟨⟨a.1,ha.1.hom⟩,ha.2,rfl⟩
  choose M h1 h2 using aux
  exact ⟨M,h1,funext h2⟩

omit [CharZero k] in
private lemma lift_hom {C E : Dia (SNC k)} {n : ℤ}
    (f : C.inside.Hom E.inside n)
    (h : ∀ i, (f.mat i).All fun a => Fits (C.X i).wrap (E.X a.1).wrap a.2) :
    ∃ g : C.Hom E n, g.inside = f := by
  obtain ⟨m,hd,eq⟩ := lift_dmat f.mat f.deg (fun i => (C.X i).wrap) (fun j => (E.X j).wrap) h
  refine ⟨.quick m hd ?_, Hom.ext eq⟩
  apply DMat.map_injective (SNC.inside k)
  beta_reduce
  rw [DMat.map_seq, DMat.map_zsmul, DMat.map_seq, eq]
  exact f.closed

end Reedy

open Reedy

/-- Compactify prescribing an eventual property of each wrap. -/
theorem reedy_vertices (D : Dia (QP k)) (P : ∀ i, (D.X i).Wrap → Prop)
    (h : ∀ i, ∀ᶠ K in atTop, P i K) :
    ∃ C : Dia (SNC k), ∃ e : D = C.inside,
      let p : ∀ i, (C.inside.X i).Wrap → Prop := e ▸ P
      ∀ i, p i (C.X i).wrap := by
  obtain ⟨s,X,δ,hd,dd⟩ := D
  obtain ⟨K,hδ,hp⟩ := choose_vertices s.deg δ hd P h
  obtain ⟨d,hd',eq⟩ := lift_dmat δ hd K K hδ
  subst δ
  have dd' : d ≫ₘ d = 0 := DMat.map_injective (SNC.inside k) (by simpa)
  exact ⟨.quick s _ d hd' dd', rfl, hp⟩

/-- Compactify a diagram while extending finitely many prescribed morphisms. -/
theorem reedy_family (D : Dia (QP k)) {A : Type u} [Finite A]
    (E : A → Dia (SNC k)) (n : A → ℤ)
    (f : ∀ a, D.Hom (E a).inside (n a)) :
    ∃ C : Dia (SNC k), ∃ h : C.inside = D,
      ∀ a, ∃ g : C.Hom (E a) (n a), (h ▸ g.inside) = f a := by
  have aux (i : D.I) : ∀ᶠ K in atTop, ∀ a, ((f a).mat i).All
      fun b => Fits K ((E a).X b.1).wrap b.2 := by
    rw [eventually_all]
    exact fun a => word_eventually _ _ _ (fun b => eventually_fits _ _)
  obtain ⟨C,e,hf⟩ := D.reedy_vertices _ aux
  subst D
  exact ⟨C,rfl,fun a => lift_hom (f a) (fun i => hf i a)⟩

theorem exists_inside (D : Dia (QP k)) :
    ∃ C : Dia (SNC k), C.inside = D := by
  obtain ⟨C,e,_⟩ := D.reedy_family (A := Empty) (fun a => a.elim)
    (fun _ => 0) (fun a => a.elim)
  exact ⟨C,e⟩

/-- Eliminate an open diagram by choosing a compactification. -/
@[elab_as_elim] theorem inside_induction {motive : Dia (QP k) → Prop}
    (h : ∀ C : Dia (SNC k), motive C.inside) (D : Dia (QP k)) : motive D := by
  obtain ⟨C,rfl⟩ := D.exists_inside
  exact h C

/-- The same lift expressed using an iso. -/
theorem reedy_family_iso (D : Dia (QP k)) {A : Type u} [Finite A]
    (E : A → Dia (SNC k)) (n : A → ℤ)
    (f : ∀ a, D.Hom (E a).inside (n a)) :
    ∃ (C : Dia (SNC k)) (e : C.inside.Iso D),
      ∀ a, ∃ g : C.Hom (E a) (n a), g.inside = (f a).pre e.hom := by
  obtain ⟨C,h,H⟩ := D.reedy_family E n f
  subst D
  refine ⟨C,.refl _, fun a => ?_⟩
  obtain ⟨g,hg⟩ := H a
  exact ⟨g,by simpa⟩

/-- Roof for a map between interiors: after refining the source it extends.
Here the refining arrow is only specified to induce an iso inside. -/
theorem Hom.reedy {X Y : Dia (SNC k)} {n : ℤ} (f : X.inside.Hom Y.inside n) :
    ∃ (C : Dia (SNC k)) (r : C ⟶ᵈ X) (g : C.Hom Y n),
      (∃ e : C.inside.Iso X.inside, r.inside = e.hom) ∧ f.pre r.inside = g.inside := by
  obtain ⟨C,e,h⟩ := X.inside.reedy_family_iso (fun b : Bool => cond b X Y)
    (fun b => cond b 0 n) (fun b => by cases b; exact f; exact X.inside.id)
  obtain ⟨r,hr⟩ := h true
  obtain ⟨g,hg⟩ := h false
  have hr' : r.inside = e.hom := hr.trans (Hom.post_id _)
  exact ⟨C,r,g,⟨e,hr'⟩,(congrArg f.pre hr').trans hg.symm⟩

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
