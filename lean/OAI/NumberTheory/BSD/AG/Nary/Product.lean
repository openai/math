module
public import OAI.NumberTheory.BSD.AG.Space.Limits

/-!
# Relative products

Binary and arbitrary small products over Spec A.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

section

variable (A : Type) [CommRing A]

/-- Relative binary product over Spec A. -/
structure IsProd {P X Y : Space} [Over A P] [Over A X] [Over A Y]
    (p : Hom P X) (q : Hom P Y) : Prop where
  left : p.IsOver A
  right : q.IsOver A
  lifts : ∀ {T : Space} [Over A T] (u : Hom T X) (v : Hom T Y),
    u.IsOver A → v.IsOver A → ∃! w : Hom T P, w.IsOver A ∧ p.comp w = u ∧ q.comp w = v

/-- Relative small product over Spec A. -/
structure IsPi {ι : Type} {P : Space} {X : ι → Space} [Over A P] [∀ i, Over A (X i)]
    (p : ∀ i, Hom P (X i)) : Prop where
  over : ∀ i, (p i).IsOver A
  lifts : ∀ {T : Space} [Over A T] (u : ∀ i, Hom T (X i)),
    (∀ i, (u i).IsOver A) → ∃! w : Hom T P, w.IsOver A ∧ ∀ i, (p i).comp w = u i

end

variable {A : Type} [CommRing A] {P T : Space} [Over A P] [Over A T]

private lemma oo {X Y Z : Space} [Over A X] [Over A Y] [Over A Z]
    {f : Hom X Y} {g : Hom Y Z} (hg : g.IsOver A) (hf : f.IsOver A) :
    (g.comp f).IsOver A :=
  fun _ => (congrArg f.reg (hg _)).trans (hf _)

private lemma oo_of_comp {X Y Z : Space} [Over A X] [Over A Y] [Over A Z]
    {f : Hom X Y} {g : Hom Y Z} (hg : g.IsOver A) (h : (g.comp f).IsOver A) :
    f.IsOver A :=
  fun _ => (congrArg f.reg (hg _)).symm.trans (h _)

section Binary

variable {X Y : Space} [Over A X] [Over A Y]
  {p : Hom P X} {q : Hom P Y}

lemma IsProd.cart (e : IsProd A p q) : Cart p q (base A X) (base A Y) where
  comm := ((isOver_iff ..).mp e.left).trans ((isOver_iff ..).mp e.right).symm
  lifts {S} u v huv := by
    let : Over A S := overVia A u
    have hu : u.IsOver A := fun _ => rfl
    have hv : v.IsOver A := (isOver_iff ..).mpr huv.symm
    obtain ⟨w, ⟨-, hw⟩, hw'⟩ := e.lifts u v hu hv
    refine ⟨w, hw, fun f hf => hw' f ⟨oo_of_comp e.left ?_, hf⟩⟩
    rwa [hf.1]

lemma Cart.isProd (h : Cart p q (base A X) (base A Y)) (hp : p.IsOver A) :
    IsProd A p q where
  left := hp
  right := (isOver_iff ..).mpr (h.comm.symm.trans ((isOver_iff ..).mp hp))
  lifts u v hu hv := by
    obtain ⟨w, hw, hw'⟩ := h.lifts u v (((isOver_iff ..).mp hu).trans ((isOver_iff ..).mp hv).symm)
    exact ⟨w, ⟨oo_of_comp hp (hw.1.symm ▸ hu), hw⟩, fun f hf => hw' f hf.2⟩

lemma FP.isProd (A : Type) [CommRing A] (X Y : Space) [Over A X] [Over A Y] :
    IsProd A (FP.fst (base A X) (base A Y)) (FP.snd (base A X) (base A Y)) :=
  (FP.cart ..).isProd (fun _ => rfl)

namespace IsProd
omit [Over A T] in
lemma hom_ext (e : IsProd A p q) {u v : Hom T P}
    (h₁ : p.comp u = p.comp v) (h₂ : q.comp u = q.comp v) : u = v :=
  (e.cart.lifts (p.comp v) (q.comp v)
    (by rw [← Hom.comp_assoc, ← Hom.comp_assoc, e.cart.comm])).unique ⟨h₁,h₂⟩ ⟨rfl,rfl⟩

variable (e : IsProd A p q)
variable (u : Hom T X) (v : Hom T Y) (hu : u.IsOver A) (hv : v.IsOver A)

def lift : Hom T P := (e.lifts u v hu hv).exists.choose

lemma lift_over : (e.lift u v hu hv).IsOver A :=
  (e.lifts u v hu hv).exists.choose_spec.1
lemma fst_lift : p.comp (e.lift u v hu hv) = u :=
  (e.lifts u v hu hv).exists.choose_spec.2.1
lemma snd_lift : q.comp (e.lift u v hu hv) = v :=
  (e.lifts u v hu hv).exists.choose_spec.2.2

include e in
lemma symm : IsProd A q p where
  left := e.right
  right := e.left
  lifts g f hg hf := ⟨e.lift f g hf hg, ⟨e.lift_over _ _ _ _, e.snd_lift .., e.fst_lift ..⟩,
    fun _ h => e.hom_ext (h.2.2.trans (e.fst_lift ..).symm) (h.2.1.trans (e.snd_lift ..).symm)⟩

end IsProd

end Binary

variable {ι : Type} {X : ι → Space} [∀ i, Over A (X i)] {p : ∀ i, Hom P (X i)}

namespace IsPi

lemma hom_ext (e : IsPi A p) {u v : Hom T P} (hu : u.IsOver A) (hv : v.IsOver A)
    (h : ∀ i, (p i).comp u = (p i).comp v) : u = v :=
  (e.lifts _ (fun i => oo (e.over i) hv)).unique ⟨hu,h⟩ ⟨hv,fun _ => rfl⟩

variable (e : IsPi A p) (u : ∀ i, Hom T (X i)) (hu : ∀ i, (u i).IsOver A)

def lift : Hom T P := (e.lifts u hu).exists.choose

lemma lift_over : (e.lift u hu).IsOver A := (e.lifts u hu).exists.choose_spec.1

lemma proj_lift (i) : (p i).comp (e.lift u hu) = u i := (e.lifts u hu).exists.choose_spec.2 i

end IsPi

@[implicit_reducible] def RelPi (A : Type) [CommRing A] (X : ι → Space) [∀ i, Over A (X i)] : Space :=
  FP (Hom.pi (fun _ : ι => Hom.id (Spec A)))
    (Hom.pi (fun i => (base A (X i)).comp (Hom.proj X i)))

instance : Over A (RelPi A X) := inferInstanceAs (Over A (FP _ _))

@[implicit_reducible] def RelPi.proj (A : Type) [CommRing A] (X : ι → Space) [∀ i, Over A (X i)]
    (i : ι) : Hom (RelPi A X) (X i) :=
  (Hom.proj X i).comp (FP.snd _ _)

lemma RelPi.isPi (A : Type) [CommRing A] (X : ι → Space) [∀ i, Over A (X i)] :
    IsPi A (RelPi.proj A X) where
  over i := (isOver_iff ..).mpr (Hom.ext _ _ fun x => congrFun x.property.symm i)
  lifts {S} _ u hu := by
    refine ⟨FP.lift _ _ (base A S) (Hom.pi u) ?comm, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    case comm =>
      exact Hom.ext _ _ fun s => funext fun i =>
        congrArg (fun f : Hom S (Spec A) => f s) ((isOver_iff ..).mp (hu i)).symm
    rintro f ⟨hf, hf'⟩
    refine Hom.ext _ _ fun s => Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · exact congrArg (fun g : Hom S (Spec A) => g s) ((isOver_iff ..).mp hf)
    · exact congrArg (fun g : Hom S (X i) => g s) (hf' i)


lemma isPi_bool_iff {X : Bool → Space} [∀ i, Over A (X i)] (p : ∀ i, Hom P (X i)) :
    IsPi A p ↔ IsProd A (p false) (p true) := by
  constructor
  · intro e
    refine ⟨e.over _, e.over _, ?_⟩
    intro S _ u v hu hv
    obtain ⟨w, ⟨hw,r⟩, hw'⟩ := e.lifts (Bool.rec u v) (fun i => by cases i; exact hu; exact hv)
    exact ⟨w, ⟨hw,r false,r true⟩, fun f h => hw' f
      ⟨h.1, fun i => by cases i; exact h.2.1; exact h.2.2⟩⟩
  · intro e
    refine ⟨fun i => by cases i; exact e.left; exact e.right, ?_⟩
    intro S _ u hu
    obtain ⟨w, ⟨hw,l,r⟩, hw'⟩ := e.lifts _ _ (hu false) (hu true)
    exact ⟨w, ⟨hw, fun i => by cases i; exact l; exact r⟩,
      fun f h => hw' f ⟨h.1,h.2 false,h.2 true⟩⟩

end OAI.NumberTheory.BSD.AG
