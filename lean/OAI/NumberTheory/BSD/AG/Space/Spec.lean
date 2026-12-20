module
public import OAI.NumberTheory.BSD.AG.Space.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-!
# The scalar sheaf and Spec
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Local test maps jointly detect equalities. -/
theorem eq_of_lr {x y : A} (h : ∀ (R : LR) (i : A →+* R), i x = i y) : x = y := by
  apply PrimeSpectrum.toPiLocalization_injective A
  exact funext fun p =>
    h (.of (Localization.AtPrime p.asIdeal)) (algebraMap A (Localization.AtPrime p.asIdeal))

theorem span_top {S : Set A}
    (h : ∀ (R : LR) (i : A →+* R), ∃ s ∈ S, IsUnit (i s)) :
    Ideal.span S = ⊤ := by
  by_contra hn
  obtain ⟨p,_,hp⟩ := Ideal.exists_le_maximal (Ideal.span S) hn
  obtain ⟨s,hs,hu⟩ := h (.of (Localization.AtPrime p))
    (algebraMap A (Localization.AtPrime p))
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p s).mp hu
    (hp (Ideal.subset_span hs))



theorem isUnit_of_lr {s : A} (h : ∀ (R : LR) (i : A →+* R), IsUnit (i s)) : IsUnit s :=
  Ideal.span_singleton_eq_top.mp (span_top fun R i => ⟨s,rfl,h R i⟩)

/-- Canonical localization map away from s. -/
abbrev away (s : A) := algebraMap A (Localization.Away s)

theorem unit_away (s : A) : IsUnit (away s s) :=
  IsLocalization.Away.algebraMap_isUnit s

theorem factor_away {s : A} {i : A →+* B} (h : IsUnit (i s)) :
    ∃ g, RingHom.comp g (away s) = i :=
  ⟨_,IsLocalization.Away.lift_comp _ h⟩

theorem Rep.res {x : Family (fun R => R) A} (hx : Rep x) (f : A →+* B) :
    Rep (x.res f) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨f a, fun R i => ha R (i.comp f)⟩

/-- Zariski locality for plot scalars, from the affine sheaf identity. -/
theorem Rep.locality {x : Family (fun R => R) A}
    (h : Around A (fun f => Rep (x.res f))) : Rep x := by
  let S : Set A := {s | Rep (x.res (away s))}
  have hcov (R : LR) (i : A →+* R) : ∃ s ∈ S, IsUnit (i s) := by
    obtain ⟨s,hsi,hs⟩ := h R i
    exact ⟨s,hs _ (unit_away _),hsi⟩
  let z (s : S) : Localization.Away s.val :=
    (show Rep (x.res (away s.val)) from s.2).choose

  have hz (s : S) (R : LR) (i : Localization.Away s.val →+* R) :
      i (z s) = x R (i.comp (away s.val)) :=
    ((show Rep (x.res (away s.val)) from s.2).choose_spec R i).symm
  have glue : ∃ a : A, ∀ s : S, away s.val a = z s := by
    apply ExistsUnique.exists
    apply Localization.existsUnique_algebraMap_eq_of_span_eq_top S (span_top hcov) z
    intro s t
    let u := s.val * t.val
    let v : Localization.Away s.val →+* Localization.Away u :=
      IsLocalization.Away.awayToAwayRight s.val t.val
    let w : Localization.Away t.val →+* Localization.Away u :=
      IsLocalization.Away.awayToAwayLeft t.val s.val
    have hv : v.comp (away s.val) = away u :=
      RingHom.ext (IsLocalization.Away.awayToAwayRight_eq
        (S := Localization.Away s.val) (P := Localization.Away u) s.val t.val)
    have hw : w.comp (away t.val) = away u :=
      RingHom.ext (IsLocalization.Away.awayToAwayLeft_eq
        (S := Localization.Away t.val) (P := Localization.Away u) t.val s.val)
    apply eq_of_lr
    intro R i
    change (i.comp v) (z s) = (i.comp w) (z t)
    rw [hz,hz,RingHom.comp_assoc,RingHom.comp_assoc,hv,hw]
  obtain ⟨a,ha⟩ := glue
  refine ⟨a,fun R i => ?_⟩
  obtain ⟨s,hs,hu⟩ := hcov R i
  obtain ⟨g,rfl⟩ := factor_away hu
  rw [← hz ⟨s,hs⟩, ← ha]
  rfl


private theorem spec_plot_of_rep {p : Family (fun R => B →+* R) A}
    (h : ∀ b, Rep (fun R i => p R i b)) :
    ∃ f : B →+* A, ∀ R i, p R i = i.comp f := by
  let z b := (h b).choose
  have hz (R : LR) (i : A →+* R) (b : B) : i (z b) = p R i b :=
    ((h b).choose_spec R i).symm
  refine ⟨{
    toFun := z
    map_one' := eq_of_lr fun R i => by simp [hz]
    map_zero' := eq_of_lr fun R i => by simp [hz]
    map_mul' := fun _ _ => eq_of_lr fun R i => by simp [hz]
    map_add' := fun _ _ => eq_of_lr fun R i => by simp [hz]
  }, fun R i => RingHom.ext fun b => (hz R i b).symm⟩

/-- The affine defined by a ring. -/
abbrev Spec (B : Type) [CommRing B] : Space where
  pt R := B →+* R
  plot {A} _ p := ∃ f : B →+* A, ∀ R i, p R i = i.comp f
  plot_res := by
    rintro _ _ _ _ _ ⟨f,hf⟩ g
    exact ⟨g.comp f, fun R i => hf R (i.comp g)⟩
  locality := by
    intro A _ p h
    apply spec_plot_of_rep
    intro b
    apply Rep.locality
    intro R i
    obtain ⟨s,hu,hs⟩ := h R i
    refine ⟨s,hu,?_⟩
    intro C _ g hg
    obtain ⟨f,hf⟩ := hs g hg
    exact ⟨f b, fun R i => DFunLike.congr_fun (hf R i) b⟩

  through_point := by
    intro R x
    refine ⟨fun R i => i.comp x, ⟨⟨x, fun _ _ => rfl⟩, rfl⟩, ?_⟩
    rintro p ⟨⟨f,hf⟩, h⟩
    have : f = x := (hf R (RingHom.id R)).symm.trans h
    subst f
    exact funext fun R => funext (hf R)

variable {X Y Z : Space} {R : LR}



theorem spec_plot {p : Family (Spec B) A} :
    Plot (Spec B) p ↔ ∃ f : B →+* A, ∀ R i, p R i = i.comp f := Iff.rfl

theorem spec_plot_id (A : Type) [CommRing A] :
    Plot (Spec A) (A := A) (fun _ i => i) :=
  ⟨RingHom.id A, fun _ _ => rfl⟩

@[implicit_reducible] def Spec.map (f : A →+* B) : Hom (Spec B) (Spec A) where
  app i := i.comp f
  plot := by
    rintro _ _ p ⟨g,hg⟩
    refine ⟨g.comp f, fun R i => ?_⟩
    dsimp
    rw [hg]
    rfl

@[simp] theorem Spec.map_apply (f : A →+* B) (i : Spec B R) :
    Spec.map f i = i.comp f := rfl

@[simp] theorem Spec.map_id : Spec.map (RingHom.id A) = Hom.id _ := rfl

theorem Spec.map_comp (g : B →+* C) (f : A →+* B) :
    Spec.map (g.comp f) = (Spec.map f).comp (Spec.map g) := rfl


@[implicit_reducible] def ofPlot {p : Family X A} (hp : Plot X p) : Hom (Spec A) X where
  app {R} := p R
  plot := by
    rintro _ _ q ⟨f,hf⟩
    simp only [hf]
    exact X.plot_res hp f

@[simp] theorem ofPlot_apply {p : Family X A} (hp : Plot X p) (i : Spec A R) :
    ofPlot hp i = p R i := rfl

theorem Hom.isPlot (f : Hom (Spec A) X) :
    Plot X (fun _ (i : A →+* _) => f i) := f.plot (spec_plot_id A)

@[simp] theorem ofPlot_isPlot (f : Hom (Spec A) X) : ofPlot f.isPlot = f := rfl

theorem plot_iff {p : Family X A} :
    Plot X p ↔ ∃ f : Hom (Spec A) X, p = fun _ i => f i := by
  refine ⟨fun hp => ⟨ofPlot hp,rfl⟩, ?_⟩
  rintro ⟨f,rfl⟩
  exact f.isPlot

@[implicit_reducible] def test (x : X R) : Hom (Spec R) X := ofPlot (X.plot_through x)

@[simp] theorem test_id (x : X R) :
    test x (RingHom.id R : Spec R R) = x := X.through_id x

theorem test_ext (f g : Hom (Spec R) X)
    (h : f (RingHom.id R : Spec R R) = g (RingHom.id R : Spec R R)) : f = g := by
  have z := (X.through_point _).unique ⟨f.isPlot,h⟩ ⟨g.isPlot,rfl⟩
  exact Hom.ext _ _ (fun {R} x => congrFun (congrFun z R) x)


theorem test_comp (f : Hom X Y) (x : X R) :
    test (f x) = f.comp (test x) := test_ext _ _ (by simp)

theorem test_comp_spec (f : Hom (Spec A) X) (i : Spec A R) :
    test (f i) = f.comp (Spec.map i) := test_ext _ _ (by simp)

@[implicit_reducible] def Spec.scalar (A : Type) [CommRing A] : A →+* O (Spec A) where
  toFun a := {
    val := .ofFun (fun i => i a)
    reg := by
      rintro _ _ p ⟨f,hf⟩
      exact ⟨f a,fun R i => DFunLike.congr_fun (hf R i) a⟩
  }
  map_zero' := by ext R i; exact i.map_zero
  map_one' := by ext R i; exact i.map_one
  map_add' a b := by ext R i; exact i.map_add _ _
  map_mul' a b := by ext R i; exact i.map_mul _ _

@[simp] theorem Spec.scalar_apply (a : A) (i : Spec A R) :
    (Spec.scalar A a).val i = i a := rfl

def Spec.equiv (A : Type) [CommRing A] : A ≃+* O (Spec A) :=
  RingEquiv.ofBijective (Spec.scalar A) (by
    constructor
    · intro x y h
      exact eq_of_lr fun R i => congrArg (fun s => s.val i) h
    · intro s
      obtain ⟨a,ha⟩ := s.reg (spec_plot_id A)
      exact ⟨a,O.ext (Val.ext _ _ (fun {R} i => (ha R i).symm))⟩)

@[simp] theorem Spec.equiv_apply (a : A) : Spec.equiv A a = Spec.scalar A a := rfl


/-- Evaluation of a regular scalar at any plot. -/
def Hom.eval (f : Hom (Spec A) X) : O X →+* A :=
  (Spec.equiv A).symm.toRingHom.comp f.reg

@[simp] theorem Hom.scalar_eval (f : Hom (Spec A) X) (s : O X) :
    Spec.scalar A (f.eval s) = f.reg s := (Spec.equiv A).apply_symm_apply _

theorem Hom.apply_eval (f : Hom (Spec A) X) (s : O X) (i : Spec A R) :
    i (f.eval s) = s.val (f i) :=
  congrArg (fun t => t.val i) (f.scalar_eval s)

@[implicit_reducible] def toSpec (r : A →+* O X) : Hom X (Spec A) where
  app x := ((Val.eval x).comp O.toVal).comp r
  plot {B} _ {p} hp := by
    use (ofPlot hp).eval.comp r
    intro R i
    exact RingHom.ext fun a => ((ofPlot hp).apply_eval (r a) i).symm

@[simp] theorem toSpec_apply (r : A →+* O X) (x : X R) (a : A) :
    toSpec r x a = (r a).val x := rfl

@[implicit_reducible] def fromSpec (f : Hom X (Spec A)) : A →+* O X := f.reg.comp (Spec.scalar A)

@[simp] theorem fromSpec_val (f : Hom X (Spec A)) (x : X R) (a : A) :
    (fromSpec f a).val x = f x a := rfl

@[simp] theorem toSpec_fromSpec (f : Hom X (Spec A)) : toSpec (fromSpec f) = f := rfl
@[simp] theorem fromSpec_toSpec (r : A →+* O X) : fromSpec (toSpec r) = r := rfl


/-- Read an affine map as a ring map. -/
def Hom.ring (f : Hom (Spec A) (Spec B)) : B →+* A :=
  f.eval.comp (Spec.scalar B)

@[simp] theorem Spec.map_ring (f : Hom (Spec A) (Spec B)) :
    Spec.map f.ring = f :=
  Hom.ext _ _ fun i => RingHom.ext fun b => f.apply_eval (Spec.scalar B b) i

theorem Spec.map_injective : Function.Injective (Spec.map (A := B) (B := A)) := by
  intro f g h
  exact RingHom.ext fun b =>
    eq_of_lr fun R i => congrArg (fun e : Hom (Spec A) (Spec B) => (e (R := R) i) b) h

@[simp] theorem Hom.ring_map (f : B →+* A) : (Spec.map f).ring = f :=
  Spec.map_injective (Spec.map_ring _)

@[implicit_reducible] def base (A : Type) [CommRing A] (X : Space) [Over A X] : Hom X (Spec A) :=
  toSpec Over.scalar

theorem isOver_iff (f : Hom X Y) (A : Type) [CommRing A] [Over A X] [Over A Y] :
    f.IsOver A ↔ (base A Y).comp f = base A X := by
  constructor
  · intro h
    exact Hom.ext _ _ fun x => RingHom.ext fun a => congrArg (fun s => s.val x) (h a)
  intro h a
  exact congrArg (fun g => fromSpec g a) h

abbrev Spec.over (A : Type) [CommRing A] : Over A (Spec A) := ⟨Spec.scalar A⟩
attribute [instance] Spec.over

class Affine (X : Space) : Prop where
  witness : ∃ (A : Type) (_ : CommRing A), ∃ f : Hom (Spec A) X, f.IsIso


theorem Hom.isIso_id (X : Space) : (Hom.id X).IsIso :=
  ⟨Hom.id X, rfl, rfl⟩

instance (A : Type) [CommRing A] : Affine (Spec A) :=
  ⟨A, inferInstance, Hom.id _, Hom.isIso_id _⟩

end OAI.NumberTheory.BSD.AG
