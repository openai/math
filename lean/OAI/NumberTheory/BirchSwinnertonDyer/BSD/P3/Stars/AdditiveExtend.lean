module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
import Mathlib.Algebra.Category.Grp.EpiMono
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat
variable {ℓ : ℝ} {bw : ι → ℝ}

section
variable [Preadditive C] {X : Subtype p ⥤ C}
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {le : p ≤ q}

/-- Apply an additive realization to a split extension. -/
def Extension.realize (E : Extension X le) (s : Placid E.wide)
    (U : C ⥤ D) [U.Additive] : Extension (X ⋙ U) le where
  wide := E.wide ⋙ U
  subdiv := (s.map U).toSubdivision
  iso := Functor.isoWhiskerRight E.iso U

variable [FDel C]

/-- An extension with the delay and fast shrinking properties,
identifying old values by fast isomorphisms. -/
structure TimedExtension (X : Subtype p ⥤ C) (le : p ≤ q)
    extends Extension X le where
  property : FastPlacid wide
  hom_fast (A) : Del 0 (iso.hom.app A)
  inv_fast (A) : Del 0 (iso.inv.app A)

namespace TimedExtension
variable (E : TimedExtension X le)

lemma placid : Placid E.wide := E.property.placid

include E in
lemma base : FastPlacid X :=
  (E.property.restrict le).transport E.iso E.hom_fast E.inv_fast

def self (h : FastPlacid X) : TimedExtension X (le_refl p) where
  toExtension := .self h.placid.toSubdivision
  property := h
  hom_fast _ := Del.id _
  inv_fast _ := Del.id _

def fixed (i) :
    Extension (E.base.timed.fixed i) (Fixed.mono le i) where
  wide := E.property.timed.fixed i
  subdiv := (E.property.fixed i).toSubdivision
  iso := (E.property.restrict le).timed.fixedIso E.base.timed E.iso E.hom_fast E.inv_fast i

def post [FDel D] (U : C ⥤ D) [U.Additive] [PreservesDel U] :
    TimedExtension (X ⋙ U) le where
  toExtension := E.toExtension.realize E.placid U
  property := E.property.map U
  hom_fast A := (E.hom_fast A).map U
  inv_fast A := (E.inv_fast A).map U

def transport {Y : Subtype p ⥤ C} (e : X ≅ Y)
    (hom : ∀ A, Del 0 (e.hom.app A)) (inv : ∀ A, Del 0 (e.inv.app A)) :
    TimedExtension Y le where
  toExtension := E.toExtension.transport e
  property := E.property
  hom_fast A := (E.hom_fast A).comp_zero (hom A)
  inv_fast A := (inv A).comp_zero (E.inv_fast A)

/-- A delay bound for a morphism of extensions can be detected before extension. -/
lemma detect {Y : Subtype p ⥤ C} (h : Span b p q ℓ)
    (H : TimedExtension Y le) (f : E.wide ⟶ H.wide) {d}
    (hf : ∀ A, Del d ((E.descend H.toExtension f).app A)) :
    ∀ A, Del d (f.app A) := by
  have leg {A B} (g : A ⟶ B) (r : A.val.root = B.val.root) (k : Del d (f.app B)) :
      Del d (f.app A ≫ H.wide.map g) := by
    rw [← f.naturality]
    exact (E.property.timed.fast g r).zero_comp k
  refine h.induction _ (fun A => ?_) (fun c k a b _ =>
    H.property.delay c k (leg _ rfl a) (leg _ rfl b))
  change Del d (((restrict le).map f).app A)
  have := ((E.hom_fast A).zero_comp (hf A)).comp_zero (H.inv_fast A)
  simpa [Extension.descend] using this

end TimedExtension
end

namespace Span

variable [Preadditive C] {X : Subtype p ⥤ C}
variable (h : Span b p q ℓ)

section
variable [LinearOrder ι]

section
variable [HasFiniteBiproducts C]

lemma absShrink (E : Extension X h.incl) (s : Placid E.wide) (a : AbsShrink X) :
    AbsShrink E.wide :=
  AbsShrink.iff_test.mpr (fun U _ =>
    (h.shrink (AbsShrink.iff_test.mp a U) (E.realize s U)).1)

lemma absInsert (E : Extension X h.incl) (s : Placid E.wide) (a : AbsInsert X ℓ bw) :
    AbsInsert E.wide ℓ bw :=
  AbsInsert.iff_test.mpr (fun U _ =>
    h.insert (AbsInsert.iff_test.mp a U) (E.realize s U) (s.map U).split.epic)

end

variable [FDel C] [HasFastSums C]

lemma fast12 (E : TimedExtension X h.incl) (a : Fast12 X ℓ bw) :
    Fast12 E.wide ℓ bw :=
  ⟨E.property.timed, fun i =>
    ⟨(E.property.fixed i).toSubdivision,
     (h.fixed i).absShrink (E.fixed i) (E.property.fixed i) (a.fixed i).shrink,
     (h.fixed i).absInsert (E.fixed i) (E.property.fixed i) (a.fixed i).insert⟩⟩

lemma fast13 (E : TimedExtension X h.incl) (a : Fast13 X ℓ bw) :
    Fast13 E.wide ℓ bw :=
  ⟨E.property.timed, fun i =>
    ⟨E.property.fixed i,
     (h.fixed i).absInsert (E.fixed i) (E.property.fixed i) (a.fixed i).insert⟩⟩

end

set_option backward.isDefEq.respectTransparency false

section
variable {D : Type u'} [Category.{v'} D] {le : p ≤ q}

omit [Preadditive C] in
/-- Descend an extension through a fully faithful functor, allowing
a property of the chosen representatives. -/
private lemma represent (y : C ⥤ D) [y.Full] [y.Faithful]
    (E : Extension (X ⋙ y) le)
    (R : (A : Subtype q) → (T : C) → (y.obj T ≅ E.wide.obj A) → Prop)
    (hex : ∀ A, ∃ T e, R A T e) :
    ∃ (Z : Extension X le) (e : Z.wide ⋙ y ≅ E.wide),
      (∀ A, R A (Z.wide.obj A) (e.app A)) ∧
      Functor.isoWhiskerRight Z.iso y = (restrict le).mapIso e ≪≫ E.iso := by
  choose T u r using hex
  let W : Subtype q ⥤ C :=
    { obj := T
      map := fun {A B} f => y.preimage ((u A).hom ≫ E.wide.map f ≫ (u B).inv)
      map_id := by intro A; apply y.map_injective; simp
      map_comp := by intros; apply y.map_injective; simp }
  let e : W ⋙ y ≅ E.wide := NatIso.ofComponents u (by
    intro A B f
    simp [W])
  have s := E.subdiv.transport e.symm
  have sub : Subdivision W :=
    { empty := fun A k => IsZero.of_full_of_faithful_of_isZero y _ (s.empty A k)
      pullback := fun c k => .of_map_of_faithful y (s.pullback c k) }

  let y' := (Functor.whiskeringRight (Subtype p) C D).obj y
  let i : (restrict le).obj W ≅ X :=
    y'.preimageIso ((restrict le).mapIso e ≪≫ E.iso)
  exact ⟨⟨W,sub,i⟩, e, r, Iso.ext (y'.map_preimage _)⟩

end

private lemma yon_add : (preadditiveYoneda (C:=C)).Additive where
  map_add := by
    intros
    ext T g
    exact Preadditive.comp_add ..

attribute [local instance] yon_add CategoryTheory.Abelian.hasFiniteBiproducts

private lemma yon_epi {M N : C} {f : M ⟶ N} (k : Epi (preadditiveYoneda.map f)) :
    IsSplitEpi f := by
  have ka : Epi ((preadditiveYoneda.map f).app (Opposite.op N)) :=
    inferInstanceAs (Epi (((evaluation ..).obj (Opposite.op N)).map (preadditiveYoneda.map f)))
  obtain ⟨s,w⟩ := ((AddCommGrpCat.epi_iff_surjective _).mp ka) (𝟙 N)
  exact .mk' ⟨s,w⟩

section
variable [HasFiniteBiproducts C] [IsIdempotentComplete C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private lemma yon_pullback {P M N R : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {f : P ⟶ M} {g : P ⟶ N} {u : M ⟶ R} {v : N ⟶ R}
    (sq : IsPullback f g u v) (k : Epi u)
    (m : preadditiveYoneda.essImage M)
    (n : preadditiveYoneda.essImage N)
    (r : preadditiveYoneda.essImage R) :
    preadditiveYoneda.essImage P := by
  obtain ⟨M', ⟨m⟩⟩ := m
  obtain ⟨N', ⟨n⟩⟩ := n
  obtain ⟨R', ⟨r⟩⟩ := r
  let y := preadditiveYoneda (C:=C)
  let u' := y.preimage (m.hom ≫ u ≫ r.inv)
  let v' := y.preimage (n.hom ≫ v ≫ r.inv)
  have sq' : IsPullback (f ≫ m.inv) (g ≫ n.inv) (y.map u') (y.map v') :=
    sq.of_iso' (Iso.refl P) m n r (by simp) (by simp) (by simp [u']) (by simp [v'])
  have : IsSplitEpi u' := yon_epi (by
    change Epi (y.map (y.preimage _)); rw [Functor.map_preimage]; infer_instance)
  have := hasPullback_of_split u' v'
  exact ⟨pullback u' v', ⟨(isPullback_map_of_split (.of_hasPullback u' v') y).isoIsPullback _ _ sq'⟩⟩

/-- Additive case: absolute shrinking suffices to get the extension. -/
lemma additive_extension [LinearOrder ι] (s : Subdivision X) (a : AbsShrink X) :
    ∃ E : Extension X h.incl, Placid E.wide := by
  let y := preadditiveYoneda (C:=C)
  obtain ⟨E⟩ := h.extension (a.map_subdivision s y)
  have epic := (h.shrink (a.map y).acyclic E).2
  have img : ∀ A, y.essImage (E.wide.obj A) :=
    h.induction _
      (fun A => ⟨X.obj A, ⟨(E.iso.app A).symm⟩⟩)
      (fun c k => yon_pullback (E.subdiv.pullback c k) (epic _ rfl rfl))
  obtain ⟨Z,e,_⟩ := represent y E (fun _ _ _ => True) (fun A => by
    obtain ⟨T, ⟨i⟩⟩ := img A
    exact ⟨T,i,trivial⟩)
  exact ⟨Z,Z.subdiv,fun _ _ f u r => yon_epi ((epic.transport e.symm) f u r)⟩

end

variable [FDel C]

private def FastIso {M N : C} (e : M ≅ N) := Del 0 e.hom ∧ Del 0 e.inv

/-- Timedness follows from timedness on small stars and the
fast identifications on each fixed root. -/
private lemma timed_finish (t : Timed X) (Z : Extension X h.incl)
    (W : ∀ i, Extension (t.fixed i) (h.fixed i).incl)
    (pw : ∀ i, Placid (W i).wide)
    (u : ∀ i, (W i).wide ⋙ Fast.forget C ≅ atRoot Z.wide i)
    (fu : ∀ i A, FastIso ((u i).app A))
    (comm : ∀ i (A : Subtype (Fixed p i)),
      (u i).hom.app (widen (h.fixed i).incl A) ≫
        Z.iso.hom.app (widen (fixed_le p i) A) =
      ((W i).iso.hom.app A).f) :
    Nonempty (TimedExtension X h.incl) := by
  have fz (A) : FastIso (Z.iso.app A) := by
    let i := A.val.root
    let B : Subtype (Fixed p i) := ⟨_, A.property, rfl⟩
    have e : Z.iso.app A =
        ((u i).app (widen _ B)).symm ≪≫ (Fast.forget C).mapIso ((W i).iso.app B) :=
      Iso.ext (by
        rw [← cancel_epi ((u i).app (widen (h.fixed i).incl B)).hom,
          Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
        exact comm i B)
    rw [e]
    exact ⟨(fu _ _).2.comp_zero ((W i).iso.hom.app B).fast,
      ((W i).iso.inv.app B).fast.comp_zero (fu _ _).1⟩
  have fast (i) ⦃A B⦄ (f : A ⟶ B) : Del 0 ((atRoot Z.wide i).map f) := by
    rw [← (u i).inv_hom_id_app_assoc A ((atRoot _ _).map f), ← (u i).hom.naturality f]
    exact (fu i A).2.comp_zero (((W i).wide.map f).fast.comp_zero (fu i B).1)
  have fast' ⦃A B⦄ (f : A ⟶ B) (r : A.val.root = B.val.root) : Del 0 (Z.wide.map f) :=
    fast _ (A:=⟨_,A.property,r⟩) (B:=⟨_,B.property,rfl⟩) (homOfLE (leOfHom f))
  let L (i) := Fast.lift (atRoot Z.wide i) (fast i)
  have placid (i) : Placid (L i) :=
    (pw i).transport (Fast.liftNatIso (u i) (fun _ => (fu _ _).1) (fun _ => (fu _ _).2))
  suffices tz : Timed Z.wide from
    ⟨⟨Z,⟨tz,placid⟩, fun A => (fz A).1, fun A => (fz A).2⟩⟩
  let R (A B : Subtype q) :=
    ∀ (f : A ⟶ B) (d), A.val.Delay d B.val → Del d (Z.wide.map f)
  refine fun A B f d => h.arrows R ?_ ?_ ?_ A B (leOfHom f) f d
  · intro A B ab f
    have t' := t.transport Z.iso.symm (fun A => (fz A).2) (fun A => (fz A).1)
    rw [Subsingleton.elim f ((widenFunctor h.incl).map (homOfLE ab))]
    exact fun _ hd => t' (homOfLE ab) hd
  · intro A M B am r mb ih f d hd
    rw [Subsingleton.elim f (homOfLE am ≫ homOfLE mb), Functor.map_comp]
    exact (fast' (homOfLE am) r).zero_comp (ih _ d (fun x hx => by rw [← r]; exact hd x hx))
  · intro A c k _ l r f d hd
    have hl := l (f ≫ homOfLE c.toLeft) d (fun x hx => hd x (c.toLeft.2 hx))
    have hr := r (f ≫ homOfLE c.toRight) d (fun x hx => hd x (c.toRight.2 hx))
    rw [Functor.map_comp] at hl hr
    let i := c.parent.root
    have : IsSplitEpi (arrow (L i) c.leftMeet k.fixed.left k.fixed.meet) :=
      (placid i).split _ rfl rfl
    let S := SplitSquare.ofIsPullback ((placid i).pullback c k.fixed)
    rw [← (S.map (Fast.forget C)).reassemble (Z.wide.map f)]
    exact (hl.comp_zero S.a.fast).add (hr.comp_zero S.b.fast)

/-- If we have fast extensions at each fixed root, they combine
into an extension allowing all restrictions. -/
lemma timed_of_fixed (t : Timed X)
    (k : ∀ i, ∃ W : Extension (t.fixed i) (h.fixed i).incl, Placid W.wide) :
    Nonempty (TimedExtension X h.incl) := by
  choose W pw using k
  have fp : FastPlacid X :=
    ⟨t, fun i => ((pw i).restrict (h.fixed i).incl).transport (W i).iso⟩
  let y := preadditiveYoneda (C:=C)
  let V (i) := (W i).wide ⋙ Fast.forget C
  obtain ⟨E⟩ := h.extension (fp.placid.map y).toSubdivision
  let wi (i) := (W i).realize (pw i) (Fast.forget C ⋙ y)

  -- The two realizations agree by uniqueness of extension at fixed root.
  have ex (i) : ∃ e : V i ⋙ y ≅ atRoot E.wide i,
      ∀ A : Subtype (Fixed p i),
        e.hom.app (widen (h.fixed i).incl A) ≫
          E.iso.hom.app (widen (fixed_le p i) A) = (wi i).iso.hom.app A := by
    have u := (h.fixed i).morphismUP (E.subdiv.restrict (fixed_le q i))
    have v := (h.fixed i).morphismUP (wi i).subdiv
    let e := (wi i).iso ≪≫ (restrict (fixed_le p i)).mapIso E.iso.symm
    refine ⟨u.liftIso v e, fun A => ?_⟩
    have he : (u.liftIso v e).hom.app _ = e.hom.app A :=
      congrArg (fun z => z.app A) (u.map_lift e.hom)
    refine (he =≫ E.iso.hom.app (widen _ A)).trans ?_
    change ((wi i).iso.hom.app A ≫ E.iso.inv.app (widen (fixed_le p i) A)) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  choose j comm using ex

  -- Represent with the fast coordinates given by the fixed-root models.
  let R (A : Subtype q) (T) (e : y.obj T ≅ E.wide.obj A) :=
    ∀ i (r : A.val.root = i), ∃ a : (V i).obj ⟨_,A.property,r⟩ ≅ T,
      FastIso a ∧ y.map a.hom ≫ e.hom = (j i).hom.app ⟨_,A.property,r⟩
  have r (A) : ∃ T e, R A T e := by
    exact ⟨_, (j A.val.root).app ⟨_,A.property,rfl⟩, by
      rintro _ rfl
      exact ⟨Iso.refl _, ⟨Del.id _,Del.id _⟩, by simp⟩⟩
  obtain ⟨Z,e,r,zi⟩ := represent y E R r
  choose a af ac using fun i (A : Subtype (Fixed q i)) =>
    r (widen (fixed_le q i) A) i A.property.2
  let U (i) : V i ≅ atRoot Z.wide i := NatIso.ofComponents (a i) (by
    intro A B f
    apply y.map_injective
    rw [Functor.map_comp,Functor.map_comp]
    apply (cancel_mono (e.hom.app (widen (fixed_le q i) B))).mp
    rw [Category.assoc, Category.assoc]
    calc
      _ = (V i ⋙ y).map f ≫ (j i).hom.app B := (y.map ((V i).map f)) ≫= ac i B
      _ = (j i).hom.app A ≫ (atRoot E.wide i).map f := (j i).hom.naturality f
      _ = (y.map (a i A).hom ≫ e.hom.app _) ≫ _ := (ac i A).symm =≫ _
      _ = _ := (Category.assoc ..).trans (_ ≫= (e.hom.naturality ((widenFunctor (fixed_le q i)).map f)).symm))
  refine timed_finish h t Z W pw U af ?_
  intro i A
  apply y.map_injective
  rw [Functor.map_comp]
  let B := widen (h.fixed i).incl A
  let A' := widen (fixed_le p i) A
  have m : y.map (Z.iso.hom.app A') = e.hom.app (widen h.incl A') ≫ E.iso.hom.app A' :=
    congrArg (fun z => z.hom.app A') zi
  exact (_ ≫= m).trans ((Category.assoc ..).symm.trans
    ((ac i B =≫ E.iso.hom.app A').trans (comm i A)))

variable [LinearOrder ι] [HasFastSums C] [HasFastSplitting C]

lemma timed_extension (t : Timed X) (s : ∀ i, Subdivision (t.fixed i))
    (a : ∀ i, AbsShrink (t.fixed i)) :
    Nonempty (TimedExtension X h.incl) :=
  h.timed_of_fixed t (fun i => (h.fixed i).additive_extension (s i) (a i))

end Span

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFastSums C] [HasFastSplitting C]
variable {X : Subtype p ⥤ C}

/-- Extension for the additive tests with delays. See `Span.fast12` and
`Fast12.fast13` for the tests retained on the extension. -/
lemma Fast12.exists_extension (a : Fast12 X ℓ bw) (hp : Stage b ℓ p) :
    Nonempty (TimedExtension X hp.valid) :=
  hp.span.timed_extension a.timed
    (fun i => (a.fixed i).toSubdivision) (fun i => (a.fixed i).shrink)

def Fast12.extension (a : Fast12 X ℓ bw) (hp : Stage b ℓ p) :
    TimedExtension X hp.valid :=
  Classical.choice (a.exists_extension hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
