import OAI.CategoryTheory.DG.DiagramLabelling

/-!
Unique extension of sections from nullary contexts determines comparison maps on label systems.
-/

/-! ## `DiagramLabelling` uniqueness by blank generation -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory ArrowUnit

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SplitDiagram J Type} {W : MorphismProperty (ActiveCat J)}

def UniqueNullaryExtension (L : SplitDiagram J Type) (W : MorphismProperty (ActiveCat J)) : Prop :=
  ∀ (F : L.activeCat.Elements ⥤ Type)
    (_ : ∀ ⦃x y : L.activeCat.Elements⦄ (f : x ⟶ y), W f.1 → Function.Bijective (F.map f))
    (s : ∀ x : L.activeCat.Elements, IsEmpty (Slot x.1.underlying) → F.obj x)
    (_ : ∀ ⦃x y : L.activeCat.Elements⦄ hx hy (f : x ⟶ y), F.map f (s x hx) = s y hy),
    ∃! t : ∀ x, F.obj x, (∀ x h, t x = s x h) ∧
      ∀ ⦃x y : L.activeCat.Elements⦄ (f : x ⟶ y), F.map f (t x) = t y

namespace UniqueNullaryExtension

lemma propagate (h : UniqueNullaryExtension L W) (P : L.activeCat.Elements → Prop)
    (blank : ∀ x : L.activeCat.Elements, IsEmpty (Slot x.1.underlying) → P x)
    (forward : ∀ ⦃x y : L.activeCat.Elements⦄ (_ : x ⟶ y), P x → P y)
    (back : ∀ ⦃x y : L.activeCat.Elements⦄ (f : x ⟶ y), W f.1 → P y → P x)
    (x : L.activeCat.Elements) : P x := by
  let F : L.activeCat.Elements ⥤ Type := {
    obj := fun y => PLift (P y)
    map := fun f => ↾(fun p => ⟨forward f p.down⟩)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  obtain ⟨t, _⟩ := h F
    (fun _ _ f w => ⟨(by rintro ⟨_⟩ ⟨_⟩ _; rfl), fun p => ⟨⟨back f w p.down⟩, rfl⟩⟩)
    (fun y e => ⟨blank y e⟩) (by intros; rfl)
  exact (t x).down

structure DetectsComparisons (Y : SplitDiagram J MarkedDG) (W : MorphismProperty (ActiveCat J)) :
    Prop where
  inert {x y : ActiveCat J} {f : x ⟶ y} : W f → Inert f.underlying
  fullyFaithful {x y x' y' : ActiveCat J} {f : x ⟶ y} {g : x' ⟶ y'}
    {p : x.underlying ⟶ x'.underlying} {q : y.underlying ⟶ y'.underlying} :
    Projects p → Projects q → f.underlying ≫ q = p ≫ g.underlying → W f →
      MarkedDG.QuasiFullyFaithful (Y.map g.active)

variable {Y : SplitDiagram J MarkedDG}

lemma DetectsComparisons.fullyFaithful_marked (r : DetectsComparisons Y W) {x y : ActiveCat J}
    {f : x ⟶ y} (w : W f) :
    MarkedDG.QuasiFullyFaithful (Y.map f.active) :=
  r.fullyFaithful (proj_id _) (proj_id _) (by simp) w

section
variable (s t : DiagramLabelling Y L)

abbrev ComparisonAt (x : L.activeCat.Elements) :=
  {p : ArrowUnit (Y.obj x.1.underlying).dg // RepresentsIso (s.mark _ x.2) (t.mark _ x.2) p}

variable {x y z : L.activeCat.Elements}

private lemma comparison_along (f : x ⟶ y) :
    RepresentsIso ((Y.map f.1.active).obj (s.mark _ x.2)) (s.mark _ y.2)
      (s.map f.1.active x.2) := by
  rw [← congrArg (s.mark _) f.2]
  exact s.representsIso_map ..

def transport (f : x ⟶ y) : ComparisonAt s t x ⟶ ComparisonAt s t y :=
  ↾(fun p => ⟨(s.map f.1.active x.2)⁻¹ * ((Y.map f.1.active).arrowUnit p.val *
    t.map f.1.active x.2),
    (comparison_along s f).inv.mul (((Y.map f.1.active).representsIso p.property).mul (comparison_along t f))⟩)

lemma transport_eq (f : x ⟶ y) (p : ComparisonAt s t x) (q : ComparisonAt s t y) :
    transport s t f p = q ↔
      s.map f.1.active x.2 * q.val =
        (Y.map f.1.active).arrowUnit p.val * t.map f.1.active x.2 := by
  rw [← Subtype.val_inj]
  exact (inv_mul_eq_iff_eq_mul).trans eq_comm

private lemma map_comp (f : x ⟶ y) (g : y ⟶ z) :
    s.map (f.1.active.comp g.1.active) x.2 =
      (Y.map g.1.active).arrowUnit (s.map f.1.active x.2) * s.map g.1.active y.2 := by
  rw [← congrArg (s.map g.1.active) f.2]
  exact s.map_comp ..

def comparisonFunctor : L.activeCat.Elements ⥤ Type where
  obj := ComparisonAt s t
  map := transport s t
  map_id x := by
    refine ConcreteCategory.hom_ext _ _ fun p => (transport_eq _ _ _ p p).mpr ?_
    change s.map (Active.id _) _ * _ =
      (Y.map (Active.id _)).arrowUnit _ * t.map (Active.id _) _
    rw [s.map_id, t.map_id, Y.map_id, MarkedDG.id_arrowUnit, mul_one, one_mul]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p => (transport_eq _ _ _ p _).mpr ?_
    have a := (transport_eq s t f p _).mp rfl
    have b := (transport_eq s t g (transport s t f p) _).mp rfl
    change s.map (f.1.active.comp g.1.active) _ * (transport s t g (transport s t f p)).val =
      (Y.map (f.1.active.comp g.1.active)).arrowUnit _ *
        t.map (f.1.active.comp g.1.active) _
    rw [map_comp s f g, map_comp t f g, Y.map_comp, MarkedDG.comp_arrowUnit,
      mul_assoc, b, ← mul_assoc, ← map_mul, a, map_mul, mul_assoc]

lemma bij_transport (f : x ⟶ y) (ff : MarkedDG.QuasiFullyFaithful (Y.map f.1.active)) :
    Function.Bijective (transport s t f) := by
  constructor
  · intro p q e
    exact Subtype.ext (ff.arrowUnit_inj p.property q.property
      (mul_right_cancel (mul_left_cancel (congrArg Subtype.val e))))
  · intro q
    obtain ⟨p, hp, e⟩ :=
      ff.arrowUnit_surj (((comparison_along s f).mul q.property).mul (comparison_along t f).inv)
    refine ⟨⟨p, hp⟩, (transport_eq _ _ _ _ q).mpr ?_⟩
    rw [show (Y.map f.1.active).arrowUnit _ = _ from e, inv_mul_cancel_right]

def AgreesAtNullary (hx : IsEmpty (Slot x.1.underlying)) (p : ComparisonAt s t x) : Prop :=
  (Y.unit hx).hom.arrowUnit p.val * t.unit hx x.2 = s.unit hx x.2

lemma agreesAtNullary_unique (hx : IsEmpty (Slot x.1.underlying)) :
    ∃! p : ComparisonAt s t x, AgreesAtNullary s t hx p := by
  have ff := MarkedDG.qff_of_iso (Y.unit hx).hom
  obtain ⟨p, hp, e⟩ :=
    ff.arrowUnit_surj ((s.representsIso_unit hx x.2).mul (t.representsIso_unit hx x.2).inv)
  have d : (Y.unit hx).hom.arrowUnit p * t.unit hx x.2 = s.unit hx x.2 := by rw [e,inv_mul_cancel_right]
  exact ⟨⟨p, hp⟩, d, fun q h => Subtype.ext
    (ff.arrowUnit_inj q.property hp (mul_right_cancel (Eq.trans h d.symm)))⟩

lemma agreesAtNullary_natural (f : x ⟶ y)
    (hx : IsEmpty (Slot x.1.underlying)) (hy : IsEmpty (Slot y.1.underlying))
    (p : ComparisonAt s t x) (q : ComparisonAt s t y)
    (hp : AgreesAtNullary s t hx p) (hq : AgreesAtNullary s t hy q) :
    transport s t f p = q := by

  have inj : Function.Injective (Y.unit hy).hom.arrowUnit := by
    intro a b d
    have := congrArg (Y.unit hy).inv.arrowUnit d
    rwa [← MarkedDG.comp_arrowUnit, ← MarkedDG.comp_arrowUnit,
      Iso.hom_inv_id, MarkedDG.id_arrowUnit, MarkedDG.id_arrowUnit] at this
  have unit (u : DiagramLabelling Y L) :
      (Y.unit hy).hom.arrowUnit (u.map f.1.active x.2) * u.unit hy y.2 =
        u.unit hx x.2 := by
    rw [← congrArg (u.unit hy) f.2]; exact u.unit_natural ..
  apply (transport_eq ..).mpr
  apply inj
  apply mul_right_cancel (b := t.unit hy y.2)
  unfold AgreesAtNullary at hp hq
  rw [map_mul, map_mul, mul_assoc, hq, unit, mul_assoc, unit,
    ← MarkedDG.comp_arrowUnit, Y.unit_natural f.1.active hx hy, hp]

structure Compatible (p : ∀ x, ComparisonAt s t x) : Prop where
  agreesAtNullary (x : _) (h : _) : AgreesAtNullary s t h (p x)
  along ⦃x y : L.activeCat.Elements⦄ (f : x ⟶ y) : transport s t f (p x) = p y

lemma compatible_unique (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W) :
    ∃! p, Compatible s t p := by
  choose a ha using fun (x : L.activeCat.Elements) hx => (agreesAtNullary_unique s t (x := x) hx).exists
  have u := h (comparisonFunctor s t)
    (fun _ _ f w => bij_transport s t f (r.fullyFaithful_marked w)) a
    (fun _ _ hx hy f => agreesAtNullary_natural s t f hx hy _ _ (ha _ _) (ha _ _))
  obtain ⟨p, pb, pn⟩ := u.exists
  have pc : Compatible s t p := ⟨fun x hx => by rw [pb x hx]; exact ha .., pn⟩
  refine ⟨p, pc, fun q qc => u.unique ⟨fun x hx => ?_, qc.along⟩ ⟨pb, pn⟩⟩
  exact (agreesAtNullary_unique s t hx).unique (qc.agreesAtNullary x hx) (ha x hx)

abbrev VerticalHom := s.Hom t (𝟙 Y) (𝟙 L)

def components (a : VerticalHom s t) (x : L.activeCat.Elements) : ComparisonAt s t x :=
  ⟨a.arrowUnit _ x.2, a.representsIso _ x.2⟩

lemma compatible_components (a : VerticalHom s t) : Compatible s t (components s t a) where
  agreesAtNullary x hx := a.unit hx _
  along {x y} f := by
    apply (transport_eq ..).mpr
    change s.map f.1.active x.2 * a.arrowUnit _ y.2 = _
    rw [← congrArg (a.arrowUnit _) f.2, ← MarkedDG.id_arrowUnit (s.map f.1.active x.2)]
    exact a.natural ..

lemma verticalHom_unique (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W)
    (a b : VerticalHom s t) :
    a = b := by
  have e := (compatible_unique s t h r).unique (compatible_components s t a)
    (compatible_components s t b)
  exact DiagramLabelling.Hom.ext fun x z => congrArg
    (fun p => (p (L.activeCat.elementsMk ⟨x⟩ z)).val) e

end

section
variable {A B C : LabelledDG} {f g : A ⟶ B}

/-- Precomposition just moves the test point, if base maps agree. -/
private lemma pre (e : f.base = g.base) (k : C ⟶ A) (z) :
    (k ≫ f).arrowUnit z = (k ≫ g).arrowUnit z ↔ f.arrowUnit (k.label z) =
      g.arrowUnit (k.label z) := by
  rw [LabelledDG.comp_arrowUnit, LabelledDG.comp_arrowUnit, e, mul_right_inj]

private lemma post (d : f.label = g.label) (k : B ⟶ C) {z}
    (h : f.arrowUnit z = g.arrowUnit z) : (f ≫ k).arrowUnit z = (g ≫ k).arrowUnit z := by
  rw [LabelledDG.comp_arrowUnit, LabelledDG.comp_arrowUnit, d, h]

private lemma cancel (e : f.base = g.base) (d : f.label = g.label)
    (k : B ⟶ C) (ff : MarkedDG.QuasiFullyFaithful k.base) {z}
    (h : (f ≫ k).arrowUnit z = (g ≫ k).arrowUnit z) : f.arrowUnit z = g.arrowUnit z := by
  rw [LabelledDG.comp_arrowUnit, LabelledDG.comp_arrowUnit, d] at h
  apply ff.arrowUnit_inj (f.representsIso z) _ (mul_right_cancel h)
  rw [d, e]
  exact g.representsIso z

end

namespace Compatible

variable {s t : DiagramLabelling Y L} {p : ∀ x, ComparisonAt s t x}

variable (p) in
def app (i : J) : s.total.obj i ⟶ t.total.obj i :=
  ⟨𝟙 _, 𝟙 _, fun z => (p (L.activeCat.elementsMk ⟨i⟩ z)).val,
      fun z => (p (L.activeCat.elementsMk ⟨i⟩ z)).property⟩

variable {i j a b : J} (hp : Compatible s t p)

include hp in
lemma unit (e : IsEmpty (Slot i)) :
    app p i ≫ (t.total.unit e).hom = (s.total.unit e).hom :=
  LabelledDG.hom_ext (id_comp _) rfl fun z => hp.agreesAtNullary (L.activeCat.elementsMk ⟨i⟩ z) e

include hp in
lemma natural {f : i ⟶ j} (hf : Active f) :
    s.total.map hf ≫ app p j = app p i ≫ t.total.map hf :=
  LabelledDG.hom_ext ((comp_id _).trans (id_comp _).symm) rfl fun z => by
    change (𝟙 (Y.obj j) : Y.obj j ⟶ _).arrowUnit (s.map hf z) * _ = _
    rw [MarkedDG.id_arrowUnit]
    let x : L.activeCat.Elements := (L.activeCat.elementsMk ⟨i⟩ z)
    let y : L.activeCat.Elements := L.activeCat.elementsMk ⟨j⟩ (L.map hf z)
    let g : x ⟶ y := ⟨⟨f, hf⟩, rfl⟩
    exact (transport_eq s t g ..).mp (hp.along g)

section
variable {u : i ⟶ a} {v : i ⟶ b} (p)

def lhs (c : Cuts u v) := app p i ≫ t.total.split c

def rhs (c : Cuts u v) := s.total.split c ≫ (app p a ⊗ₘ app p b)

lemma base_eq (c : Cuts u v) : (lhs p c).base = (rhs p c).base := by
  change 𝟙 _ ≫ Y.split c = Y.split c ≫ (𝟙 _ ⊗ₘ 𝟙 _)
  rw [id_comp, id_tensorHom_id, comp_id]

lemma label_eq (c : Cuts u v) : (lhs p c).label = (rhs p c).label := rfl

def RespectsCut (c : Cuts u v) (z : L.obj i) : Prop :=
  (lhs p c).arrowUnit z = (rhs p c).arrowUnit z

end

variable (p) in
def RespectsSplits (i : J) (z : L.obj i) : Prop :=
  ∀ ⦃a b : J⦄ {u : i ⟶ a} {v : i ⟶ b} (c : Cuts u v), RespectsCut p c z

include hp

lemma blank (e : IsEmpty (Slot i)) (z) : RespectsSplits p i z := by
  intro a b u v c
  have ea := (HasProjections.proj_inert c.fst).arity_le
  rw [arity_eq_zero.mpr e, Nat.le_zero, arity_eq_zero] at ea
  obtain ⟨eq, he⟩ := HasProjections.proj_unique c.snd (proj_id i)
    ((active_iff_live.mp (Active.of_isEmpty e)).trans (live_id i).symm)
  subst b
  have hv : v = 𝟙 i := by simpa using he
  have eq : lhs p c = rhs p c := by
    unfold lhs rhs
    rw [← cancel_mono ((t.total.unit ea).hom ▷ t.total.obj i),
      assoc, t.total.cons c hv,
      assoc, tensorHom_comp_whiskerRight, hp.unit,
      tensorHom_def, ← assoc (s.total.split c), s.total.cons c hv, leftUnitor_inv_naturality]
  exact congrArg (fun f => f.arrowUnit z) eq

lemma cut_naturality {a' b' : J} {u : i ⟶ a} {v : i ⟶ b} {u' : j ⟶ a'} {v' : j ⟶ b'}
    (c : Cuts u v) (d : Cuts u' v') {f : i ⟶ j} {l : a ⟶ a'} {r : b ⟶ b'}
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ u' = u ≫ l) (er : f ≫ v' = v ≫ r) (z : L.obj i) :
    RespectsCut p d (L.map hf z) ↔
      (lhs p c ≫ (t.total.map hl ⊗ₘ t.total.map hr)).arrowUnit z =
      (rhs p c ≫ (t.total.map hl ⊗ₘ t.total.map hr)).arrowUnit z := by
  have e : s.total.map hf ≫ lhs p d =
      lhs p c ≫ (t.total.map hl ⊗ₘ t.total.map hr) := by
    unfold lhs
    rw [← assoc, hp.natural, assoc, assoc, t.total.natural c d hf hl hr el er]
  have e' : s.total.map hf ≫ rhs p d =
      rhs p c ≫ (t.total.map hl ⊗ₘ t.total.map hr) := by
    unfold rhs
    rw [← assoc, s.total.natural c d hf hl hr el er, assoc, assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp.natural, hp.natural]
  rw [← e, ← e', pre (base_eq ..)]
  exact Iff.rfl

lemma forward {f : i ⟶ j} (hf : Active f) (z) (h : RespectsSplits p i z) :
    RespectsSplits p j (L.map hf z) := by
  intro a b u v d
  let P : (PreservesSlots.id J).LiftedProjection hf d.fst := default
  let Q : (PreservesSlots.id J).LiftedProjection hf d.snd := default
  exact (hp.cut_naturality (P.cuts Q d) d hf P.active Q.active P.w.symm Q.w.symm z).mpr
    (post (label_eq ..) _ (h _))

-- Lift a projection on the source when slots map bijectively.
omit hp in
private lemma slot {f : i ⟶ j} (hf : Inert f)
    {u : i ⟶ a} (hu : Projects u) (af : Active f) :
    ∃ (a' : J) (u' : j ⟶ a') (l : a ⟶ a'),
      Projects u' ∧ Active l ∧ f ≫ u' = u ≫ l := by
  obtain ⟨a',u',hu',e⟩ := HasProjections.proj_exists j {t | (hf.equiv.symm t).val ∈ live u}
  have live_eq : live (f ≫ u') = live u := by
    ext s
    rw [mem_live_comp (hf.slotMap_equiv ⟨s, af s⟩), e]
    simp
  obtain ⟨k, w, l, hw, hl, e'⟩ := HasProjections.factor (f ≫ u')
  rw [← e', hl.live_comp] at live_eq
  obtain ⟨eq, he⟩ := HasProjections.proj_unique hw hu live_eq
  subst k
  have : w = u := by simpa using he
  exact ⟨a', u', l, hu', hl, by rw [← e', this]⟩

lemma back {x y : ActiveCat J} {f : x ⟶ y} (h : W f) (R : DetectsComparisons Y W)
    (z) (k : RespectsSplits p y.underlying (L.map f.active z)) :
      RespectsSplits p x.underlying z := by
  intro a b u v c
  have hf := R.inert h
  obtain ⟨a', u', l, hu', hl, el⟩ := slot hf c.fst f.active
  obtain ⟨b', v', r, hv', hr, er⟩ := slot hf c.snd f.active
  have d : Cuts u' v' := by
    refine ⟨hu', hv', ?_⟩
    ext i
    obtain ⟨j, hj⟩ := (hf i).exists
    rw [Set.mem_compl_iff, ← mem_live_comp hj, ← mem_live_comp hj,
        er, el, hr.live_comp, hl.live_comp, c.compl]
    exact Iff.rfl
  have Lff := R.fullyFaithful (g := (⟨l, hl⟩ : (⟨a⟩ : ActiveCat J) ⟶ ⟨a'⟩)) c.fst hu' el h
  have Rff := R.fullyFaithful (g := (⟨r, hr⟩ : (⟨b⟩ : ActiveCat J) ⟶ ⟨b'⟩)) c.snd hv' er h
  exact cancel (base_eq p c) (label_eq ..) (t.total.map hl ⊗ₘ t.total.map hr)
    (Lff.tensor Rff) ((hp.cut_naturality c d f.active hl hr el er z).mp (k d))

lemma respectsSplits (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W) (i : J) (z) :
    RespectsSplits p i z := by
  refine h.propagate (fun x => RespectsSplits p x.1.underlying x.2)
    (fun _ e => hp.blank e _) ?_ ?_ (L.activeCat.elementsMk ⟨i⟩ z)
  · intro x y f a
    rw [← f.2]
    exact hp.forward f.1.active x.2 a
  · intro x y f w b
    rw [← f.2] at b
    exact hp.back w r _ b

lemma split (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W)
    {u : i ⟶ a} {v : i ⟶ b} (c : Cuts u v) :
    lhs p c = rhs p c :=
  LabelledDG.hom_ext (base_eq p c) (label_eq ..) fun z => hp.respectsSplits h r i z c

end Compatible

lemma verticalHom (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W)
    (s t : DiagramLabelling Y L) :
    Nonempty (Unique (VerticalHom s t)) := by
  obtain ⟨p, hp⟩ := (compatible_unique s t h r).exists
  let a : VerticalHom s t := DiagramLabelling.Hom.of
    ⟨Compatible.app p, hp.natural, hp.unit, hp.split h r⟩ rfl
  exact ⟨⟨⟨a⟩, fun b => verticalHom_unique s t h r b a⟩⟩

private lemma via_bij {A B : Type*} (h : Nonempty (Unique A)) {f : A → B}
    (b : Function.Bijective f) : Nonempty (Unique B) := by
  obtain ⟨u⟩ := h
  refine ⟨⟨⟨f u.default⟩, fun x => ?_⟩⟩
  obtain ⟨y, rfl⟩ := b.2 x
  exact congrArg f (u.uniq y)

lemma labellingHom_unique (h : UniqueNullaryExtension L W) (r : DetectsComparisons Y W)
    {X : SplitDiagram J MarkedDG} {M : SplitDiagram J Type}
    (s : DiagramLabelling X L) (t : DiagramLabelling Y M) (f : X ⟶ Y) (g : L ⟶ M) :
    Nonempty (Unique (s.Hom t f g)) :=
  via_bij (via_bij (h.verticalHom r (s.push f) (t.reindex g))
    ((t.fromReindex g).post_bij (DiagramLabelling.qff_id Y) (id_comp _) (id_comp _)))
    ((s.toPush f).pre_bij (DiagramLabelling.bij_id L) (comp_id _) (id_comp _))

end UniqueNullaryExtension

end

end OAI.CategoryTheory.DG
