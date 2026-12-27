module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Furled

open SharedCat _root_.HomologicalComplex HomologicalComplex

variable [Abelian C]

section
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : D ⥤ CochainComplex C ℤ)

/-- Epic with F-fiber acyclic in positive degrees. -/
structure Good {A B : D} (f : A ⟶ B) : Prop where
  epi : Epi f
  fiber (n : ℤ) : 0 < n →
    Epi (homologyMap (F.map f) (n-1)) ∧ Mono (homologyMap (F.map f) n)


variable {F} {A B B' E : D}

omit [Abelian D] in
lemma Good.comp {f : A ⟶ B} {g : B ⟶ E} (h : Good F f) (k : Good F g) :
    Good F (f ≫ g) where
  epi := by
    have := h.epi; have := k.epi
    infer_instance
  fiber n hn := by
    obtain ⟨_,_⟩ := h.fiber n hn
    obtain ⟨_,_⟩ := k.fiber n hn
    simp only [F.map_comp,homologyMap_comp]
    constructor <;> infer_instance

lemma Good.pullback [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {f : A ⟶ B} {g : A ⟶ B'} {r : B ⟶ E} {s : B' ⟶ E}
    (h : Good F s) (k : IsPullback f g r s) : Good F f := by
  have := h.epi
  have t : Epi f := Abelian.epi_fst_of_isLimit _ _ k.isLimit
  refine ⟨t,fun n hn => ?_⟩
  rw [← ((IsSES.kernel f).map F).les.exactAt₁_iff]
  have := isIso_kernel_map_of_isPullback k
  exact ((((IsSES.kernel s).map F).les.exactAt₁_iff n).mpr (h.fiber n hn)).of_iso
    (F.mapIso (asIso (kernel.map _ _ _ _ k.w)).symm)

lemma Good.zero [F.PreservesZeroMorphisms] {f : A ⟶ B} (h : Good F f)
    (k : IsZero B) (n : ℤ) (hn : 0 < n) : (F.obj A).ExactAt n := by
  rw [exactAt_iff_isZero_homology]
  have := (h.fiber n hn).2
  exact IsZero.of_mono (homologyMap (F.map f) n)
    ((homologyFunctor C _ n).map_isZero (F.map_isZero k))

end

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable [LinearOrder ι] {J s : Finset ι} {i : ι} {ℓ : ℝ}
variable {X : Subtype p ⥤ C} (d : Cuff b p i J)

/-- Acyclicity at a stage of the induction. -/
def SlackTest (X : Subtype p ⥤ C) (ℓ : ℝ) (s : Finset ι) :=
  ∀ ⦃J⦄ (e : Shrinking p J), Slack ℓ s e.base →
    ∀ n : ℤ, 0 < n → ((cubeFr J).cochain (e.diagram X)).ExactAt n

lemma SlackTest.single (k : SlackTest X ℓ s) {A B}
    (h : Single A.val B.val i) (t : Slack ℓ s A.val) (f : A ⟶ B) :
    Epi (X.map f) := by
  refine h.by_cube (fun A _ g => Slack ℓ s A.val → Epi (X.map g)) ?_ f t
  intro e r
  apply CubeFr.epi_of_exact i (e.diagram X)
  apply k e _ 1 (by decide)
  change Slack _ _ (e.base.shrink e.w ∅) at r
  simpa using r

def Works (X : Subtype p ⥤ C) {u v : d.Knob} (h : v ≤ u) : Prop :=
  Good (cubeFr J).cochainFunctor (Functor.whiskerRight (d.turn h) X)

/-- The cellular complex of a bracket is the fiber in the new direction. -/
lemma bracket_iff {u v : d.Knob} (h : v ≤ u) (n) :
    ((cubeFr (insert i J)).cochain ((d.bracket h).diagram X)).ExactAt n ↔
      let f := (cubeFr J).cochainFunctor.map (Functor.whiskerRight (d.turn h) X)
      Epi (homologyMap f (n-1)) ∧ Mono (homologyMap f n) := by
  let e := d.bracket h
  let s := d.slice.direction
  suffices ∀ a b, s.lo e.stars = a → s.hi e.stars = b → ∀ t : a ⟶ b,
      ((cubeFr (insert i J)).cochain (e.diagram X)).ExactAt n ↔
        let f := (cubeFr J).cochainFunctor.map (Functor.whiskerRight t X)
        Epi (homologyMap f (n-1)) ∧ Mono (homologyMap f n) from
    this _ _ (d.bracket_lo h) (d.bracket_hi h) (d.turn h)
  rintro _ _ rfl rfl t
  rw [show t = s.transition e.stars by ext; rfl]
  exact s.cochain_exactAt_iff (e.diagram X) n

lemma works (pos : 0 < ℓ) (hx : Subdivision X) (k : SlackTest X ℓ s)
    (sl : Slack ℓ (insert i s) d.e.base) :
    ∀ (u v : d.Knob) (h : v ≤ u), Works d X h := by
  refine Shade.induction pos _ ?_ ?_ ?_
  · intro u v h sh
    let e := d.bracket h
    have t := d.slack sl h sh
    constructor
    · refine (NatTrans.epi_iff_epi_app _).mpr ?_
      intro j
      refine k.single (d.single h j) ?_ ((d.turn h).app j)
      rw [← d.bracket_bottom h j]
      exact t.trim (e.base.trim_shrink e.le _)
    · intro n hn
      exact (bracket_iff d h n).mp (k e t n hn)
  · intro u m v l r a b
    have f : Functor.whiskerRight (d.turn (r.trans l)) X =
        Functor.whiskerRight (d.turn l) X ≫ Functor.whiskerRight (d.turn r) X := by
      ext j; exact X.map_comp ((d.turn l).app j) ((d.turn r).app j)
    unfold Works
    rw [f]
    exact Good.comp a b
  · intro u v a b c t
    refine Good.pullback t
      (g := Functor.whiskerRight (d.turn (c.right : a ≤ u)) X)
      (r := Functor.whiskerRight (d.turn (c.ml : b ≤ v)) X)
      (IsPullback.of_forall_isPullback_app ?_)
    intro j
    exact (d.like c j).pb hx _ _ _ _

lemma inactive (pos : 0 < ℓ) (hx : Subdivision X) (k : SlackTest X ℓ s)
    (sl : Slack ℓ (insert i s) d.e.base) (n) (hn : 0 < n) :
    ((cubeFr J).cochain (d.e.diagram X)).ExactAt n := by
  have h : d.low ≤ d.high := fun _ => Window.zero_le _
  unfold Shrinking.diagram
  rw [← d.row_high]
  exact Good.zero (works d pos hx k sl _ _ h)
    ((Functor.isZero_iff _).mpr fun j => hx.empty _ (d.empty_low j)) n hn

lemma step (hp : Habitat b p) (pos : 0 < ℓ) (hx : Subdivision X)
    (k : SlackTest X ℓ s) : SlackTest X ℓ (insert i s) := by
  intro J e sl n hn
  by_cases hi : e.base.Leaf i
  · by_cases j : i ∈ J
    · obtain ⟨t,nt,rfl⟩ : ∃ t, i ∉ t ∧ insert i t = J :=
        ⟨_, Finset.notMem_erase _ _, Finset.insert_erase j⟩
      obtain ⟨d,v,h,g,rfl⟩ := Cuff.active hp nt e
      have y := works d pos hx k (g.symm ▸ sl) _ _ h
      exact (bracket_iff d h n).mpr (Good.fiber y n hn)
    · exact inactive ⟨e,hp,j,hi⟩ pos hx k sl n hn
  · exact k e (sl.reduce (fun t => (hi t).elim)) n hn

lemma extend (hp : Habitat b p) (pos : 0 < ℓ) (hx : Subdivision X)
    (k : SlackTest X ℓ ∅) : AcyclicShrink X := by
  have h (s) : SlackTest X ℓ s := by
    induction s using Finset.induction with
    | empty => exact k
    | insert _ _ _ ih => exact step hp pos hx ih
  exact fun _ e => h _ e (.all _ _)

end Furled

namespace Proof

variable [LinearOrder ι] [Abelian C] {ℓ : ℝ} {X : Subtype p ⥤ C}

lemma span_shrink (h : Span b p q ℓ) (s : AcyclicShrink X) (E : Extension X h.incl) :
    AcyclicShrink E.wide ∧ EpicShrink E.wide := by
  suffices AcyclicShrink E.wide from ⟨this,this.epic h.large E.subdiv.empty⟩
  refine Furled.extend h.large h.pos E.subdiv ?_
  intro J e k
  exact s.transport E.iso.symm { e with
    good := fun t a => h.cover (e.good t a)
      ((k.trim (e.base.trim_shrink e.le t)).short (h.large.valid _ (e.good t a))) }

lemma shrink_extend (h : AcyclicShrink X) (hp : Domain b p) (E : Extension X hp.valid) :
    AcyclicShrink E.wide ∧ EpicShrink E.wide := by
  obtain ⟨_,s⟩ := hp
  exact span_shrink s.span h E

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
