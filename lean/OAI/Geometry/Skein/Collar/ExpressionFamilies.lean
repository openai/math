import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
Prism families of collar expressions pull back along changes of color and specialize to ordinary
placements at a point.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG

variable {ι κ μ : Type}
variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
  {c : κ → BoundaryColor h}

open _root_.CategoryTheory

variable {P Q : Topology.Prism}

structure PiecewiseActive (r : P → ActivePlacement a b) : Prop where
  equivalent (p q) : (r p).Equivalent (r q)
  strokes (i : ι) : PiecewiseEmbedding (X := P.s) fun p => (r p).embeddings i

lemma PiecewiseActive.const (r : ActivePlacement a b) : PiecewiseActive (P := P) fun _ => r :=
  ⟨fun _ _ => .refl _, fun _ => .const _⟩

lemma PiecewiseActive.pull {r : P → ActivePlacement a b} (hr : PiecewiseActive r) (e : Q ⟶ P) :
    PiecewiseActive (P := Q) fun q => r (e q) :=
  ⟨fun _ _ => hr.equivalent _ _, fun i => (hr.strokes i).reindex (Topology.Prism.piecewiseLinear e)⟩

lemma PiecewiseActive.cast {a' : ι → BoundaryColor h} {r : P → ActivePlacement a b}
    (hr : PiecewiseActive r)
    (e : ∀ i, a i = a' i) : PiecewiseActive (P := P) fun q => ActivePlacement.cast (r q) e := by
  cases funext e; exact hr

namespace Expression

def SmoothlyRealizable (t : P → Expression a b) :=
  ∃ (L : InputLabels h ι) (p : P → LabeledPlacement a b L),
    PiecewiseActive p ∧ t = fun x => ofPresentation (p x)

lemma SmoothlyRealizable.const (t : Expression a b) : SmoothlyRealizable (P := P) fun _ => t := by
  obtain ⟨_, _, rfl⟩ := t.exists_labeledPlacement
  exact ⟨_, _, .const _, rfl⟩

namespace SmoothlyRealizable
variable {t : P → Expression a b}

lemma erase (ht : SmoothlyRealizable t) (x y : P) : (t x).erase = (t y).erase := by
  obtain ⟨_, p, h, rfl⟩ := ht
  exact Expression.erase_eq.mpr ⟨_, _, _, rfl, rfl, h.equivalent x y⟩

lemma pull (ht : SmoothlyRealizable t) (e : Q ⟶ P) :
    SmoothlyRealizable (P := Q) fun x => t (e x) := by
  obtain ⟨_, p, h, rfl⟩ := ht
  exact ⟨_, _, h.pull e, rfl⟩

lemma sub (ht : SmoothlyRealizable t) (f : ∀ _ : P, ∀ i, Expression c (a i))
    (hf : ∀ x, disjointUses (f x)) (h : ∀ i, SmoothlyRealizable (P := P) fun x => f x i) :
    SmoothlyRealizable (P := P) fun x => (t x).sub (f x) (hf x) := by
  obtain ⟨L, p, hp, rfl⟩ := ht
  have h' l : SmoothlyRealizable (P := P) fun x => bind (f x) l := by
    cases l
    · exact h _
    · exact SmoothlyRealizable.const _
  choose J q hq eq using fun k => h' (L.label k)
  let e x k := congrFun (eq k) x
  refine ⟨graftList (hf P.point) (fun k => q k P.point) (e P.point),
    fun x => graft (p x) (hf x) (fun k => q k x) (e x),
    ⟨?_, ?_⟩,
    funext fun x => (expose_graft (p x) (hf x) (fun k => q k x) (e x)).symm⟩
  · intro x y
    exact CompatibleEmbeddings.Equivalent.subst sigma_split (hp.equivalent ..)
      (fun k => (hq k).equivalent x y)

  · rintro ⟨k, j⟩
    have ee (x) :
        (graft (p x) (hf x) (fun k => q k x) (e x)).embeddings ⟨k, j⟩ =
          ((q k x).embeddings j).seq ((p x).embeddings k) :=
      (p x).subst_g (fun x : Sigma (fun k => (J k).Index) => (inputColor c ((J x.1).label x.2)).boundaryData)
        sigma_split (fun k => q k x) k j
    simp_rw [ee]
    exact ((hq k).strokes j).seq (hp.strokes k)

lemma representative (ht : SmoothlyRealizable t) (r : κ → ι) (hr : Injective r) (x : P)
    (h : (t x).used ⊆ range r) :
    ∃ u : P → Expression (a ∘ r) b, SmoothlyRealizable u ∧ ∀ x, raise a r hr (u x) = t x := by
  obtain ⟨_, p, hp, rfl⟩ := ht
  obtain ⟨d⟩ := exists_narrow (p x) h
  exact ⟨fun x => ofPresentation (d.map (p x)),
    ⟨_, _, hp.cast d.eq_inputColor, rfl⟩, fun x => d.expose_map hr (p x)⟩

end SmoothlyRealizable
end Expression

/-- `GeometricColor` term in a piecewise family. -/
structure ExpressionFamily (P : Topology.Prism) (a : ι → BoundaryColor h)
    (b : BoundaryColor h) where
  erase : PlacementClass a b
  expressionAt : P → Expression a b
  smoothlyRealizable : Expression.SmoothlyRealizable expressionAt
  erase_at (x) : (expressionAt x).erase = erase

namespace ExpressionFamily

abbrev used (t : ExpressionFamily P a b) := t.erase.used

lemma ext {t u : ExpressionFamily P a b} (h : ∀ x, t.expressionAt x = u.expressionAt x) :
    t = u := by
  have : t.erase = u.erase := by rw [← t.erase_at P.point, ← u.erase_at P.point,h]
  have := funext h
  cases t; cases u; congr

lemma used_at (t : ExpressionFamily P a b) (x : P) :
    (t.expressionAt x).used = t.used := congrArg PlacementClass.used (t.erase_at x)

def fromSmoothlyRealizable (t : P → Expression a b) (h : Expression.SmoothlyRealizable t) :
    ExpressionFamily P a b where
  expressionAt := t
  smoothlyRealizable := h
  erase := (t P.point).erase
  erase_at x := h.erase x _

def const (P : Topology.Prism) (t : Expression a b) : ExpressionFamily P a b :=
  fromSmoothlyRealizable _ (.const t)

def pull (t : ExpressionFamily P a b) (e : Q ⟶ P) : ExpressionFamily Q a b where
  erase := t.erase
  expressionAt x := t.expressionAt (e x)
  smoothlyRealizable := t.smoothlyRealizable.pull e
  erase_at _ := t.erase_at _

def var (P : Topology.Prism) (a : ι → BoundaryColor h) (i) : ExpressionFamily P a (a i) :=
  const P (Expression.var a i)

abbrev disjointUses (f : ∀ i, ExpressionFamily P c (a i)) := DisjointSupports fun i => (f i).used

lemma disjointUses_at {f : ∀ i, ExpressionFamily P c (a i)} (hf : disjointUses f) (x : P) :
    Expression.disjointUses fun i => (f i).expressionAt x := by
  unfold Expression.disjointUses
  simpa only [used_at]

def sub (t : ExpressionFamily P a b) (f : ∀ i, ExpressionFamily P c (a i)) (hf : disjointUses f) :
    ExpressionFamily P c b where
  erase := t.erase.sub (fun i => (f i).erase) hf
  expressionAt x := (t.expressionAt x).sub (fun i => (f i).expressionAt x) (disjointUses_at hf x)
  smoothlyRealizable := t.smoothlyRealizable.sub _ _ fun i => (f i).smoothlyRealizable
  erase_at x := by
    rw [← PlacementClass.sub_erase, t.erase_at]
    congr 1
    exact funext fun i => (f i).erase_at x

lemma representative (r : κ → ι) (hr : Injective r) (t : ExpressionFamily P a b)
    (h : t.used ⊆ range r) (k) :
    ∃! u : ExpressionFamily P (a ∘ r) b, u.sub (fun i => var P a (r i)) k = t := by
  obtain ⟨u, hu, e⟩ := t.smoothlyRealizable.representative r hr P.point (by rwa [used_at])
  refine ⟨fromSmoothlyRealizable u hu, ext e, fun v hv => ext fun x => Expression.raise_inj a r hr
      ?_⟩

  exact (congrArg (fun t => t.expressionAt x) hv).trans (e x).symm

end ExpressionFamily

structure FamilyColor (h : PhaseMode) (p : Topology.Prismᵒᵖ) where
  boundaryColor : BoundaryColor h

instance (p : Topology.Prismᵒᵖ) : SubstitutionSystem (FamilyColor h p) where
  Term x c := ExpressionFamily p.unop (FamilyColor.boundaryColor ∘ x.color) c.boundaryColor
  used := ExpressionFamily.used
  var _ := ExpressionFamily.var _ _
  sub := ExpressionFamily.sub
  used_var _ _ := Expression.used_var ..
  used_sub t f h := PlacementClass.used_sub t.erase (fun i => (f i).erase) h
  var_sub i f hf := ExpressionFamily.ext fun x =>
    Expression.one_sub (fun i => (f i).expressionAt x) (ExpressionFamily.disjointUses_at hf x) (.v i)
  sub_vars t hf := ExpressionFamily.ext fun x => (t.expressionAt x).sub_var (ExpressionFamily.disjointUses_at hf x)
  sub_sub t _ hf _ hg hk := ExpressionFamily.ext fun x =>
    (t.expressionAt x).sub_sub _ (ExpressionFamily.disjointUses_at hf x) _ (ExpressionFamily.disjointUses_at hg x) (ExpressionFamily.disjointUses_at hk x)
  restrictSupport _ _ r hr _ := ExpressionFamily.representative r hr

instance : IndexedSubstitution (FamilyColor h) where
  carry _ b := ⟨b.boundaryColor⟩
  rename f := {
    term t := ExpressionFamily.pull t f.unop
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

instance : IndexedSubstitution (fun _ : Topology.Prismᵒᵖ => BoundaryColor h) :=
  ConstantIndex.indexedSubstitution _ _

def eraseFamilyColor (h : PhaseMode) :
    IndexedSubstitution.Map (FamilyColor h) (fun _ => BoundaryColor h) (𝟭 _) where
  send _ := FamilyColor.boundaryColor
  map _ := {
    term := ExpressionFamily.erase
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def forgetGeometry (h : PhaseMode) : TotalContext (FamilyColor h) ⥤ TermContext (BoundaryColor h) :=
  (eraseFamilyColor h).totalMap ⋙ ConstantIndex.drop Topology.Prismᵒᵖ
    (TermContext (BoundaryColor h))

lemma tight_forgetGeometry (h : PhaseMode) : PreservesSlots (forgetGeometry h) :=
  (eraseFamilyColor h).strictOnSlots.preservesSlots.comp
    (ConstantIndex.strictOnSlots _ _).preservesSlots

def atPoint (h : PhaseMode) (p : Topology.Prismᵒᵖ) :
    SubstitutionMap (fun b : GeometricColor h => (⟨b.boundaryColor⟩ : FamilyColor h p)) where
  term t := ExpressionFamily.const p.unop t
  support _ := rfl
  variable_eq _ _ := rfl
  substitution _ _ _ _ := ExpressionFamily.ext fun _ => rfl

def constantFamily (h : PhaseMode) (p : Topology.Prismᵒᵖ) :
    TermContext (GeometricColor h) ⥤ TotalContext (FamilyColor h) :=
  (atPoint h p).raw ⋙ Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (FamilyColor h)) p

lemma tight_constantFamily (h : PhaseMode) (p : Topology.Prismᵒᵖ) :
    PreservesSlots (constantFamily h p) :=
  (atPoint h p).preservesSlots_raw.comp (Grothendieck.strictOnSlots_fiberInclusion
      (IndexedSubstitution.indexedCat (FamilyColor h)) p).preservesSlots

private lemma placement_fix (f : P → Placement a b) (s : Set ι)
    (h : ∀ p, (f p).used = s) :
    ∃ g : P → ActivePlacement (fun i : s => a i) b, f = fun p => ⟨s, g p⟩ := by
  have each (p) : ∃ r, f p = (⟨s, r⟩ : Placement a b) := by
    have := h p
    subst s
    exact ⟨_, rfl⟩
  choose g e using each
  exact ⟨g, funext e⟩

lemma Expression.SmoothlyRealizable.placement [Finite ι] (f : P → Placement a b)
    (same : ∀ p q, (f p).Equivalent (f q))
    (strokes : ∀ (i : ι) (hi : ∀ p, i ∈ (f p).used),
      PiecewiseEmbedding (U := (a i).region) (V := b.region) (X := P.s) fun p => ((f p).leg (hi p) : Embedding (a i).region b.region)) :
    Expression.SmoothlyRealizable (P := P) fun p => (f p).expression := by
  obtain ⟨s, hs⟩ : ∃ s, ∀ p, (f p).used = s := ⟨_, fun p => (same p P.point).used⟩
  obtain ⟨g, rfl⟩ := placement_fix f s hs
  exact ⟨Placement.frame h s, g,
    ⟨fun p q => ⟨fun _ => (same p q).leg .., fun _ _ => (same p q).align _ _ _ _ _ _⟩,
     fun i => strokes _ fun _ => i.prop⟩, rfl⟩

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG
variable {ι : Type} {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}
open Expression

private theorem determ_one {K : Type} [Finite K] (f g : K → Band)
    (h : range g ⊆ range f)
    (e : ∀ x y, f x < f y → g x < g y) (x : K) :
    f x ≤ g x := by
  by_contra! l
  obtain ⟨z,hz,m⟩ := exists_min_image {z | g z < f z} f (toFinite _) ⟨x,l⟩
  have : g z ∈ range f := h (mem_range_self _)
  obtain ⟨w, eq⟩ := this
  have hw := eq.trans_lt hz
  exact hw.not_ge (m w ((e w z hw).trans_eq eq.symm))

variable {p q : LabeledPlacement a b L}

private def sample (p : LabeledPlacement a b L) (t : Band) (y : b.region.surface.X)
    (l : p.Fiber y) :=
  l.bandEmbedding.mapBand t

private lemma included (h : ofPresentation p = ofPresentation q) (t : Band) (y) :
    range (sample q t y) ⊆ range (sample p t y) := by
  rintro _ ⟨⟨i, x, k⟩, rfl⟩
  have e : (ofPresentation p).HasLeg _ (q.embeddings i) := h.symm ▸ mem_range_self i
  have hh : ∀ lab g, (ofPresentation p).HasLeg lab g → ∀ z, g.base z = y →
      (g.profile z).mapBand t ∈ range (sample p t y) :=
    HasLeg.induction fun j z k => ⟨⟨j, z, k⟩, rfl⟩
  exact hh _ _ e x k

private lemma le_fiberLabels (h : ofPresentation p = ofPresentation q) (e : p.Equivalent q)
    (i : L.Index) (x) (t : Band) :
    ((p.embeddings i).profile x).mapBand t ≤ ((q.embeddings i).profile x).mapBand t := by
  let y := (p.embeddings i).base x
  let r (l : p.Fiber y) : q.Fiber y :=
    ⟨l.i, l.x, by rw [← (e.g _).f, l.eq]⟩
  have := p.finite_embeddingFiber y
  refine determ_one (sample p t y) (sample q t y ∘ r)
    ((range_comp_subset_range ..).trans (included h t y)) ?_ ⟨i, x, rfl⟩
  intro l m g
  refine q.earlier (l := r l) (k := r m) ((e.align l.i m.i l.x m.x
    (l.eq.trans m.eq.symm)).mp ?_) _ _
  exact BandEmbedding.earlier
    (fun _ _ k => g.ne (congrArg _ (p.unique l m k))) g 0 0

lemma Expression.expose_inj (h : ofPresentation p = ofPresentation q) (e : p.Equivalent q) :
    p = q := by
  apply CompatibleEmbeddings.ext; intro i
  apply Embedding.ext; funext z
  by_cases hz : z ∈ range ((inputColor a ∘ L.label) i).region.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hz
    rw [Embedding.slot, Embedding.slot, (e.g _).f,
        le_antisymm (le_fiberLabels h e i x t) (le_fiberLabels h.symm e.symm i x t)]
  · exact (e.g i).core hz

lemma Reindex.map_pp {L' : InputLabels h ι} (d : Reindex L L') {P : Topology.Prism}
    {t : P → LabeledPlacement a b L} (ht : PiecewiseActive t) :
    PiecewiseActive (P := P) (fun x => d.map (t x)) :=
  PiecewiseActive.cast (a := inputColor a ∘ L.label ∘ d.f)
    (r := fun x => (t x).pre d.f d.bij)
    ⟨fun x y => ⟨fun _ => (ht.equivalent x y).g _, fun _ _ => (ht.equivalent x y).align _ _⟩,
      fun _ => ht.strokes _⟩ _

lemma Expression.SmoothlyRealizable.activePlacement {P : Topology.Prism}
    {t : P → LabeledPlacement a b L}
    (h : SmoothlyRealizable (P := P) (fun x => ofPresentation (t x))) (e : ∀ x y,
        (t x).Equivalent (t y)) :
    PiecewiseActive t := by
  obtain ⟨L', u, hu, r⟩ := h
  obtain ⟨d, w⟩ := Reindex.exists_map (congrFun r P.point).symm
  have ht : t = d.map ∘ u := by
    funext x
    exact expose_inj ((congrFun r x).trans (d.expose_map _).symm)
      ((e x P.point).trans (w ▸ d.equivalent (hu.equivalent P.point x)))
  exact ht ▸ d.map_pp hu

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem
universe w t

variable {A : Type t} [SubstitutionSystem.{w} A] {f : A → BoundaryColor h}

structure PullbackColor (d : SubstitutionMap f) (p : Topology.Prismᵒᵖ) where
  c : A

structure LiftedExpression (d : SubstitutionMap f) (P : Topology.Prism) (x : TermContext A)
    (b : A) where
  term : Term x b
  realization : ExpressionFamily P (f ∘ x.color) (f b)
  realizes : d.term term = realization.erase

namespace LiftedExpression

variable {d : SubstitutionMap f} {P Q : Topology.Prism} {x y z : TermContext A} {b : A}

def pull (t : LiftedExpression d P x b) (e : Q ⟶ P) : LiftedExpression d Q x b :=
  ⟨t.term, t.realization.pull e, t.realizes⟩

lemma used_eq (t : LiftedExpression d P x b) : t.realization.used = used t.term :=
  (congrArg PlacementClass.used t.realizes.symm).trans (d.support _)

lemma ext {t u : LiftedExpression d P x b} (h : t.term = u.term)
    (k : t.realization = u.realization) :
    t = u := by cases t; cases u; congr

def var (x : TermContext A) (i : x.Pos) : LiftedExpression d P x (x.color i) :=
  ⟨SubstitutionSystem.var x i, ExpressionFamily.var P _ i, d.variable_eq x i⟩

abbrev disjointUses (g : ∀ i, LiftedExpression d P y (x.color i)) :=
  DisjointSupports fun i => used (g i).term

lemma disjointUses_played {g : ∀ i, LiftedExpression d P y (x.color i)} (hg : disjointUses g) :
    ExpressionFamily.disjointUses fun i => (g i).realization := by
  unfold ExpressionFamily.disjointUses
  simpa only [used_eq]

def bind (t : LiftedExpression d P x b) (g : ∀ i, LiftedExpression d P y (x.color i))
    (hg : disjointUses g) :
    LiftedExpression d P y b where
  term := sub t.term (fun i => (g i).term) hg
  realization := t.realization.sub (fun i => (g i).realization) (disjointUses_played hg)
  realizes := by
    change _ = t.realization.erase.sub (fun i => (g i).realization.erase) (disjointUses_played hg)
    have e : DisjointSupports fun i => used (d.term (g i).term) := by simpa only [d.support]
    rw [d.substitution _ _ _ e]
    change (PlacementClass.sub ..) = _
    congr 1
    · exact t.realizes
    · exact funext fun i => (g i).realizes

lemma representative {m} (r : Fin m → x.Pos) (hr : Injective r)
    (t : LiftedExpression d P x b) (ht : used t.term ⊆ range r) (hk) :
    ∃! u : LiftedExpression d P (x.pre r) b, u.bind (fun i => var x (r i)) hk = t := by
  have α := restrictSupport x r hr b t.term ht hk
  obtain ⟨u, hu⟩ := α.exists
  have hk' := disjointUses_played hk
  have ht' : t.realization.used ⊆ range r := by rwa [used_eq]
  have β := ExpressionFamily.representative r hr t.realization ht' hk'
  obtain ⟨v', hv⟩ := β.exists
  refine ⟨⟨u, v', ?_⟩, ext hu hv, ?_⟩
  · have γ := PlacementClass.representative r hr t.realization.erase ht' hk'
    refine γ.unique ?_ (congrArg ExpressionFamily.erase hv)
    rw [← t.realizes, ← hu]
    have e : DisjointSupports fun i => used (d.term (SubstitutionSystem.var x (r i))) := by
      simpa only [d.support] using! hk
    rw [d.substitution _ _ _ e]
    change _ = PlacementClass.sub ..
    congr 1
    exact funext fun i => (d.variable_eq x (r i)).symm
  · intro w hw
    exact ext (α.unique (congrArg term hw) hu) (β.unique (congrArg realization hw) hv)

lemma v_bind (i : x.Pos) (f : ∀ i, LiftedExpression d P y (x.color i)) (hf) :
    (var x i).bind f hf = f i :=
  ext (var_sub i (fun i => (f i).term) hf)
    (ExpressionFamily.ext fun p => Expression.one_sub (fun i => (f i).realization.expressionAt p)
      (ExpressionFamily.disjointUses_at (disjointUses_played hf) p) (.v i))

lemma bind_v (t : LiftedExpression d P x b) (hf) : t.bind (var x) hf = t :=
  ext (sub_vars t.term hf) (ExpressionFamily.ext fun p =>
    (t.realization.expressionAt p).sub_var (ExpressionFamily.disjointUses_at (disjointUses_played hf) p))

lemma bind_bind (t : LiftedExpression d P x b) (f : ∀ i, LiftedExpression d P y (x.color i)) (hf)
    (g : ∀ i, LiftedExpression d P z (y.color i)) (hg) (hk) :
    (t.bind f hf).bind g hg = t.bind (fun i => (f i).bind g hg) hk :=
  ext (sub_sub t.term _ hf _ hg hk) (ExpressionFamily.ext fun p =>
    (t.realization.expressionAt p).sub_sub _ (ExpressionFamily.disjointUses_at
        (disjointUses_played hf) p)
      _ (ExpressionFamily.disjointUses_at (disjointUses_played hg) p) (ExpressionFamily.disjointUses_at (disjointUses_played hk) p))

end LiftedExpression

namespace PullbackColor

variable (d : SubstitutionMap f)

instance (p : Topology.Prismᵒᵖ) : SubstitutionSystem (PullbackColor d p) where
  Term x b := LiftedExpression d p.unop (x.post c) b.c
  used t := SubstitutionSystem.used (C := A) t.term
  var x := LiftedExpression.var (x.post c)
  sub := LiftedExpression.bind
  used_var x i := used_var (x.post c) i
  used_sub t f h := used_sub t.term (fun i => (f i).term) h
  var_sub {x} := LiftedExpression.v_bind (x := x.post c)
  sub_vars := LiftedExpression.bind_v
  sub_sub := LiftedExpression.bind_bind
  restrictSupport x _ r hr _ := LiftedExpression.representative (x := x.post c) r hr

instance : IndexedSubstitution (PullbackColor d) where
  carry _ b := ⟨b.c⟩
  rename e := {
    term t := LiftedExpression.pull t e.unop
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

def realizeSubstitutionMap : IndexedSubstitution.Map (PullbackColor d) (FamilyColor h) (𝟭 _) where
  send _ b := ⟨f b.c⟩
  map _ := {
    term := LiftedExpression.realization
    support := LiftedExpression.used_eq
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

attribute [local instance low] ConstantIndex.indexedSubstitution

def erase :
    IndexedSubstitution.Map (PullbackColor d) (fun _ => A) (𝟭 _) where
  send _ := c
  map _ := {
    term := LiftedExpression.term
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def liftInterpretation : TotalContext (PullbackColor d) ⥤ TermContext A :=
  (PullbackColor.erase d).totalMap ⋙ ConstantIndex.drop Topology.Prismᵒᵖ (TermContext A)

lemma tight_liftInterpretation : PreservesSlots (liftInterpretation d) :=
  (PullbackColor.erase d).strictOnSlots.preservesSlots.comp
    (ConstantIndex.strictOnSlots _ _).preservesSlots

lemma square :
    (realizeSubstitutionMap d).totalMap ⋙ forgetGeometry h = liftInterpretation d ⋙ d.raw := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y g => ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun i => LiftedExpression.realizes (g.fiber.term i) |>.symm

end PullbackColor

end

end OAI.Geometry.Skein.Collar
