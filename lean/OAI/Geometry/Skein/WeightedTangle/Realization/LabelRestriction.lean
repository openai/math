import OAI.Geometry.Skein.WeightedTangle.Realization.MovingPresentations

/-!
Restriction to the labels used by an operation aligns presentations in a moving family.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

section
variable {k : ℕ} {D : Fin k → Manifold.Collars.CollaredPiece 2} {w : ∀ i, Site (D i)}
  (B : ∀ i, StationaryOp v (t i)) (h : DisjointSupports fun i => (B i).dom)
  (C : ∀ i, StationaryOp w (v i)) (g : DisjointSupports fun i => (C i).dom)

include h in
lemma separate_sub : DisjointSupports fun i => ((B i).sub C g).dom := by
  rintro i j p ⟨⟨l, hl⟩, hp⟩ ⟨⟨l', hl'⟩, hp'⟩
  obtain rfl : l = l' := g hp hp'
  exact h hl hl'

lemma cast_comp :
    castList C g ≫ castList B h =
      castList (fun i => (B i).sub C g) (separate_sub B h C g) :=
  ((Grothendieck.fiberInclusion ..).map_comp ..).symm

lemma StationaryOp.sub_assoc (A : StationaryOp t s) :
    (A.sub B h).sub C g =
    A.sub (fun i => (B i).sub C g) (separate_sub B h C g) :=
  PartialOp.sub_sub ..

lemma cast_eq
    {B C : ∀ i, StationaryOp v (t i)} {h g} (e : ∀ i, B i = C i) :
    castList B h = castList C g := by
  cases funext e; rfl

end

lemma StationaryOp.sub_eq (A : StationaryOp t s)
    {B C : ∀ i, StationaryOp v (t i)} {h g} (e : ∀ i, B i = C i) :
    A.sub B h = A.sub C g := by
  cases funext e; rfl

lemma StationaryOp.eq_unit {A : StationaryOp t s} (p : Topology.Prism.unit) :
    A.spot p = A := by
  refine PartialOp.ext _ _ rfl (fun q _ _ _ => ?_) (fun q => ?_)
  all_goals obtain rfl := Topology.Prism.unit_eq p q; rfl

variable {d e f : FiniteLabels X}

abbrev FiniteLabels.pre (d : FiniteLabels X) (ρ : Fin n → Fin d.arity) : FiniteLabels X :=
  ⟨n, _, fun i => d.site (ρ i), fun i => d.name (ρ i)⟩

structure LabelRestriction (d e : FiniteLabels X) where
  embedding : Fin e.arity → Fin d.arity
  inj : Function.Injective embedding
  at_embedding (i) : d.labelAtSite (embedding i) = e.labelAtSite i

namespace LabelRestriction

abbrev take (d : FiniteLabels X) (ρ : Fin n → Fin d.arity) (inj : Function.Injective ρ) :
    LabelRestriction d (d.pre ρ) :=
  ⟨ρ, inj, fun _ => rfl⟩

@[elab_as_elim]
def byTake {motive : (e : FiniteLabels X) → LabelRestriction d e → Sort w}
    (h : ∀ (n : ℕ) (ρ : Fin n → Fin d.arity) (inj : Function.Injective ρ),
      motive (d.pre ρ) (take d ρ inj))
    (e : FiniteLabels X) (c : LabelRestriction d e) : motive e c := by
  rcases e with ⟨n, L, t, w⟩
  rcases c with ⟨ρ, p, q⟩
  change Fin n → Fin d.arity at ρ
  have rooms : L = fun i => d.chamber (ρ i) :=
    funext fun i => congrArg (fun b : LabelAtSite X => b.chamber) (q i).symm
  subst L
  have sites : t = fun i => d.site (ρ i) :=
    funext fun i => BundledSite.same (congrArg LabelAtSite.toBundledSite (q i).symm)
  subst t
  have names : w = fun i => d.name (ρ i) := by
    funext i
    have a : labelAtSite (w i) = labelAtSite (d.name (ρ i)) := (q i).symm
    have k {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {a b : X s} :
        labelAtSite a = labelAtSite b → a = b := by
      rintro ⟨⟩; rfl
    exact k a
  subst w
  exact h n ρ p

lemma ext {c c' : LabelRestriction d e} (p : ∀ i, c.embedding i = c'.embedding i) : c = c' := by
  cases c; cases c'; cases funext p; rfl

def comp (c : LabelRestriction d e) (b : LabelRestriction e f) : LabelRestriction d f where
  embedding := c.embedding ∘ b.embedding
  inj := c.inj.comp b.inj
  at_embedding i := (c.at_embedding _).trans (b.at_embedding i)

def push : LabelRestriction d e → StationaryOp e.site s → StationaryOp d.site s := by
  intro c
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact fun A => A.send (r := ρ) (t := d.site) inj

lemma push_take (ρ : Fin n → Fin d.arity) (inj : Function.Injective ρ) (A : StationaryOp (d.pre ρ).site s) :
    (take d ρ inj).push A = A.send (r := ρ) (t := d.site) inj := rfl

lemma push_join (c : LabelRestriction d e) (A : StationaryOp e.site s) :
    (c.push A).join d.line = A.join e.line := by
  induction e, c using LabelRestriction.byTake
  rw [push_take, StationaryOp.send, StationaryOp.sub_join]
  exact congrArg _ (funext fun i => StationaryOp.var_join _ _)

lemma push_comp (c : LabelRestriction d e) (b : LabelRestriction e f) (A : StationaryOp f.site s) :
    (c.comp b).push A = c.push (b.push A) := by
  induction e, c using LabelRestriction.byTake
  induction f, b using LabelRestriction.byTake
  rw [push_take, push_take, StationaryOp.send, StationaryOp.send, StationaryOp.sub_assoc]
  symm
  rename_i n ρ i k σ j
  change _ = (take d (ρ ∘ σ) (i.comp j)).push A
  rw [push_take]
  exact A.sub_eq fun i => PartialOp.var_sub ..

def arrow (c : LabelRestriction d e) : inputContext d.site ⟶ inputContext e.site := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact projection d.site inj

lemma arrow_take (ρ : Fin n → Fin d.arity) (inj : Function.Injective ρ) :
    (take d ρ inj).arrow = projection d.site inj := rfl

lemma arrow_push (c : LabelRestriction d e) (A : StationaryOp e.site s) :
    c.arrow ≫ A.arrow = (c.push A).arrow := by
  induction e, c using LabelRestriction.byTake
  rw [arrow_take, push_take, StationaryOp.projection_arrow]

lemma arrow_comp (c : LabelRestriction d e) (b : LabelRestriction e f) :
    (c.comp b).arrow = c.arrow ≫ b.arrow := by
  induction e, c using LabelRestriction.byTake
  induction f, b using LabelRestriction.byTake
  rw [arrow_take, arrow_take, projection, projection, cast_comp]
  symm
  rename_i n ρ i k σ j
  change _ = (take d (ρ ∘ σ) (i.comp j)).arrow
  rw [arrow_take]
  exact cast_eq fun _ => PartialOp.var_sub ..

variable {s : SiteFamily P}

def Carries (c : LabelRestriction d e)
    (A : MovingOp (fun i => .const (d.site i)) s)
    (B : MovingOp (fun i => .const (e.site i)) s) : Prop :=
  ∀ p, A.spot p = c.push (B.spot p)

end LabelRestriction

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open Filter _root_.Topology

variable {d e : FiniteLabels X}

private lemma placedLabel_eq_overlap {a b : LabelAtSite X} {u : Placement a.chamber M}
    {v : Placement b.chamber M}
    (h : Mark.mk a u = Mark.mk b v) (x : a.chamber.inside.X) :
    u.f x ∈ range v.f := by
  cases h; exact ⟨x, rfl⟩

namespace StationaryOp

variable (d) (A : StationaryOp d.site s)

abbrev placedLabel (i : A.dom) : Mark X M :=
  ⟨d.labelAtSite i, A.regularOp.placements i⟩

lemma placedLabel_marks :
    (A.join d.line).marks = range (A.placedLabel d) := by
  rw [join, Term.plug_marks, term_marks, empty_union]
  ext m
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, u, h, rfl⟩
    cases h
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, _, mem_singleton _, rfl⟩

lemma placedLabel_inj : Function.Injective (A.placedLabel d) := by
  intro i j h
  by_contra ne
  obtain ⟨x⟩ := (A.regularOp.nondegenerateInputs i).resolve_right fun g => ne (g.2.allEq ..)
  exact A.regularOp.distinct ne x (placedLabel_eq_overlap h x)

lemma placedLabel_w : (A.join d.line).profile = A.regularOp.profile := by

  funext c y
  change A.regularOp.paste (fun _ => 0) c y = _
  rcases A.regularOp.orOuter y with h | ⟨i,x,rfl⟩
  · exact ColoredOp.pasted_out _ _ _ h
  · rw [A.regularOp.erased _ (A.regularOp.occupy _ _)]
    exact not_not.mp ((A.regularOp.pasted_supp (fun _ => 0) i c x).not.mpr
      (not_not.mpr rfl))

lemma placedLabel_ext (B : StationaryOp d.site s)
    (eq : A.join d.line = B.join d.line)
    (dom : A.dom = B.dom)
    (h : ∀ i (a : i ∈ A.dom) (b : i ∈ B.dom),
      A.placedLabel d ⟨i, a⟩ = B.placedLabel d ⟨i, b⟩) :
    A = B := by
  refine PartialOp.ext _ _ dom ?_ ?_
  · intro p i a b
    rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
    exact congrArg Manifold.Collars.OrientedEmbedding.f (Mark.same (h i a b))
  · intro p
    rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
    exact (A.placedLabel_w d).symm.trans ((congrArg Term.profile eq).trans (B.placedLabel_w d))

end StationaryOp

namespace LabelRestriction

variable (c : LabelRestriction d e)

lemma push_dom (A : StationaryOp e.site s) :
    (c.push A).dom = c.embedding '' A.dom := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact PartialOp.dom_send (x := fun i => (SiteFamily.const (d.site i)).asPlot) A inj

lemma push_mem (A : StationaryOp e.site s) (i : A.dom) :
    c.embedding i ∈ (c.push A).dom := by
  rw [push_dom]
  exact mem_image_of_mem _ i.prop

lemma push_placedLabel (A : StationaryOp e.site s) (i : A.dom) :
    (c.push A).placedLabel d ⟨c.embedding i, c.push_mem A i⟩ = A.placedLabel e i := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact congrArg (Mark.mk _) (Manifold.Collars.OrientedEmbedding.ext_fun
    (PartialOp.leg_send (x := fun i => (SiteFamily.const (d.site i)).asPlot)
      A inj Topology.Prism.unit.point i.prop))

/-- Verify a push equation by matching all used slots in B. -/
lemma check_push (A : StationaryOp d.site s) (B : StationaryOp e.site s)
    (eq : A.join d.line = B.join e.line)
    (matchSlots : ∀ i : B.dom, ∃ hi,
      A.placedLabel d ⟨c.embedding i, hi⟩ = B.placedLabel e i) :
    A = c.push B := by
  have eq' := eq.trans (c.push_join B).symm
  have found (j) (hj : j ∈ (c.push B).dom) :
      ∃ h, A.placedLabel d ⟨j, h⟩ = (c.push B).placedLabel d ⟨j, hj⟩ := by
    obtain ⟨i, hi, rfl⟩ := (show j ∈ c.embedding '' B.dom by rwa [← push_dom])
    obtain ⟨m, p⟩ := matchSlots ⟨i, hi⟩
    exact ⟨m, p.trans (c.push_placedLabel B ⟨i, hi⟩).symm⟩
  apply A.placedLabel_ext d _ eq'
  · refine subset_antisymm ?_ (fun j h => (found j h).choose)
    intro j h
    obtain ⟨i, p⟩ : A.placedLabel d ⟨j, h⟩ ∈ range ((c.push B).placedLabel d) := by
      rw [← StationaryOp.placedLabel_marks, ← eq', StationaryOp.placedLabel_marks]; exact mem_range_self _
    obtain ⟨hi, e⟩ := found i i.prop
    obtain rfl : i.val = j := congrArg Subtype.val (A.placedLabel_inj d (e.trans p))
    exact i.prop
  · exact fun j _ h => (found j h).choose_spec

lemma same_embedding {B : StationaryOp e.site s} (b : LabelRestriction d e)
    (h : c.push B = b.push B) (i : B.dom) :
    c.embedding i = b.embedding i := by
  have p : ∃ hi, (b.push B).placedLabel d ⟨c.embedding i, hi⟩ = B.placedLabel e i := by
    rw [← h]
    exact ⟨_, c.push_placedLabel B i⟩
  obtain ⟨hi, p⟩ := p
  exact congrArg Subtype.val ((b.push B).placedLabel_inj d (p.trans (b.push_placedLabel B i).symm))

end LabelRestriction

private lemma mark_closed (a b : LabelAtSite X)
    (u : P → Placement a.chamber M) (v : P → Placement b.chamber M)
    (hu : ∀ x, Continuous (fun p => (u p).f x))
    (hv : ∀ x, Continuous (fun p => (v p).f x)) :
    IsClosed {p | Mark.mk a (u p) = Mark.mk b (v p)} := by
  by_cases e : a = b
  · subst b
    have eq : {p | Mark.mk a (u p) = Mark.mk a (v p)} =
        ⋂ x, {p | (u p).f x = (v p).f x} := by
      ext p
      rw [mem_iInter]
      exact ⟨fun h x => congrArg (fun i : Placement a.chamber M => i.f x) (Mark.same h),
        fun h => congrArg _ (Manifold.Collars.OrientedEmbedding.ext_fun (funext h))⟩
    rw [eq]
    exact isClosed_iInter fun x => isClosed_eq (hu x) (hv x)
  · have eq : {p | Mark.mk a (u p) = Mark.mk b (v p)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p h => e (congrArg Mark.labelAtSite h)
    rw [eq]
    exact isClosed_empty

variable {s : SiteFamily P}

abbrev FiniteLabels.constantSite (d : FiniteLabels X) (P : Topology.Prism) (i : Fin d.arity) :
    SiteFamily P :=
  .const (d.site i)

namespace MovingOp

lemma placedLabel_cont (A : MovingOp (d.constantSite P) s)
    (i : A.dom) (x) : Continuous (fun p => ((A.admissibleOp p).placements i).f x) :=
  continuous_iff_continuousAt.mpr fun p =>
    (A.plot.slot i p x).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

lemma match_placedLabel (A : MovingOp (d.constantSite P) s) (B : MovingOp (e.constantSite P) s)
    (eq : ∀ p, (A.spot p).join d.line = (B.spot p).join e.line)
    (j : B.dom) :
    ∃ i : A.dom, ∀ p, (A.spot p).placedLabel d i = (B.spot p).placedLabel e j := by
  let R (p : P) (i : A.dom) :=
    (A.spot p).placedLabel d i = (B.spot p).placedLabel e j
  have ex (p : P) : ∃ i : A.dom, R p i := by
    change (B.spot p).placedLabel e j ∈ range _
    rw [← StationaryOp.placedLabel_marks, eq, StationaryOp.placedLabel_marks]
    exact mem_range_self _
  choose f hf using ex
  have closed (i) : IsClosed {p | R p i} :=
    mark_closed (d.labelAtSite i) (e.labelAtSite j) _ _ (A.placedLabel_cont i) (B.placedLabel_cont j)
  have loc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    have eh (i) : ∀ᶠ q in 𝓝 p, R q i → R p i := by
      by_cases h : R p i
      · exact Eventually.of_forall fun _ _ => h
      · exact ((closed i).isOpen_compl.eventually_mem h).mono fun q hh g => (hh g).elim
    filter_upwards [eventually_all.mpr eh] with q e
    exact (A.spot p).placedLabel_inj d ((e _ (hf q)).trans (hf p).symm)
  let : PreconnectedSpace P :=
    isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  exact ⟨f P.point, fun p => loc.apply_eq_of_preconnectedSpace p P.point ▸ hf p⟩

end MovingOp

lemma alignment_many {I : Type} {t : I → SiteFamily P}
    (A : ∀ i, MovingOp (d.constantSite P) (t i)) (B : ∀ i, MovingOp (e.constantSite P) (t i))
    (a : DisjointSupports fun i => (A i).dom) (b : DisjointSupports fun i => (B i).dom)
    (cover : ∀ j, ∃ i, j ∈ (B i).dom)
    (eq : ∀ i p, ((A i).spot p).join d.line = ((B i).spot p).join e.line) :
    ∃! c : LabelRestriction d e, ∀ i, c.Carries (A i) (B i) := by
  have locate (j : Fin e.arity) :
      ∃ k : Fin d.arity,
        ∀ i (hj : j ∈ (B i).dom), ∃ hk : k ∈ (A i).dom,
          ∀ p, ((A i).spot p).placedLabel d ⟨k, hk⟩ = ((B i).spot p).placedLabel e ⟨j, hj⟩ := by
    obtain ⟨i, hj⟩ := cover j
    obtain ⟨k, h⟩ := (A i).match_placedLabel (B i) (eq i) ⟨j, hj⟩
    refine ⟨k, fun l hl => ?_⟩
    obtain rfl := b hj hl
    exact ⟨k.prop, h⟩
  choose ρ f using locate
  have matchSlots (p : P) (i) (j : (B i).dom) :
      ∃ hk, ((A i).spot p).placedLabel d ⟨ρ j, hk⟩ = ((B i).spot p).placedLabel e j := by
    obtain ⟨h, g⟩ := f j i j.prop
    exact ⟨h, g p⟩
  have inj : Function.Injective ρ := by
    intro j k h
    obtain ⟨i, hj⟩ := cover j
    obtain ⟨l, hk⟩ := cover k
    obtain ⟨p, pp⟩ := matchSlots P.point i ⟨j, hj⟩
    obtain ⟨q, qq⟩ := matchSlots P.point l ⟨k, hk⟩
    obtain rfl := a p (show ρ j ∈ (A l).dom from h.symm ▸ q)
    exact congrArg Subtype.val (((B i).spot P.point).placedLabel_inj e
      (pp.symm.trans ((congrArg _ (Subtype.ext h)).trans qq)))
  have bead (j) : d.labelAtSite (ρ j) = e.labelAtSite j := by
    obtain ⟨i, hj⟩ := cover j
    obtain ⟨_, q⟩ := matchSlots P.point i ⟨j, hj⟩
    exact congrArg Mark.labelAtSite q
  let c : LabelRestriction d e := ⟨ρ, inj, bead⟩
  have carries (i) : c.Carries (A i) (B i) :=
    fun p => c.check_push _ _ (eq i p) (matchSlots p i)
  refine ⟨c, carries, fun c' h => LabelRestriction.ext fun j => ?_⟩
  obtain ⟨i, hj⟩ := cover j
  exact c'.same_embedding c ((h i P.point).symm.trans (carries i P.point)) ⟨j, hj⟩

lemma align_movingOp (A : MovingOp (d.constantSite P) s) (B : MovingOp (e.constantSite P) s)
    (cover : ∀ i, i ∈ B.dom)
    (eq : ∀ p, (A.spot p).join d.line = (B.spot p).join e.line) :
    ∃ c : LabelRestriction d e, c.Carries A B := by
  obtain ⟨c, h, _⟩ := alignment_many (t := fun _ : Unit => s) (fun _ => A) (fun _ => B)
    (fun _ _ _ _ _ => Subsingleton.elim ..)
    (fun _ _ _ _ _ => Subsingleton.elim ..)
    (fun i => ⟨(), cover i⟩) (fun _ => eq)
  exact ⟨c, h ()⟩

variable {s : Site M}

lemma align_many (d e : FiniteLabels X)
    (A : ∀ i, StationaryOp d.site (t i)) (B : ∀ i, StationaryOp e.site (t i))
    (a : DisjointSupports fun i => (A i).dom) (b : DisjointSupports fun i => (B i).dom)
    (cover : ∀ j, ∃ i, j ∈ (B i).dom)
    (eq : ∀ i, (A i).join d.line = (B i).join e.line) :
    ∃ c : LabelRestriction d e, ∀ i, A i = c.push (B i) := by
  obtain ⟨c, h, _⟩ := alignment_many (t := fun i => .const (t i)) (d := d) (e := e) A B
    a b cover (fun i p => by rw [StationaryOp.eq_unit, StationaryOp.eq_unit, eq])
  refine ⟨c, fun i => ?_⟩
  have k := h i Topology.Prism.unit.point
  rwa [StationaryOp.eq_unit, StationaryOp.eq_unit] at k

lemma align (d e : FiniteLabels X)
    (A : StationaryOp d.site s) (B : StationaryOp e.site s) (cover : ∀ i, i ∈ B.dom)
    (eq : A.join d.line = B.join e.line) :
    ∃! c : LabelRestriction d e, A = c.push B := by
  obtain ⟨c, h⟩ := align_movingOp (s := .const s) (d := d) (e := e) A B cover
    (fun p => by rw [StationaryOp.eq_unit, StationaryOp.eq_unit, eq])
  have k := h Topology.Prism.unit.point
  rw [StationaryOp.eq_unit, StationaryOp.eq_unit] at k
  exact ⟨c, k, fun b hb => LabelRestriction.ext fun i =>
    b.same_embedding c ((show A = _ from hb).symm.trans k) ⟨i, cover i⟩⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization
