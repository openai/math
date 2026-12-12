import OAI.CategoryTheory.DG.SubstitutionSystem
import OAI.Geometry.Skein.Collar.CompatiblePlacements

/-!
Labeled legs form geometric expressions. Substitution and relabeling transport their presentations.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open Manifold.TangentOrientation

namespace SmallModels
open Manifold.Collars.ManifoldCodes

abbrev plane : OpenManifold 2 := ⟨_, euclidean 2⟩

abbrev Fiber := (Band → Set ℕ) × (Bool → Prop)

def fiber (W : CollaredRegion) : W.surface.X ↪ SmallModels.Fiber where
  toFun x := (fun t => encodePoint _ (W.slot (x, t)), W.anchor x)
  inj' _ _ e := congrArg Prod.fst <| W.inj <| (encodePoint _).injective <|
    congrFun (congrArg Prod.fst e) 0

structure BoundaryCode where
  manifold : ManifoldCode 3
  span : Set SmallModels.Fiber
  admissibleLabels : (plane.X → SmallModels.Fiber) → plane.X → Bool → PhasedTangle.Fiber plane → Prop

def boundaryCode (a : BoundaryColor h) : BoundaryCode where
  manifold := manifoldCode a.region.chamber.inside
  span := range (fiber a.region)
  admissibleLabels f z s i := ∃ c : plane.X → a.region.surface.X, LocalDiffeoAt plane a.region.surface c z ∧
    f = fiber a.region ∘ c ∧
    i = pullFiber plane c z (labelField (a.boundaryData.sideLabels s) (c z))

variable {a b : BoundaryColor h} (e : boundaryCode a = boundaryCode b)

def phaseChange (e : boundaryCode a = boundaryCode b) :=
  equivOfCodeEq (congrArg BoundaryCode.manifold e :
  manifoldCode a.region.chamber.inside = manifoldCode b.region.chamber.inside)

def changeY (e : boundaryCode a = boundaryCode b) : a.region.surface.X ≃ b.region.surface.X :=
  (Equiv.ofInjective _ (fiber _).injective).trans <|
    (Set.equivOfEq (congrArg BoundaryCode.span e)).trans <|
      (Equiv.ofInjective _ (fiber _).injective).symm

lemma phaseChange_eq (x) : encodePoint _ (phaseChange e x) = encodePoint _ x :=
  congrFun (encodePoint_swap _) x

lemma phaseChange_symm (x) : phaseChange e.symm (phaseChange e x) = x :=
  (encodePoint _).injective ((phaseChange_eq ..).trans (phaseChange_eq ..))

lemma changeY_eq (x) : fiber _ (changeY e x) = fiber _ x := by
  let j (w : CollaredRegion) := Equiv.ofInjective _ (fiber w).injective
  exact congrArg Subtype.val ((j b.region).apply_symm_apply <|
    (Set.equivOfEq (congrArg BoundaryCode.span e)) (j a.region x))

lemma phaseChange_slot (x t) :
    phaseChange e (a.region.slot (x, t)) = b.region.slot (changeY e x, t) :=
  (encodePoint _).injective <| (phaseChange_eq ..).trans <|
    congrFun (congrArg Prod.fst (changeY_eq e x).symm) t

lemma patch (c : plane.X → a.region.surface.X) (z) (hc : LocalDiffeoAt plane a.region.surface c z)
    (s : Bool) :
    LocalDiffeoAt a.region.surface b.region.surface (changeY e) (c z) ∧
    labelField (a.boundaryData.sideLabels s) (c z) =
      pullFiber a.region.surface (changeY e) (c z) (labelField (b.boundaryData.sideLabels s)
          (changeY e (c z))) := by
  have h : (boundaryCode b).admissibleLabels (fiber _ ∘ c) z s
      (pullFiber plane c z (labelField (a.boundaryData.sideLabels s) (c z))) :=
    e ▸ (show (boundaryCode a).admissibleLabels _ _ _ _ from ⟨c, hc, rfl, rfl⟩)
  obtain ⟨d, hd, p, q⟩ := h
  have : d = changeY e ∘ c := funext fun w =>
    (fiber _).injective ((congrFun p.symm w).trans (changeY_eq ..).symm)
  subst d
  have hu : LocalDiffeoAt a.region.surface b.region.surface (changeY e) (c z) :=
    SmoothStructure.LocalDiffeoAt.cancel_right hc hd
  exact ⟨hu,pullFiber_injective hc.bij.2 <| q.trans (pullFiber_comp hc.smoothAt hu.smoothAt _).symm⟩

lemma at_point (x) (s : Bool) :
    LocalDiffeoAt a.region.surface b.region.surface (changeY e) x ∧
    labelField (a.boundaryData.sideLabels s) x =
      pullFiber a.region.surface (changeY e) x (labelField (b.boundaryData.sideLabels s)
          (changeY e x)) := by
  obtain ⟨c, hc⟩ := a.region.surface.atlas.exists_euclidean_chart x
  exact c.left_inv hc ▸ patch e c.symm (c x) (SmoothStructure.localDiffeoAt_of_partial c.symm
      (c.map_source hc)) s

def transfer (e : boundaryCode a = boundaryCode b) : Embedding a.region b.region where
  ambient := ⟨phaseChange e, pos _, (phaseChange e).injective⟩
  core := by
    rintro y hy ⟨⟨x, t⟩, eq⟩
    obtain ⟨z, rfl⟩ := (changeY e).surjective x
    exact hy ⟨_, (phaseChange e).injective ((phaseChange_slot ..).trans eq)⟩
  base := changeY e
  localDiffeo x := (at_point e x false).1
  profile _ := .refl
  fin := finite_range_const
  slot := phaseChange_slot e
  anchor x s h := by
    have hb : b.region.anchor (changeY e x) s :=
      (congrFun (congrArg Prod.snd (changeY_eq e x)) s).mpr h
    cases s <;> exact ⟨hb, tendsto_id⟩

def activePlacement (e : boundaryCode a = boundaryCode b) :
    ActivePlacement (fun _ : Unit => a) b where
  embeddings _ := transfer e
  disjoint_ranges := fun _ _ h => (h (Subsingleton.elim ..)).elim
  flow y := by
    obtain ⟨x, rfl⟩ := (changeY e).surjective y
    refine FiberLabels.consistent_single ⟨(), x, rfl⟩ ?_ ?_
    · rintro ⟨⟨⟩, x', he⟩
      have : x' = x := (changeY e).injective he
      subst x'; rfl
    · intro s
      have k := (at_point e x s).2.symm
      cases s <;> exact (send_eq ..).mpr k

lemma seq (e : boundaryCode a = boundaryCode b) :
    ((activePlacement e).embeddings ()).seq ((activePlacement e.symm).embeddings ()) =
      Embedding.refl _ :=
  Embedding.ext (funext (phaseChange_symm e))

abbrev BoundaryModels := (h : PhaseMode) × ↥(range (boundaryCode (h := h)))

def collaredRegion (i : BoundaryModels) : CollaredRegion := i.2.prop.choose.region

end SmallModels

def CollaredRegion.withOri (W : CollaredRegion) (o : Orientation.Field (Inner W.chamber)) :
    CollaredRegion :=
  { W with chamber := { W.chamber with cell := { W.chamber.cell with orientation := o } } }

structure SmallColor (h : PhaseMode) where
  representative : SmallModels.BoundaryModels
  orientation : Orientation.Field (Inner (SmallModels.collaredRegion representative).chamber)
  boundaryData : BoundaryData h ((SmallModels.collaredRegion representative).withOri orientation)

abbrev SmallColor.boundaryColor (k : SmallColor h) : BoundaryColor h := ⟨_, k.boundaryData⟩

def SmallColor.minus (k : SmallColor h) : SmallColor h :=
  ⟨k.representative, k.orientation.neg, k.boundaryData.minus⟩

def SmallColor.forget (k : SmallColor h) : SmallColor .bare :=
  ⟨k.representative, k.orientation, k.boundaryData.forget⟩

open SmallModels

def BoundaryColor.smallColor (a : BoundaryColor h) : SmallColor h :=
  let i : BoundaryModels := ⟨_, _, mem_range_self a⟩
  ⟨i, (collaredRegion i).chamber.cell.orientation, i.2.prop.choose.boundaryData⟩

lemma BoundaryColor.boundaryCode_smallColor (a : BoundaryColor h) :
    boundaryCode a.smallColor.boundaryColor = boundaryCode a :=
  a.smallColor.representative.2.prop.choose_spec

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG

variable {ι κ μ : Type}

/-- Free marked constant. -/
structure LabeledConstant (h : PhaseMode) where
  inputColor : SmallColor h
  obj : DecoratedTangle inputColor.boundaryColor.background
  ne : Nonempty inputColor.boundaryColor.region.chamber.inside.X

abbrev LabeledConstant.color (g : LabeledConstant h) := g.inputColor.boundaryColor

def LabeledConstant.minus (g : LabeledConstant h) : LabeledConstant h :=
  ⟨g.inputColor.minus, g.obj.opposite, g.ne⟩

def LabeledConstant.forget (g : LabeledConstant h) : LabeledConstant .bare :=
  ⟨g.inputColor.forget, g.obj.forget, g.ne⟩

/-- Variable slot, or free marked constant. -/
inductive Input (h : PhaseMode) (ι : Type)
  | v (i : ι)
  | mark (g : LabeledConstant h)

abbrev inputColor (a : ι → BoundaryColor h) : Input h ι → BoundaryColor h
  | .v i => a i
  | .mark g => g.color

abbrev Leg (a : ι → BoundaryColor h) (b : BoundaryColor h) :=
  (i : Input h ι) × Embedding (inputColor a i).region b.region

/-- Arity use supporting renamed marked instances. -/
structure InputLabels (h : PhaseMode) (ι : Type) where
  Index : Type
  label : Index → Input h ι
  [fin : Finite Index]
  sep {i : ι} {k k'} : label k = .v i → label k' = .v i → k = k'
attribute [instance] InputLabels.fin

abbrev LabeledPlacement (a : ι → BoundaryColor h) (b : BoundaryColor h) (L : InputLabels h ι) :=
  ActivePlacement (inputColor a ∘ L.label) b

variable {a : ι → BoundaryColor h} {b : BoundaryColor h} {L : InputLabels h ι}

abbrev leg (p : LabeledPlacement a b L) (k : L.Index) : Leg a b := ⟨_, p.embeddings k⟩

lemma leg_injective (p : LabeledPlacement a b L) : Injective (leg p) := by
  intro k k' e
  have eq : L.label k = L.label k' := congrArg Sigma.fst e
  cases f : L.label k with
  | v i => exact L.sep f (eq.symm.trans f)
  | mark g =>
    have ne : Nonempty (inputColor a (L.label k)).region.chamber.inside.X := by rw [f]; exact g.ne
    exact by_contradiction fun h =>
      let ⟨x⟩ := ne
      disjoint_left.mp (p.disjoint_ranges h) (mem_range_self x)
        ((congrArg (fun l => range l.2.ambient.f) e) ▸ mem_range_self x)

structure Expression (a : ι → BoundaryColor h) (b : BoundaryColor h) where
  legs : Set (Leg a b)
  ok : ∃ (L : InputLabels h ι) (p : LabeledPlacement a b L), legs = range (leg p)

namespace Expression

lemma ext {p q : Expression a b} (e : p.legs = q.legs) : p = q := by cases p; cases q; congr

def ofPresentation (p : LabeledPlacement a b L) : Expression a b :=
  ⟨_, L, p, rfl⟩

lemma exists_labeledPlacement (t : Expression a b) :
    ∃ (L : InputLabels h ι) (p : LabeledPlacement a b L), ofPresentation p = t :=
  let ⟨_, _, e⟩ := t.ok
  ⟨_, _, ext e.symm⟩

abbrev HasLeg (t : Expression a b) (lab : Input h ι) (g) := (⟨lab, g⟩ : Leg a b) ∈ t.legs

def used (t : Expression a b) : Set ι := {i | ∃ g, t.HasLeg (.v i) g}

lemma used_expose (p : LabeledPlacement a b L) {i} :
    i ∈ (ofPresentation p).used ↔ ∃ k, L.label k = .v i := by
  constructor
  · rintro ⟨g, k, e⟩
    exact ⟨k, congrArg Sigma.fst e⟩
  rintro ⟨k, h⟩
  change ∃ g, (ofPresentation p).HasLeg _ g
  rw [← h]
  exact ⟨_, mem_range_self k⟩

lemma HasLeg.induction {p : LabeledPlacement a b L}
    {P : ∀ lab, Embedding (inputColor a lab).region b.region → Prop}
    (hp : ∀ k, P _ (p.embeddings k)) :
    ∀ lab g, (ofPresentation p).HasLeg lab g → P lab g := by
  rintro lab g ⟨k, e⟩
  exact (congrArg (fun l => P l.1 l.2) e).mp (hp k)

variable (a)

abbrev singleList (l : Input h ι) : InputLabels h ι :=
  ⟨Unit, fun _ => l, by intros; rfl⟩

abbrev single (l : Input h ι) : LabeledPlacement a (inputColor a l) (singleList l) :=
  CompatibleEmbeddings.unit _ ()

def one (l : Input h ι) : Expression a (inputColor a l) := ofPresentation (single a l)

def var (i : ι) : Expression a (a i) := one a (.v i)

def mark (g : LabeledConstant h) : Expression a g.color := one a (.mark g)

lemma legs_one (l : Input h ι) :
    (one a l).legs = {⟨l, Embedding.refl _⟩} :=
  Set.ext fun _ => ⟨fun ⟨(), e⟩ => e.symm, fun e => ⟨(), Eq.symm e⟩⟩

lemma used_var (i) : (var a i).used = {i} := by
  ext
  simp [var, one, used_expose, singleList, eq_comm]

lemma used_mark (g : LabeledConstant h) : (mark a g).used = ∅ := by
  ext
  simp [mark, one, used_expose, singleList]

variable {a} {c : κ → BoundaryColor h} {d : μ → BoundaryColor h}

abbrev disjointUses (f : ∀ i, Expression c (a i)) :=
  DisjointSupports fun i => (f i).used

def bind (f : ∀ i, Expression c (a i)) (l : Input h ι) : Expression c (inputColor a l) :=
  match l with
  | .v i => f i
  | .mark g => mark c g

lemma used_bind {f : ∀ i, Expression c (a i)} {l} {j}
    (h : j ∈ (bind f l).used) :
    ∃ i, l = .v i ∧ j ∈ (f i).used := by
  cases l with
  | v i => exact ⟨i,rfl,h⟩
  | mark g =>
    change j ∈ (mark _ _).used at h
    rw [used_mark] at h
    exact h.elim

def placements (t : Expression a b) (f : ∀ i, Expression c (a i)) : Set (Leg c b) :=
  {w | ∃ l g, t.HasLeg l g ∧ ∃ g', (bind f l).HasLeg w.1 g' ∧ g'.seq g = w.2}

def graftList {f : ∀ i, Expression c (a i)} (hf : disjointUses f)
    {J : L.Index → InputLabels h κ} (q : ∀ k, LabeledPlacement c (inputColor a (L.label k)) (J k))
    (eq : ∀ k, bind f (L.label k) = ofPresentation (q k)) :
    InputLabels h κ where
  Index := (k : L.Index) × (J k).Index
  label w := (J w.1).label w.2
  sep := by
    rintro j ⟨k, x⟩ ⟨k', x'⟩ e e'
    obtain ⟨i, d, hi⟩ := used_bind (j := j) (l := L.label k) (f := f)
      (by rw [eq, used_expose]; exact ⟨x, e⟩)
    obtain ⟨i', d', hi'⟩ := used_bind (j := j) (l := L.label k') (f := f)
      (by rw [eq, used_expose]; exact ⟨x', e'⟩)
    cases hf hi hi'
    cases L.sep d d'
    cases (J k).sep e e'
    rfl

lemma sigma_split {M : κ → Type} :
    InputPartition (Sigma.mk (β := M)) := bijective_id

section graft
variable (p : LabeledPlacement a b L) {f : ∀ i, Expression c (a i)} (hf : disjointUses f)
    {J : L.Index → InputLabels h κ} (q : ∀ k, LabeledPlacement c (inputColor a (L.label k)) (J k))
    (eq : ∀ k, bind f (L.label k) = ofPresentation (q k))

def graft : LabeledPlacement c b (graftList hf q eq) :=
  p.subst _ sigma_split q

lemma links_labeledPlacement : placements (ofPresentation p) f = range (leg (graft p hf q eq)) := by
  have g k x : (graft p hf q eq).embeddings ⟨k, x⟩ = ((q k).embeddings x).seq (p.embeddings k) :=
    p.subst_g (fun x : Sigma (fun k => (J k).Index) => (inputColor c ((J x.1).label x.2)).boundaryData) sigma_split q k x
  apply le_antisymm
  · rintro ⟨l', w⟩ ⟨l, r, h, v, hv, weq⟩
    obtain ⟨k, ek⟩ := h
    cases ek
    rw [eq] at hv
    obtain ⟨x, ex⟩ := hv
    cases ex
    exact ⟨⟨k, x⟩, by unfold leg; rw [g]; exact Sigma.ext rfl (heq_of_eq weq)⟩
  · rintro _ ⟨⟨k, x⟩, rfl⟩
    exact ⟨_, _, mem_range_self k, _, by rw [eq]; exact mem_range_self x, (g k x).symm⟩

end graft

def sub (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf : disjointUses f) :
    Expression c b where
  legs := placements t f
  ok := by
    obtain ⟨L, p, rfl⟩ := t.exists_labeledPlacement
    choose J q eq using fun k => (bind f (L.label k)).exists_labeledPlacement
    exact ⟨_, _, links_labeledPlacement p hf q (fun k => (eq k).symm)⟩

lemma expose_graft (p : LabeledPlacement a b L) {f : ∀ i, Expression c (a i)} (hf : disjointUses f)
    {J : L.Index → InputLabels h κ} (q : ∀ k, LabeledPlacement c (inputColor a (L.label k)) (J k))
    (eq : ∀ k, bind f (L.label k) = ofPresentation (q k)) :
    ofPresentation (graft p hf q eq) = (ofPresentation p).sub f hf :=
  ext (links_labeledPlacement ..).symm

lemma has_sub (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf : disjointUses f) (l g) :
    (t.sub f hf).HasLeg l g ↔ ∃ x r, t.HasLeg x r ∧ ∃ s, (bind f x).HasLeg l s ∧ s.seq r = g :=
  .rfl

lemma used_sub (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf : disjointUses f) :
    (t.sub f hf).used = {j | ∃ i ∈ t.used, j ∈ (f i).used} := by
  ext j
  constructor
  · rintro ⟨_, x, r, hr, s, hs, _⟩
    obtain ⟨i, rfl, h⟩ := used_bind (j := j) ⟨s, hs⟩
    exact ⟨i, ⟨r, hr⟩, h⟩
  · rintro ⟨i, ⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨s.seq r, _, r, hr, s, hs, rfl⟩

lemma ext_has {p q : Expression a b} (h : ∀ l g, p.HasLeg l g ↔ q.HasLeg l g) : p = q :=
  ext (Set.ext fun _ => h _ _)

lemma has_one (a : ι → BoundaryColor h) (l) :
    (one a l).HasLeg l (.refl _) := mem_range_self ()

lemma one_sub (f : ∀ i, Expression c (a i)) (hf : disjointUses f) (l) :
    (one a l).sub f hf = bind f l := by
  refine ext_has fun y s => ?_
  rw [has_sub]
  constructor
  · rintro ⟨x, r, hr, v, hv, rfl⟩
    unfold HasLeg at hr
    rw [legs_one, mem_singleton_iff] at hr
    cases hr
    rwa [Embedding.seq_refl]
  · exact fun h => ⟨_, _, has_one _ _, _, h, Embedding.seq_refl _⟩

lemma sub_var (t : Expression a b) (h) : t.sub (var a) h = t := by
  have e l : bind (var a) l = one a l := by cases l <;> rfl
  refine ext_has fun y s => ?_
  rw [has_sub]
  constructor
  · rintro ⟨x, r, hr, v, hv, rfl⟩
    unfold HasLeg at hv
    rw [e, legs_one, mem_singleton_iff] at hv
    cases hv
    rwa [Embedding.refl_seq]
  · exact fun hy => ⟨_, _, hy, _, (e y).symm ▸ has_one _ _, Embedding.refl_seq _⟩

lemma sub_sub (t : Expression a b) (f : ∀ i, Expression c (a i)) (hf)
    (g : ∀ j, Expression d (c j)) (hg) (hk) :
    (t.sub f hf).sub g hg = t.sub (fun i => (f i).sub g hg) hk := by
  have e l : bind (fun i => (f i).sub g hg) l = (bind f l).sub g hg := by
    cases l
    · rfl
    · rename_i m; exact (one_sub g hg (.mark m)).symm
  refine ext_has fun l r => ?_
  simp only [has_sub, e]
  constructor
  · rintro ⟨x, _, ⟨y, w, hw, s, hs, rfl⟩, v, hv, rfl⟩
    exact ⟨_, _, hw, _, ⟨_, _, hs, v, hv, rfl⟩, Embedding.seq_assoc ..⟩
  · rintro ⟨y, w, hw, _, ⟨x, s, hs, v, hv, rfl⟩, rfl⟩
    exact ⟨x, _, ⟨y, w, hw, s, hs, rfl⟩, v, hv, (Embedding.seq_assoc ..).symm⟩

end Expression

def ActivePlacement.cast {a a' : ι → BoundaryColor h} (p : ActivePlacement a b)
    (e : ∀ i, a i = a' i) :
    ActivePlacement a' b :=
  (funext e) ▸ p

lemma ActivePlacement.cast_g {a a' : ι → BoundaryColor h} (p : ActivePlacement a b)
    (e : ∀ i, a i = a' i) (i) :
    (p.cast e).embeddings i =
      (e i) ▸ (p.embeddings i) := by
  cases funext e
  rfl

lemma ActivePlacement.cast_equivalent {a a' : ι → BoundaryColor h} {p q : ActivePlacement a b}
    (e : ∀ i, a i = a' i) (s : p.Equivalent q) :
    (p.cast e).Equivalent (q.cast e) := by cases funext e; exact s

lemma ActivePlacement.cast_heq {a a' : ι → BoundaryColor h} (p : ActivePlacement a b)
    (e : ∀ i, a i = a' i) (i) :
    HEq ((p.cast e).embeddings i) (p.embeddings i) := by cases funext e; rfl

end

end OAI.Geometry.Skein.Collar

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

open Expression

/-- One reindexing of a presentation. -/
structure Reindex (L D : InputLabels h ι) where
  f : D.Index → L.Index
  bij : Bijective f
  lab (k) : L.label (f k) = D.label k

namespace Reindex
variable {D : InputLabels h ι} (e : Reindex L D)

def map (p : LabeledPlacement a b L) : LabeledPlacement a b D :=
  ActivePlacement.cast (a := inputColor a ∘ L.label ∘ e.f) (p.pre e.f e.bij)
    (fun k => congrArg _ (e.lab k))

lemma leg_map (p : LabeledPlacement a b L) (k) :
    leg (e.map p) k = leg p (e.f k) := by
  refine Sigma.ext (e.lab k).symm ?_
  exact ActivePlacement.cast_heq (a' := inputColor a ∘ D.label) (a := inputColor a ∘ L.label ∘ e.f)
    (p.pre e.f e.bij)
    (fun k => congrArg _ (e.lab k)) k

lemma expose_map (p : LabeledPlacement a b L) : ofPresentation (e.map p) = ofPresentation p := by
  apply Expression.ext
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, (e.leg_map p k).symm⟩
  · rintro _ ⟨k, rfl⟩
    obtain ⟨k, rfl⟩ := e.bij.2 k
    exact ⟨_, e.leg_map p k⟩

lemma equivalent {p q : LabeledPlacement a b L} (s : p.Equivalent q) :
    (e.map p).Equivalent (e.map q) :=
  ActivePlacement.cast_equivalent _ ⟨fun _ => s.g _, fun _ _ => s.align _ _⟩

lemma exists_map {p : LabeledPlacement a b L} {q : LabeledPlacement a b D}
    (h : ofPresentation p = ofPresentation q) : ∃ e : Reindex L D, e.map p = q := by
  have hp : range (leg p) = range (leg q) := congrArg Expression.legs h
  choose f hf using fun k => hp.symm ▸ mem_range_self (f := leg q) k
  have hbi : Bijective f := by
    constructor
    · intro x y h
      exact leg_injective q (by rw [← hf, ← hf, h])
    · intro x
      have : leg p x ∈ range (leg q) := hp ▸ mem_range_self x
      obtain ⟨y, hy⟩ := this
      exact ⟨y, leg_injective p ((hf y).trans hy)⟩
  let e : Reindex L D := ⟨f, hbi, fun k => congrArg Sigma.fst (hf k)⟩
  refine ⟨e, CompatibleEmbeddings.ext fun k => ?_⟩
  exact eq_of_heq (Sigma.ext_iff.mp ((e.leg_map ..).trans (hf k))).2

end Reindex

namespace Expression

def Equivalent (t u : Expression a b) :=
  ∃ (L : InputLabels h ι) (p q : LabeledPlacement a b L),
    t = ofPresentation p ∧ u = ofPresentation q ∧ p.Equivalent q

lemma Equivalent.refl (t : Expression a b) : t.Equivalent t :=
  let ⟨_, p, e⟩ := t.exists_labeledPlacement
  ⟨_, p, p, e.symm, e.symm, .refl _⟩

variable {t u v : Expression a b}

lemma Equivalent.symm (s : t.Equivalent u) : u.Equivalent t :=
  let ⟨_, _, _, et, eu, s⟩ := s
  ⟨_, _, _, eu, et, s.symm⟩

lemma Equivalent.matching {p : LabeledPlacement a b L} (s : (ofPresentation p).Equivalent u) :
    ∃ q : LabeledPlacement a b L, ofPresentation q = u ∧ p.Equivalent q := by
  obtain ⟨D, f, g, e, rfl, s⟩ := s
  obtain ⟨d, rfl⟩ := Reindex.exists_map e.symm
  exact ⟨_, d.expose_map _, d.equivalent s⟩

lemma Equivalent.trans (s : t.Equivalent u) (s' : u.Equivalent v) : t.Equivalent v := by
  obtain ⟨_, _, _, rfl, rfl, s⟩ := s
  obtain ⟨q, rfl, k⟩ := s'.matching
  exact ⟨_, _, q, rfl, rfl, s.trans k⟩

lemma Equivalent.used (s : t.Equivalent u) : t.used = u.used := by
  obtain ⟨_, _, _, rfl, rfl, s⟩ := s
  ext; rw [used_expose, used_expose]

lemma Equivalent.sub (s : t.Equivalent u) {f g : ∀ i, Expression c (a i)} (hf : disjointUses f)
    (hg : disjointUses g)
    (k : ∀ i, (f i).Equivalent (g i)) :
    (t.sub f hf).Equivalent (u.sub g hg) := by
  obtain ⟨L, p, q, rfl, rfl, s⟩ := s
  have hb l : (bind f l).Equivalent (bind g l) := by
    cases l
    · exact k _
    · exact .refl _
  choose J p' q' ef eg hs using fun i => hb (L.label i)
  exact ⟨_, _, graft q hg q' eg, (expose_graft p hf p' ef).symm,
    (expose_graft q hg q' eg).symm, CompatibleEmbeddings.Equivalent.subst sigma_split s hs⟩

end Expression

namespace Expression

variable (a) (r : κ → ι) (hr : Injective r)

def up : Input h κ → Input h ι
  | .v k => .v (r k)
  | .mark g => .mark g

lemma up_inputColor (l) : inputColor a (up r l) = inputColor (a ∘ r) l := by cases l <;> rfl

def upLeg : Leg (a ∘ r) b → Leg a b
  | ⟨.v k,g⟩ => ⟨.v (r k),g⟩
  | ⟨.mark m,g⟩ => ⟨.mark m,g⟩

include hr in
lemma upLeg_inj : Injective (upLeg (b := b) a r) := by
  rintro ⟨k, g⟩ ⟨k', g'⟩ e
  cases k <;> cases k' <;> simp only [upLeg, Sigma.mk.injEq] at e
  · cases hr (Input.v.inj e.1)
    obtain rfl := eq_of_heq e.2; rfl
  · cases e.1
  · cases e.1
  · cases e.1; obtain rfl := eq_of_heq e.2; rfl

abbrev upVar (k : κ) := var a (r k)

lemma disjointUses_upVar (hr : Injective r) : disjointUses (upVar a r) := by
  intro i j k
  simp only [upVar, used_var, mem_singleton_iff]
  exact fun e e' => hr (e.symm.trans e')

def raise (hr : Injective r) (t : Expression (a ∘ r) b) :=
  t.sub (upVar a r) (disjointUses_upVar a r hr)

lemma raise_legs (t : Expression (a ∘ r) b) :
    (raise a r hr t).legs = upLeg a r '' t.legs := by
  apply le_antisymm
  · rintro ⟨l, g⟩ e
    obtain ⟨k, x, hx, y, hy, rfl⟩ := (has_sub ..).mp
      (show (t.sub (upVar a r) (disjointUses_upVar a r hr)).HasLeg l g from e)
    cases k with
    | v k =>
      change ⟨l, y⟩ ∈ (one a (.v (r k))).legs at hy
      rw [legs_one, mem_singleton_iff] at hy
      cases hy
      rw [Embedding.refl_seq]
      exact ⟨_, hx, rfl⟩
    | mark m =>
      change ⟨l, y⟩ ∈ (one a (.mark m)).legs at hy
      rw [legs_one, mem_singleton_iff] at hy
      cases hy
      rw [Embedding.refl_seq]
      exact ⟨_, hx, rfl⟩
  rintro _ ⟨⟨k, x⟩, hx, rfl⟩
  cases k with
  | v k => exact ⟨_,_,hx,_,has_one a (.v (r k)),Embedding.refl_seq _⟩
  | mark m => exact ⟨_,_,hx,_,has_one a (.mark m),Embedding.refl_seq _⟩

lemma raise_inj : Injective (raise (b := b) a r hr) := by
  intro t u e
  have h := congrArg legs e
  rw [raise_legs, raise_legs] at h
  exact ext ((upLeg_inj a r hr).image_injective h)

structure InputLift (r : κ → ι) (L : InputLabels h ι) where
  label : L.Index → Input h κ
  eq k : up r (label k) = L.label k

variable {a r}

lemma exists_narrow (p : LabeledPlacement a b L) (h : (ofPresentation p).used ⊆ range r) :
    Nonempty (InputLift r L) := by
  have e k : ∃ j, up r j = L.label k := by
    cases eq : L.label k with
    | v i =>
      obtain ⟨k', rfl⟩ := h ((used_expose _).mpr ⟨k, eq⟩)
      exact ⟨.v k', rfl⟩
    | mark m => exact ⟨.mark m,rfl⟩
  choose lab eq using e
  exact ⟨⟨lab, eq⟩⟩

namespace InputLift
variable (d : InputLift r L)

def frame : InputLabels h κ where
  Index := L.Index
  label := d.label
  sep := by
    intro i _ _ e e'
    exact L.sep (i := r i) (by rw [← d.eq, e]; rfl) (by rw [← d.eq, e']; rfl)

lemma eq_inputColor (k) : inputColor a (L.label k) = inputColor (a ∘ r) (d.label k) := by
  rw [← d.eq, up_inputColor]

def map (p : LabeledPlacement a b L) : LabeledPlacement (a ∘ r) b d.frame :=
  ActivePlacement.cast p d.eq_inputColor

lemma upLeg_heq (x : Leg (a ∘ r) b) :
    (upLeg a r x).1 = up r x.1 ∧ HEq (upLeg a r x).2 x.2 := by
  rcases x with ⟨k, x⟩
  cases k <;> exact ⟨rfl, HEq.rfl⟩

lemma expose_map (p : LabeledPlacement a b L) :
    raise a r hr (ofPresentation (d.map p)) = ofPresentation p := by
  apply ext
  rw [raise_legs]
  change _ '' range _ = range _
  rw [← range_comp]
  congr 1
  funext k
  exact Sigma.ext ((upLeg_heq _).1.trans (d.eq k))
    ((upLeg_heq _).2.trans (ActivePlacement.cast_heq p d.eq_inputColor k))

end InputLift

lemma representative_exists (t : Expression a b) (h : t.used ⊆ range r) :
    ∃ u, raise a r hr u = t := by
  obtain ⟨_, p, rfl⟩ := t.exists_labeledPlacement
  obtain ⟨d⟩ := exists_narrow p h
  exact ⟨_, d.expose_map hr p⟩

lemma Equivalent.of_raise {t u : Expression (a ∘ r) b}
    (s : (raise a r hr t).Equivalent (raise a r hr u)) : t.Equivalent u := by
  obtain ⟨_, p, q, e, f, s⟩ := s
  have : (ofPresentation p).used ⊆ range r := by
    rw [← e, raise, used_sub]
    rintro i ⟨k, _, hk⟩
    rw [upVar, used_var, mem_singleton_iff] at hk
    exact ⟨k, hk.symm⟩
  obtain ⟨d⟩ := exists_narrow p this
  exact ⟨d.frame, d.map p, d.map q,
    raise_inj a r hr (e.trans (d.expose_map hr p).symm),
    raise_inj a r hr (f.trans (d.expose_map hr q).symm),
    ActivePlacement.cast_equivalent d.eq_inputColor s⟩

end Expression

end

end OAI.Geometry.Skein.Collar
