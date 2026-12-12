import OAI.CategoryTheory.DG.NormalizedSubstitution
import OAI.Geometry.Skein.SeamGrammar.Interpretation

/-!
Families of unary chamber operations intertwine substitutions and induce natural comparisons.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open Skein.SeamGrammar Skein.SeamGrammar.Inset OAI.CategoryTheory.DG.SubstitutionSystem

universe u v w

variable {C : Type u}
variable {D : Type v} [SubstitutionSystem.{w} D]

structure UnaryFamily (p q : C → D) where
  one (c : C) : Term ctx⟦p c⟧ (q c)
  full (c) : SubstitutionSystem.used (one c) = Set.univ

namespace UnaryFamily

variable {p q : C → D}
variable (v : UnaryFamily p q)
variable {x y : TermContext C}

def unaryTerm (x : TermContext C) (i : x.Pos) : Term (x.post p) (q (x.color i)) :=
  substitute (v.one (x.color i)) (termArrow (var (x.post p) i))

theorem used_unaryTerm (x : TermContext C) (i : x.Pos) :
    SubstitutionSystem.used (v.unaryTerm x i) = {i} := by
  rw [unaryTerm, used_substitute, v.full, ← used_var (x.post p) i]
  ext j
  constructor
  · rintro ⟨k, -, h⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    exact h
  · exact fun h => ⟨(0 : Fin 1), Set.mem_univ _, h⟩

def unaryFamily (x : TermContext C) : x.post p ⟶ x.post q where
  term i := v.unaryTerm x i
  apart := by
    intro i j k
    simp only [used_unaryTerm, Set.mem_singleton_iff]
    exact fun a b => a.symm.trans b

theorem active (x : TermContext C) : Active (v.unaryFamily x) :=
  (TermContext.active_iff _).mpr fun i =>
    ⟨i, (v.used_unaryTerm x i) ▸ Set.mem_singleton i⟩

def point (x : TermContext C) : (x.post p).normalize ⟶ (x.post q).normalize :=
  TermContext.normalization.map (v.unaryFamily x)

private lemma lyric_var_after {a b : TermContext D} (i : b.Pos) (f : a ⟶ b) :
    f ≫ termArrow (var b i) = termArrow (f.term i) := by
  rw [← termArrow_comp, SubstitutionSystem.var_sub]

theorem point_one (c : C) :
    v.point ctx⟦c⟧ = termArrow (v.one c) := by
  apply Eq.symm
  apply (termArrow_eq ..).mpr
  let a := ctx⟦c⟧.post p
  let b := ctx⟦c⟧.post q
  let i : ctx⟦c⟧.Pos := (0 : Fin 1)
  change _ = substitute (substitute (var b i) (v.unaryFamily ctx⟦c⟧)) a.fromNormalized
  erw [substitute_var]
  change _ = substitute (substitute (v.one c) (termArrow (var a i))) a.fromNormalized
  rw [← substitute_comp]
  have h : a.fromNormalized ≫ termArrow (var a i) = 𝟙 ctx⟦p c⟧ := by
    rw [lyric_var_after]
    exact (termArrow_eq ..).mpr rfl
  rw [h, substitute_id]

theorem point_active (x : TermContext C) : Active (v.point x) :=
  TermContext.normalization_preservesSlots.active (v.active x)

variable [WordGrammar C]
variable (r : SubstitutionMap p) (s : SubstitutionMap q)

def Commutes {c : C} (t : Term x c) : Prop :=
  substitute (v.one c) (termArrow (r.term t)) = substitute (s.term t) (v.unaryFamily x)

private theorem commutes_tuple (f : x ⟶ y)
    (h : ∀ i, v.Commutes r s (f.term i)) :
    r.raw.map f ≫ v.unaryFamily y = v.unaryFamily x ≫ s.raw.map f := by
  refine TermContext.hom_ext (fun i => ?_)
  change substitute (substitute (v.one (y.color i)) (termArrow (var (y.post p) i))) (r.arrow f)
    = substitute (s.term (f.term i)) (v.unaryFamily x)
  rw [← substitute_comp, lyric_var_after]
  exact h i

structure Natural : Prop where
  natural {x y : TermContext C} (f : x ⟶ y) :
    r.raw.map f ≫ v.unaryFamily y = v.unaryFamily x ≫ s.raw.map f

theorem natural (L : KeyColors C)
    (pub : ∀ {x : TermContext C} {c} (t : Term x c), KeyFree t → v.Commutes r s t)
    (key : ∀ k x, v.Commutes r s (L.key k x)) :
    v.Natural r s := by
  constructor
  intro x y f
  refine (L.generate (fun {x} (f : x ⟶ y) =>
    r.raw.map f ≫ v.unaryFamily y = v.unaryFamily x ≫ s.raw.map f)
    (fun _ h => v.commutes_tuple _ _ _ (fun i => pub _ (h i))) ?_ f)
  intro k x g h
  have step := v.commutes_tuple r s (L.plug k x) (by
    intro i
    cases i using Fin.cases with
    | zero => rw [L.plug_term]; exact key k x
    | succ i => exact pub _ (keyFree_var x i))
  rw [Functor.map_comp, Functor.map_comp, assoc, h, ← assoc, step, assoc]

variable {v r s}

namespace Natural
variable (A : v.Natural r s)

include A in
theorem comm (f : x ⟶ y) :
    r.functor.map f ≫ v.point y = v.point x ≫ s.functor.map f := by
  change TermContext.normalization.map _ ≫ TermContext.normalization.map _ =
    TermContext.normalization.map _ ≫ TermContext.normalization.map _
  rw [← TermContext.normalization.map_comp, ← TermContext.normalization.map_comp, A.natural]

variable (E : SplitDiagram (TermContext D) DGCat)

def read : r.preservesSlots.pullObj E ⟶ s.preservesSlots.pullObj E where
  app x := E.map (v.point_active x)
  natural {x y f} hf := by
    change E.map (r.preservesSlots.active hf) ≫ E.map (v.point_active y)
      = E.map (v.point_active x) ≫ E.map (s.preservesSlots.active hf)
    rw [← E.map_comp, ← E.map_comp]
    simp only [A.comm f]
  unit _ := E.unit_natural _ _ _
  split _ := E.natural _ _ _ _ _ (A.comm _).symm (A.comm _).symm

theorem read_one (c : C) :
    (A.read E).app ctx⟦c⟧ = E.map (active_termArrow _ (v.full c)) := by
  change E.map (v.point_active _) = _
  simp only [point_one]

end Natural

end UnaryFamily
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Skein.EnhancedSewing Skein.Collar Skein.SeamGrammar Skein.SeamGrammar.Inset Skein.PhasedTangle
  Skein.FramedFamily

variable {h : PhaseMode}

structure UnaryOperation (a b : BoundaryColor h) where
  operation : Placement ctx⟦a⟧.color b
  full : operation.used = Set.univ

namespace UnaryOperation
variable {a b : BoundaryColor h}
variable (p : UnaryOperation a b)

abbrev embeddingData := p.operation.leg (i := (0 : Fin 1)) (p.full ▸ Set.mem_univ _)

variable {x y : TermContext (BoundaryColor h)}

private theorem erase_sub_eq_substitute (t : Placement x.color a) (f : ∀ i, Placement y.color (x.color i))
    (g : y ⟶ x) (h : ∀ i, (f i).erase = g.term i) (hf) :
    (t.sub f hf).erase = substitute t.erase g := by
  let q : y ⟶ x :=
    ⟨fun i => (f i).erase, (Placement.disjointUses_erase_iff f).mpr hf⟩
  have hq : q = g := TermContext.hom_ext h
  rw [← hq]
  exact t.erase_sub ..

private def lift (t : Placement x.color a) : ∀ i, Placement x.color (ctx⟦a⟧.color i) :=
  Fin.cases t (fun i => Fin.elim0 i)

def after (t : Placement x.color a) : Placement x.color b :=
  p.operation.sub (UnaryOperation.lift t) (fun {_ _ _} _ _ => Subsingleton.elim (α := Fin 1) ..)

theorem used_after (t : Placement x.color a) :
    (p.after t).used = t.used := by
  rw [after, Placement.used_sub, p.full]
  ext j
  constructor
  · rintro ⟨i, -, h⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact h
  · exact fun h => ⟨(0 : Fin 1), Set.mem_univ _, h⟩

theorem factorThroughImage_after (t : Placement x.color a) {i : x.Pos} (hi : i ∈ t.used) :
    (p.after t).leg (p.used_after t ▸ hi) = (t.leg hi).seq p.embeddingData := by
  exact p.operation.leg_sub (UnaryOperation.lift t) _ (i := (0 : Fin 1))
    (p.full ▸ Set.mem_univ _) hi

theorem erase_after (t : Placement x.color a) :
    (p.after t).erase = substitute (a := ctx⟦a⟧) (b := x) (c := b) p.operation.erase
      (termArrow t.erase) := by
  apply erase_sub_eq_substitute
  intro i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  rfl

theorem film_after (t : Placement x.color a) (f : ∀ i, Expression x.color (ctx⟦a⟧.color i))
    (e : f (0 : Fin 1) = t.expression) (k) :
    (p.after t).expression = p.operation.expression.sub f k := by
  have h : f = fun i => (UnaryOperation.lift t i).expression := by
    funext i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact e
  subst f
  exact p.operation.expression_sub ..

def refl (a : BoundaryColor h) : UnaryOperation a a where
  operation := .var ctx⟦a⟧.color (0 : Fin 1)
  full := Set.eq_univ_of_forall fun i => Subsingleton.elim (α := Fin 1) i 0

theorem refl_erase (a : BoundaryColor h) :
    (refl a).operation.erase = SubstitutionSystem.var ctx⟦a⟧ (0 : Fin 1) :=
  Placement.erase_var ..

variable {c : BoundaryColor h} (q : UnaryOperation b c)

abbrev place : Manifold.Collars.OrientedEmbedding a.region.chamber.inside b.region.chamber.inside :=
  p.embeddingData.ambient

def compose : UnaryOperation a c where
  operation := q.after p.operation
  full := (q.used_after p.operation).trans p.full

theorem embeddingData_compose : (p.compose q).embeddingData = p.embeddingData.seq q.embeddingData :=
  q.factorThroughImage_after p.operation _

theorem place_compose : (p.compose q).place = p.place.comp q.place :=
  congrArg Embedding.ambient (p.embeddingData_compose q)

theorem ext_place {p q : UnaryOperation a b} (e : p.place = q.place) : p = q := by
  have f : p.operation = q.operation := Placement.ext (p.full.trans q.full.symm) fun i _ _ => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact Embedding.ext (congrArg Manifold.Collars.OrientedEmbedding.f e)
  cases p; cases q; cases f; rfl

end UnaryOperation

universe u
variable {C : Type u}

def UnaryOperations (p q : C → BoundaryColor h) := ∀ c, UnaryOperation (p c) (q c)

namespace UnaryOperations
variable {p q : C → BoundaryColor h} (P : UnaryOperations p q)

def unaryFamily : UnaryFamily p q where
  one c := (P c).operation.erase
  full c := (P c).operation.used_erase.trans (P c).full

def termAt (x : TermContext C) (i : x.Pos) :
    Placement (x.post p).color (q (x.color i)) :=
  (P (x.color i)).after (.var _ i)

theorem used_termAt (x : TermContext C) (i : x.Pos) :
    (P.termAt x i).used = {i} :=
  (P _).used_after _

theorem erase_termAt (x : TermContext C) (i : x.Pos) :
    (P.termAt x i).erase = (P.unaryFamily.unaryFamily x).term i := by
  rw [termAt, UnaryOperation.erase_after, Placement.erase_var]
  rfl

theorem factorThroughImage_termAt (x : TermContext C) (i : x.Pos) :
    (P.termAt x i).leg (P.used_termAt x i ▸ Set.mem_singleton i) =
      (P (x.color i)).embeddingData := by
  refine ((P _).factorThroughImage_after (.var (x.post p).color i) (i := i) rfl).trans ?_
  exact Embedding.ext rfl

theorem apart_termAt (x : TermContext C) : Placement.disjointUses (P.termAt x) := by
  intro i j k
  simp only [used_termAt, Set.mem_singleton_iff]
  exact fun a b => a.symm.trans b

variable {x : TermContext C} {c : C}

theorem comm (u : Placement (x.post p).color (p c))
    (v : Placement (x.post q).color (q c))
    (h : u.used = v.used)
    (sq : ∀ i hi hj,
      (u.leg (i := i) hi).seq (P c).embeddingData =
        (P (x.color i)).embeddingData.seq (v.leg hj)) :
    substitute ((P c).operation.erase) (termArrow u.erase) =
      substitute v.erase (P.unaryFamily.unaryFamily x) := by
  rw [← UnaryOperation.erase_after, ← UnaryOperation.erase_sub_eq_substitute v (P.termAt x) _
    (P.erase_termAt x) (P.apart_termAt x)]
  congr 1
  apply Placement.ext
  · rw [UnaryOperation.used_after, h, Placement.used_sub]
    ext
    simp [P.used_termAt]
  · intro i hi hj
    have hiu : i ∈ u.used := (P c).used_after u ▸ hi
    have hiv : i ∈ v.used := h ▸ hiu
    rw [UnaryOperation.factorThroughImage_after (hi := hiu),
      Placement.leg_sub _ _ _ hiv (P.used_termAt x i ▸ Set.mem_singleton i),
      P.factorThroughImage_termAt]
    exact sq i hiu hiv

end UnaryOperations

variable [WordGrammar C] {r : AnchorSystem C}
variable {G H : Realization r h}
variable (P : UnaryOperations G.boundaryColor H.boundaryColor)

structure RespectsSeams (y : G.Y.X → H.Y.X) (b : G.B.X → H.B.X)
    (a : G.CoreAddress → H.CoreAddress) : Prop where
  slot (c : C) (e z u) :
    (P c).embeddingData.ambient.f (((G.colorModel c).port e).slot (z, u)) =
      ((H.colorModel c).port e).slot (y z, u)
  aux (c : C) (l z u) :
    (P c).embeddingData.ambient.f (((G.colorModel c).aux l).slot (z, u)) =
      ((H.colorModel c).aux l).slot (b z, u)
  core (c : C) (x : (G.colorModel c).region.core) :
    a ((G.colorModel c).coreAddress x) =
      (H.colorModel c).coreAddress ⟨(P c).embeddingData.ambient.f x.1, (P c).embeddingData.core x.2⟩

namespace RespectsSeams
variable {P}
variable {y b a} (hP : RespectsSeams P y b a)
include hP

theorem aligns {c d : C} (p : EdgeLayout r c d) :
    (G.embedding p).seq (P d).embeddingData = (P c).embeddingData.seq (H.embedding p) := by
  apply Embedding.ext
  funext x
  change (P d).embeddingData.ambient.f ((G.embedding p).ambient.f x) =
    (H.embedding p).ambient.f ((P c).embeddingData.ambient.f x)

  by_cases hx : x ∈ Set.range (G.colorModel c).region.slot
  · obtain ⟨⟨w, u⟩, rfl⟩ := hx
    rcases (G.colorModel c).cover w with ⟨e,z,rfl⟩ | ⟨l,z,rfl⟩
    · let x := ((G.colorModel c).port e).slot (z, u)
      change (P d).embeddingData.ambient.f ((G.embedding p).ambient.f x) =
        (H.embedding p).ambient.f ((P c).embeddingData.ambient.f x)
      unfold x
      rw [(G.embedding_matches p).slot, hP.slot, hP.slot, (H.embedding_matches p).slot]
    · let x := ((G.colorModel c).aux l).slot (z, u)
      change (P d).embeddingData.ambient.f ((G.embedding p).ambient.f x) =
        (H.embedding p).ambient.f ((P c).embeddingData.ambient.f x)
      unfold x
      rw [(G.embedding_matches p).aux, hP.aux, hP.aux, (H.embedding_matches p).aux]
  · let x' : (G.colorModel c).region.core := ⟨x, hx⟩
    let t : (G.colorModel d).region.core := ⟨_, (G.embedding p).core x'.2⟩
    let u : (H.colorModel c).region.core := ⟨_, (P c).embeddingData.core x'.2⟩
    let z : (H.colorModel d).region.core := ⟨_, (P d).embeddingData.core t.2⟩
    let z' : (H.colorModel d).region.core := ⟨_, (H.embedding p).core u.2⟩
    have e : z = z' := (H.colorModel d).inj <|
      (hP.core d t).symm.trans <|
      (congrArg a ((G.embedding_matches p).core x').symm).trans <|
      (hP.core c x').trans ((H.embedding_matches p).core u)
    exact congrArg Subtype.val e

variable {L : KeyColors C}
variable (w : Values G.boundaryColor L) (z : Values H.boundaryColor L)

theorem commutes_public {x : TermContext C} {c} (t : SubstitutionSystem.Term x c) (ht : KeyFree t) :
    P.unaryFamily.Commutes (G.rename w) (H.rename z) t := by
  obtain ⟨u⟩ := ht.schedule r
  rw [UnaryFamily.Commutes, ← G.erase_eq w u, ← H.erase_eq z u]
  exact P.comm _ _ rfl (fun i hi _ => hP.aligns (u.edgeLayout i hi))

omit hP [WordGrammar C] in
private lemma konst_post {D : Type*} [SubstitutionSystem D] {s t : D}
    (x : TermContext D) (k : SubstitutionSystem.Term ctx⟦⟧ s)
      (p : SubstitutionSystem.Term ctx⟦s⟧ t) :
    substitute p (termArrow (weakenClosed x k)) = weakenClosed x (substitute p (termArrow k)) := by
  rw [weakenClosed, termArrow_comp, substitute_comp]
  rfl

theorem natural
    (key : ∀ k, substitute (P.unaryFamily.one (L.color k)) (termArrow (w k)) = z k) :
    P.unaryFamily.Natural (G.rename w) (H.rename z) := by
  refine P.unaryFamily.natural _ _ L (hP.commutes_public w z) ?_
  intro k x
  rw [UnaryFamily.Commutes, G.rename_key, H.rename_key, weakenClosed_substitute, konst_post, key]

end RespectsSeams

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open OAI.CategoryTheory.DG
open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open Skein.EnhancedSewing Skein.Collar Skein.PhasedTangle Skein.FramedFamily

variable {h : PhaseMode}

structure CompatibleEmbedding (a b : BoundaryColor h) where
  e : Manifold.Collars.OrientedEmbedding a.region.chamber.inside b.region.chamber.inside
  f : a.region.surface.X → b.region.surface.X
  slot (x t) : e.f (a.region.slot (x, t)) = b.region.slot (f x, t)
  anchor (x s) : a.region.anchor x s → b.region.anchor (f x) s
  bij : Bijective f
  map_boundary (x) : LocalDiffeoAt a.region.surface b.region.surface f x
  feet (x s) :
    send (map_boundary x) (labelField (a.boundaryData.sideLabels s) x) = labelField (b.boundaryData.sideLabels s) (f x)

namespace CompatibleEmbedding
variable {a b : BoundaryColor h} (c : CompatibleEmbedding a b)

def embeddingData : Embedding a.region b.region where
  ambient := c.e
  core := by
    intro x hx
    rintro ⟨⟨y, t⟩, h⟩
    obtain ⟨z, rfl⟩ := c.bij.2 y
    exact hx ⟨(z, t), c.e.inj ((c.slot z t).trans h)⟩
  base := c.f
  localDiffeo := c.map_boundary
  profile _ := .refl
  fin := finite_range_const
  slot := c.slot
  anchor x s h := by cases s <;> exact ⟨c.anchor x _ h,tendsto_id⟩

private abbrev I := ↥(Set.univ : Set (Fin 1))

private abbrev star : I := ⟨0, Set.mem_univ _⟩

private def embeddingDataAt (i : I) : Embedding (ctx⟦a⟧.color i.val).region b.region :=
  (Subsingleton.elim star i) ▸ c.embeddingData

private def turn : ActivePlacement (fun i : I => ctx⟦a⟧.color i.val) b where
  embeddings := c.embeddingDataAt
  disjoint_ranges i j w := (w (Subsingleton.elim i j)).elim
  flow y := by
    obtain ⟨x, rfl⟩ := c.bij.2 y
    refine FiberLabels.consistent_single ⟨star, x, rfl⟩ ?_ ?_
    · rintro ⟨i, z, h⟩
      obtain rfl := Subsingleton.elim i star
      obtain rfl : z = x := c.bij.1 h
      rfl
    · rintro (_|_) <;> exact c.feet x _

def unaryOperation : UnaryOperation a b where
  operation := ⟨Set.univ, c.turn⟩
  full := rfl

end CompatibleEmbedding
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere
