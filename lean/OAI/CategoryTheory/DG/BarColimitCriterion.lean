import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.FullyFaithfulCocones
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.SeamRelabeling
import OAI.CategoryTheory.DG.SeamRigidity

/-!
Generation by vertex legs and base change on vertex spans characterize a derived bar colimit under
the prepend condition.
-/

/-! Tests on strict cocones. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

namespace BarGluing
open _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor _root_.OAI.CategoryTheory.DG.DGCat

section
variable {V : Type} {β : VertexString V ⥤ DG.DGCat} {Z : DG.DGCat}
    (t : β ⟶ (const _).obj Z)

def VerticesGenerate : Prop :=
  Z.bundled.Generates (fun x : Σ p, (β.obj (VertexString.one p)).Obj =>
    (t.app (VertexString.one x.1)).obj x.2)

def VertexSpans : Prop :=
  ∀ p q : V,
    BeckChevalley (β.map ((tune⟦p, q⟧).vertex 0))
      (β.map ((tune⟦p, q⟧).vertex (Fin.last 1)))
      (t.app (VertexString.one p)) (t.app (VertexString.one q))

lemma vertex_sq (p q : V) :
    CommSq (β.map ((tune⟦p, q⟧).vertex 0))
      (β.map ((tune⟦p, q⟧).vertex (Fin.last 1)))
      (t.app (VertexString.one p)) (t.app (VertexString.one q)) :=
  ⟨(t.naturality _).trans (t.naturality ((tune⟦p, q⟧).vertex (Fin.last 1))).symm⟩

lemma vertexSpans_pre {α : VertexString V ⥤ DG.DGCat} (r : α ⟶ β) (h : WeakEq r) :
    VertexSpans (r ≫ t) ↔ VertexSpans t := by
  unfold VertexSpans
  apply forall_congr'
  intro p
  apply forall_congr'
  intro q
  exact BeckChevalley.morita_iff (vertex_sq (r ≫ t) p q) (vertex_sq t p q)
    (a := r.app _) (x := r.app _) (y := r.app _) (z := 𝟙 Z)
    (h.app _) (h.app _) (h.app _) (WeakEq.id Z)
    (r.naturality _) (r.naturality _) (Category.comp_id _) (Category.comp_id _)

lemma prepend_sq (β : VertexString V ⥤ DG.DGCat) (p) {l m : VertexString V} (f : l ⟶ m) :
    CommSq (β.map (VertexString.consMap p f))
      (β.map ((VertexString.drop p).app l))
      (β.map ((VertexString.drop p).app m))
      (β.map f) :=
  CommSq.map β ⟨(VertexString.drop p).naturality f⟩

lemma Prepend.weakEq_iff {α : VertexString V ⥤ DG.DGCat} (r : α ⟶ β) (h : WeakEq r) :
    Prepend α ↔ Prepend β := by
  unfold Prepend
  apply forall_congr'
  intro p
  apply forall_congr'
  intro l
  apply forall_congr'
  intro m
  apply forall_congr'
  intro f
  exact BeckChevalley.morita_iff (prepend_sq α p f) (prepend_sq β p f)
    (a := r.app _) (x := r.app _) (y := r.app _) (z := r.app _)
    (h.app _) (h.app _) (h.app _) (h.app _)
    (r.naturality _) (r.naturality _) (r.naturality _) (r.naturality _)

lemma vertexGenerate_pre {α : VertexString V ⥤ DG.DGCat} (r : α ⟶ β) (h : trivialFib _ r) :
    VerticesGenerate (r ≫ t) ↔ VerticesGenerate t := by
  constructor
  · exact fun g M hm => g M (by
      rintro ⟨p, x⟩
      exact hm ⟨p, (r.app (VertexString.one p)).obj x⟩)
  · intro g M hm
    refine g M ?_
    rintro ⟨p, y⟩
    obtain ⟨x, rfl⟩ := ((trivialFib_iff_app r).mp h (VertexString.one p)).1 y
    exact hm ⟨p, x⟩

lemma lift_vertex {c : Cocone β} (hc : IsColimit c) (x : c.pt.Obj) :
    ∃ p y, (c.ι.app (VertexString.one p)).obj y = x := by
  obtain ⟨l, z, rfl⟩ := lift_obj hc x
  exact ⟨_, _, obj_congr (c.w (l.vertex 0)) z⟩

lemma vertexGenerate_post {c : Cocone β} (hc : IsColimit c) (k : c.pt ⟶ Z) :
    VerticesGenerate (c.ι ≫ (const _).map k) ↔ SplitGenerates k := by
  constructor
  · exact fun g M hm => g M (by
      rintro ⟨p, x⟩
      exact hm ((c.ι.app (VertexString.one p)).obj x))
  · intro g M hm
    refine g M ?_
    intro x
    obtain ⟨p, y, rfl⟩ := lift_vertex hc x
    exact hm ⟨p, y⟩

lemma vertexSpans_post {c : Cocone β} (hc : IsColimit c) (b : VertexSpans c.ι)
    (k : c.pt ⟶ Z) :
    VertexSpans (c.ι ≫ (const _).map k) ↔ QuasiFullyFaithful k := by
  constructor
  · intro e x y
    obtain ⟨p, x', rfl⟩ := lift_vertex hc x
    obtain ⟨q, y', rfl⟩ := lift_vertex hc y
    exact ((b p q).post_iff_pairs k).mp (e p q) x' y'
  · exact fun h p q => ((b p q).post_iff_pairs k).mpr (fun _ _ => h _ _)

private lemma cone_test {c : Cocone β} (hc : IsColimit c)
    (cc : IsHocolim (ho c.ι)) (b : VertexSpans c.ι) :
    IsHocolim (ho t) ↔ VerticesGenerate t ∧ VertexSpans t := by
  let k := hc.desc (Cocone.mk Z t)
  have e : t = c.ι ≫ (const _).map k :=
    NatTrans.ext (funext (fun l => (hc.fac (Cocone.mk Z t) l).symm))
  rw [e, vertexGenerate_post hc, vertexSpans_post hc b, ho_comp, ← hoConst_ho, and_comm]
  refine (cc.post_iff (ho k)).trans ?_
  exact ⟨fun _ => morita_sat k, fun h => WeakEq.isIso h⟩

private lemma pre_cocone {α : VertexString V ⥤ DG.DGCat} (r : α ⟶ β) (w : WeakEq r) :
    IsHocolim (ho (r ≫ t)) ↔ IsHocolim (ho t) := by
  have := w.isIso
  rw [ho_comp]
  exact ⟨fun h => by simpa using h.pre (inv (ho r)), fun h => h.pre _⟩

variable [CofCategory DG.DGCat] [HasBarGluing]

theorem Prepend.test (h : Prepend β) :
    IsHocolim (ho t) ↔ VerticesGenerate t ∧ VertexSpans t := by
  have h' : Prepend ((cofibrantReplacement _).obj β) :=
    (Prepend.weakEq_iff _ (weakEq_augment β)).mpr h
  rw [← pre_cocone t _ (weakEq_augment β),
      ← vertexGenerate_pre t _ (trivialFib_augment β),
      ← vertexSpans_pre t _ (weakEq_augment β)]
  have c := (cofibrant_replacement β).colimit
  exact cone_test _ (colimit.isColimit _) c (HasBarGluing.of_prepend h' c)

end

open Seam Seam.Color
variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
    (t : F.barDiagram ⟶ (const _).obj Z)

/-- Generation by seam legs. -/
def LegsGenerate : Prop :=
  Z.bundled.Generates (fun x : Σ p : s.Node, (F.obj ctx⟦bimodule p p⟧).Obj =>
    (SplitDiagram.leg t x.1).obj x.2)

def LegSpans : Prop :=
  ∀ p q : s.Node,
    BeckChevalley (F.act (left p q p)) (F.act (right q p q))
      (SplitDiagram.leg t p) (SplitDiagram.leg t q)

lemma vertexSpans_leg :
    VertexSpans t ↔ LegSpans t := by
  simp only [VertexSpans, SplitDiagram.barDiagram_map, VertexString.barMap_left,
      VertexString.barMap_right]
  exact Iff.rfl

variable [CofCategory DG.DGCat] [HasBarGluing]

theorem cocone_test (seg : F.Segal) (rig : F.Rigid) :
    IsHocolim (ho t) ↔ LegsGenerate t ∧ LegSpans t := by
  rw [(HasBarGluing.prepend seg rig).test t, vertexSpans_leg]
  exact Iff.rfl

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits _root_.OAI.CategoryTheory.DG.DGCat

namespace BarGluing

variable {V W : Type} {X : VertexString V ⥤ DG.DGCat}
    {A : DG.DGCat} (t : X ⟶ (const _).obj A)

lemma fullyFaithfulComparison_iff [CofCategory DG.DGCat] [HasBarGluing]
    (h : Prepend X) : FullyFaithfulHocolim t ↔ VertexSpans t := by
  have h' := (Prepend.weakEq_iff _ (weakEq_augment X)).mpr h
  rw [← vertexSpans_pre _ _ (weakEq_augment X), ← FullyFaithfulHocolim.legs t]
  exact (vertexSpans_post (colimit.isColimit _)
    (HasBarGluing.of_prepend h' (cofibrant_replacement X).colimit) _).symm

private def rebuildStrings : (n : ℕ) → (Fin (n+1) → V) → Fin (n+1) → V
  | 0, p => fun _ => p 0
  | n+1, p => Fin.cases (p 0) (rebuildStrings n (p ∘ Fin.succ))

private lemma rebuildStrings_eq : (@rebuildStrings V) = (fun _ p => p) := by
  funext n
  induction n with
  | zero =>
    exact funext (fun p => funext fun _ => congrArg p (Subsingleton.elim (α := Fin 1) _ _))
  | succ n ih =>
    funext p
    rw [rebuildStrings, ih]
    funext i; cases i using Fin.cases <;> rfl

private def relabelWith (f : W → V) {k : (n : ℕ) → (Fin (n+1) → V) → Fin (n+1) → V}
    (e : k = fun _ p => p) : VertexString W ⥤ VertexString V where
  obj l := ⟨l.n, k l.n (f ∘ l.color)⟩
  map a := ⟨a.atPos, a.mono, fun i => by subst k; exact congrArg f (a.preservesColor i)⟩

private lemma relabelWith_eq (f : W → V) :
    VertexString.mapNode f = relabelWith f rebuildStrings_eq := by
  suffices ∀ k (e : k = fun (_ :
          ℕ)
        p => p), VertexString.mapNode f = relabelWith f e from this rebuildStrings rebuildStrings_eq
  rintro k rfl; rfl

lemma Prepend.mapNode (f : W → V) (h : Prepend X) :
    Prepend (VertexString.mapNode f ⋙ X) := by
  rw [relabelWith_eq]
  exact fun p _ _ a => h (f p) ((relabelWith f rebuildStrings_eq).map a)

lemma VertexSpans.mapNode (f : W → V) (h : VertexSpans t) :
    VertexSpans (whiskerLeft (VertexString.mapNode f) t) := by
  rw [relabelWith_eq]
  exact fun p q => h (f p) (f q)

lemma fullyFaithfulComparison_mapNode [CofCategory DG.DGCat] [HasBarGluing]
    (f : W → V)
    (p : Prepend X) (h : FullyFaithfulHocolim t) :
    FullyFaithfulHocolim (whiskerLeft (VertexString.mapNode f) t) :=
  (fullyFaithfulComparison_iff _ (p.mapNode f)).mpr
    (((fullyFaithfulComparison_iff _ p).mp h).mapNode t f)

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

namespace BarGluing
open _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor _root_.OAI.CategoryTheory.DG.DGCat

open Seam Seam.Color

variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    {Z : DG.DGCat}

abbrev FullDGSubcat (Z : DG.DGCat) (S : Set Z.Obj) : DGCat :=
  induced (A := Z) (Subtype.val : S → Z.Obj)

namespace FullDGSubcat

variable (S : Set Z.Obj)

def incl : FullDGSubcat Z S ⟶ Z := inducedInclusion _

instance : Mono (incl S) where
  right_cancellation _ _ h :=
    inducedInclusion_ext _ (fun a => Subtype.ext (obj_congr h a)) h

lemma ff : QuasiFullyFaithful (incl S) := qff_inducedInclusion _

def lift {A : DG.DGCat} (f : A ⟶ Z) (h : ∀ a, f.obj a ∈ S) : A ⟶ FullDGSubcat Z S where
  obj a := ⟨f.obj a, h a⟩
  map := f.map
  map_unit := f.map_unit
  map_comp := f.map_comp

def map {W : DG.DGCat} (T : Set W.Obj) (f : Z ⟶ W) (h : Set.MapsTo f.obj S T) :
    FullDGSubcat Z S ⟶ FullDGSubcat W T :=
  lift T (incl S ≫ f) (fun a => h a.property)

end FullDGSubcat

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open BarGluing
open _root_.OAI.CategoryTheory.DG.DGCat Seam Seam.Color
variable {s : Seam.{0}} {F G : SplitDiagram (TermContext s.Color) DG.DGCat}

/-- Local comparison, just on vertices, edges and endpoint. -/
structure TraceComparison (o : s.Closed) (F G : SplitDiagram (TermContext s.Color) DG.DGCat) where
  vertexMap (p : s.Node) : F.obj ctx⟦bimodule p p⟧ ⟶ G.obj ctx⟦bimodule p p⟧
  edgeMap (p q : s.Node) : F.obj ctx⟦arrow p q, bimodule q p⟧ ⟶ G.obj ctx⟦arrow p q, bimodule q p⟧
  joinMap : F.obj ctx⟦join o⟧ ⟶ G.obj ctx⟦join o⟧
  leftSq (p q) : F.act (left p q p) ≫ vertexMap p = edgeMap p q ≫ G.act (left p q p)
  rightSq (p q) : F.act (right q p q) ≫ vertexMap q = edgeMap p q ≫ G.act (right q p q)
  closeSq (p) : F.act (Seam.close p o) ≫ joinMap = vertexMap p ≫ G.act (Seam.close p o)
  vertex (p) : WeakEq (vertexMap p)
  edge (p q) : WeakEq (edgeMap p q)
  endpoint : WeakEq joinMap

namespace TraceComparison
variable {o : s.Closed} (k : TraceComparison o F G)
include k

private theorem leg (p) :
    SplitDiagram.leg (F.joinCone o) p ≫ k.joinMap = k.vertexMap p ≫ SplitDiagram.leg
      (G.joinCone o) p := by
  rw [SplitDiagram.leg_joinCone, SplitDiagram.leg_joinCone]
  exact k.closeSq p

private theorem legsGenerate (g : LegsGenerate (G.joinCone o)) : LegsGenerate (F.joinCone o) := by
  unfold LegsGenerate at g ⊢
  apply BigradedDG.Morita.BundledCategory.generates_iff.mpr
  intro x
  apply (BigradedDG.Morita.BundledCategory.BuiltFrom.map_iff (quasiFunctor k.joinMap)
      ((qff_iff_quasiFunctor _).mp k.endpoint.1)).mp
  refine (g.builtFrom _).bind ?_
  rintro _ ⟨⟨p, y⟩, rfl⟩
  refine (BigradedDG.Morita.BundledCategory.Generates.builtFrom (k.vertex p).2 y).map
    (quasiFunctor (SplitDiagram.leg (G.joinCone o) p)) ?_
  rintro _ ⟨b, rfl⟩
  exact .of ⟨_, ⟨⟨p, b⟩, rfl⟩, obj_congr (k.leg p) b⟩

private theorem spans (g : LegSpans (G.joinCone o)) : LegSpans (F.joinCone o) := by
  intro p q
  exact (BeckChevalley.morita_iff ⟨F.balance (F.joinCone o) p q⟩ ⟨G.balance (G.joinCone o) p q⟩
    (k.edge p q) (k.vertex p) (k.vertex q) k.endpoint
    (k.leftSq ..) (k.rightSq ..) (k.leg ..) (k.leg ..)).mpr (g p q)

theorem isDerivedColimit [CofCategory DG.DGCat] [HasBarGluing]
    (fs : F.Segal) (fr : F.Rigid)
    (gs : G.Segal) (gr : G.Rigid)
    (h : IsHocolim (ho (G.joinCone o))) : IsHocolim (ho (F.joinCone o)) := by
  obtain ⟨a, b⟩ := (cocone_test _ gs gr).mp h
  exact (cocone_test _ fs fr).mpr ⟨k.legsGenerate a, k.spans b⟩

end TraceComparison

end

end OAI.CategoryTheory.DG
