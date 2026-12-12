import OAI.Geometry.ExoticSphere.Holonomy.LocalSystems
import OAI.Geometry.Skein.FramedFamily.RegularFamilies

/-!
A configuration is determined by its placed words. Its framing restricts to the prescribed framing
on each disk and vanishes off their images.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode} {D : AnnularModelAt R b models h}
variable {F G H K : ProductChart}

namespace DirectEmbedding

lemma in_compose (p : DirectEmbedding F G) (q : DirectEmbedding G H) :
    (p.comp q).toCylinderPlacement = p.toCylinderPlacement.comp q.toCylinderPlacement := into_compose ..

lemma in_refl (F : ProductChart) : (DirectEmbedding.refl F).toCylinderPlacement = .refl _ := into_refl _

lemma ext {p q : DirectEmbedding F G} (e : p.place.f = q.place.f) : p = q := by
  have hw : p.toFiberEmbedding = q.toFiberEmbedding :=
    FiberEmbedding.ext (p.direct.trans q.direct.symm) e
  cases p; cases q
  cases hw; rfl

lemma compose_refl (p : DirectEmbedding F G) : p.comp (.refl G) = p := ext rfl

lemma compose_assoc (p : DirectEmbedding F G) (q : DirectEmbedding G H) (r : DirectEmbedding H K) :
    (p.comp q).comp r = p.comp (q.comp r) := ext rfl

end DirectEmbedding

/-! Word and here values are concatenations. -/

def PlacedWord.center (n : PlacedWord h F) : F.surface.X := n.directEmbedding.base (0, 0)

def PlacedWord.inscription (n : PlacedWord h F) : List (Bool × F.surface.X) :=
  List.ofFn fun i => (n.word.sign i, n.center)

def DiskLabel.inscription (x : DiskLabel h F) : List (Bool × F.surface.X) :=
  List.ofFn fun i => (x.word.sign i, x.centers i)

private lemma join_inscription (p : SplitDirectEmbedding F G H) (x : DiskLabel h F)
    (y : DiskLabel h G) :
    (DiskLabel.join R p x y).inscription =
      x.inscription.map (Prod.map id p.l.base) ++
      y.inscription.map (Prod.map id p.r.base) := by
  unfold DiskLabel.inscription
  change List.ofFn (fun i => (Fin.append x.word.sign y.word.sign i,
    Fin.append (p.l.base ∘ x.centers) (p.r.base ∘ y.centers) i)) = _
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  simp [show ∀ (i : Fin x.word.n) h, Fin.castLE (m := x.word.n + y.word.n) h i = Fin.castAdd _ i
    from fun _ _ => rfl, Function.comp_def, Prod.map]

private lemma diskLabel_word {w : Word h} (e : w.n = 0) : w = .nil := by
  rcases w with ⟨⟨n, f⟩, _⟩
  change n = 0 at e
  subst n
  rw [show f = Fin.elim0 from funext fun i => Fin.elim0 i]
  rfl

theorem Generated.inscription_eq_flatMap {x : DiskLabel h F} (e : Generated D x) :
    x.inscription = x.nodes.flatMap PlacedWord.inscription := by
  have step {F G} (p : DirectEmbedding F G) (l : List (PlacedWord h F)) :
      (l.flatMap PlacedWord.inscription).map (Prod.map id p.base) =
        (l.map (·.postcompose p)).flatMap PlacedWord.inscription := by
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro n _
    rw [PlacedWord.inscription, List.map_ofFn]
    rfl
  induction e with
  | vac => rfl
  | ofWord w =>
    by_cases hw : w.n = 0
    · rw [diskLabel_word hw]; rfl
    · simp only [DiskLabel.ofWord, ite_eq_right hw, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rfl
  | @pushforward _ _ p x _ ih =>
    have eq : (DiskLabel.pushforward R p x).inscription =
        x.inscription.map (Prod.map id p.base) := by
      unfold DiskLabel.inscription; rw [List.map_ofFn]; rfl
    rw [eq, ih, step]
    rfl
  | @join _ _ _ p x y _ _ ih k =>
    rw [join_inscription, ih, k, step, step, ←List.flatMap_append]
    rfl

open Skein Skein.TangleCategory Skein.FramedFamily

/-- Wire restriction along a `DirectEmbedding`. -/
structure RestrictsTo (p : DirectEmbedding F G) (x : PhasedTangle (nil h F.cylinder))
    (y : PhasedTangle (nil h G.cylinder)) :
    Prop where
  w : pullFrame _ p.toCylinderPlacement.f y.tangle.w = x.tangle.w
  u : y.phase ∘ p.toCylinderPlacement.f = x.phase

lemma RestrictsTo.comp {p : DirectEmbedding F G} {q : DirectEmbedding G H}
    {x : PhasedTangle (nil h F.cylinder)} {y z} (hp : Holonomy.RestrictsTo p x y)
      (hq : Holonomy.RestrictsTo q y z) :
    Holonomy.RestrictsTo (p.comp q) x z := by
  constructor
  · rw [p.in_compose, ←hp.w, ←hq.w]
    funext t
    exact ((LocalDiffeoAt.smoothAt (p.toCylinderPlacement.preservesOrientation.regular t)).pullFrame_comp
      (LocalDiffeoAt.smoothAt (q.toCylinderPlacement.preservesOrientation.regular _)) _).symm
  · rw [p.in_compose, ←hp.u, ←hq.u]; rfl

lemma RestrictsTo.shift (p : DirectEmbedding F G) (x : DiskLabel h F) :
    Holonomy.RestrictsTo p x.boundaryLabel (DiskLabel.pushforward R p x).boundaryLabel := by
  have eq : (p.unaryOperation R h).embedding = p.toCylinderPlacement := (R.emptyBoundaryOps.unary_supported ..).1
  constructor
  · rw [←eq]; exact (p.unaryOperation R h).underlying.inner _
  · rw [←eq]; exact (p.unaryOperation R h).over _

lemma RestrictsTo.join (p : SplitDirectEmbedding F G H) (x : DiskLabel h F) (y : DiskLabel h G) :
    Holonomy.RestrictsTo p.l x.boundaryLabel (DiskLabel.join R p x y).boundaryLabel ∧
    Holonomy.RestrictsTo p.r y.boundaryLabel (DiskLabel.join R p x y).boundaryLabel := by
  have el : (p.two R h).leftEmbedding = p.l.toCylinderPlacement := (R.emptyBoundaryOps.binary_supported ..).1
  have er : (p.two R h).rightEmbedding = p.r.toCylinderPlacement := (R.emptyBoundaryOps.binary_supported ..).2.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [←el]; exact (p.two R h).underlying.innerL ..
  · rw [←el]; exact (p.two R h).overL ..
  · rw [←er]; exact (p.two R h).underlying.innerR ..
  · rw [←er]; exact (p.two R h).overR ..

lemma Generated.restrictsTo {x : DiskLabel h F} (e : Generated D x) :
    ∀ a ∈ x.nodes, Holonomy.RestrictsTo a.directEmbedding (D.words.obj a.word) x.boundaryLabel := by
  induction e with
  | vac => simp [DiskLabel.vac]
  | ofWord w =>
    simp only [DiskLabel.ofWord]
    split
    · simp
    · simp only [List.mem_singleton]
      rintro _ rfl
      change Holonomy.RestrictsTo (DirectEmbedding.refl Holonomy.disk) _ _
      constructor
      · rw [DirectEmbedding.in_refl]; exact pullFrame_id _
      · rw [DirectEmbedding.in_refl]; rfl
  | pushforward p _ ih =>
    intro a ha
    obtain ⟨a, h0, rfl⟩ := List.mem_map.mp ha
    exact (ih a h0).comp (.shift p _)
  | join p _ _ ih k =>
    simp only [DiskLabel.join, List.mem_append]
    rintro a (ha|ha)
    · obtain ⟨a, h0, rfl⟩ := List.mem_map.mp ha
      exact (ih a h0).comp (RestrictsTo.join p ..).1
    · obtain ⟨a, h0, rfl⟩ := List.mem_map.mp ha
      exact (k a h0).comp (RestrictsTo.join p ..).2

def InSupport {M : Manifold.Collars.CollaredPiece 2} (x : PhasedTangle (nil h M)) (t : M.inside.X) :
    Prop :=
  t ∈ TangleCategory.support x.tangle.w ∨ t ∈ mulSupport x.phase

lemma RestrictsTo.inSupport {p : DirectEmbedding F G} {x : PhasedTangle (nil h F.cylinder)} {y}
    (hp : Holonomy.RestrictsTo p x y) (t) (hy : InSupport y (p.toCylinderPlacement.f t)) :
    InSupport x t := by
  rcases hy with a|a
  · left
    rw [←hp.w]
    exact (LocalDiffeoAt.supp_iff (p.toCylinderPlacement.preservesOrientation.regular t)).mpr a
  · right; rw [←hp.u]; exact a

lemma Generated.covered {x : DiskLabel h F} (e : Generated D x) :
    ∀ t, InSupport x.boundaryLabel t → ∃ a ∈ x.nodes, t ∈ range a.directEmbedding.toCylinderPlacement.f := by
  have loads {F G} (p : DirectEmbedding F G) (x : DiskLabel h F)
      {z : PhasedTangle (nil h G.cylinder)} {t}
      (ht : InSupport z t) (ht' : t ∈ range p.toCylinderPlacement.f)
      (s : Holonomy.RestrictsTo p x.boundaryLabel z)
      (ih : ∀ t', InSupport x.boundaryLabel t' → ∃ a ∈ x.nodes, t' ∈ range a.directEmbedding.toCylinderPlacement.f) :
      ∃ a ∈ x.nodes.map (·.postcompose p), t ∈ range a.directEmbedding.toCylinderPlacement.f := by
    obtain ⟨t, rfl⟩ := ht'
    obtain ⟨a, ha, u, rfl⟩ := ih t (s.inSupport _ ht)
    refine ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, u, ?_⟩
    simp only [PlacedWord.postcompose, DirectEmbedding.in_compose]; rfl
  have empty (F : ProductChart) (t) :
      ¬ InSupport (EnhancedSewing.emptyTangle : PhasedTangle (nil h F.cylinder)) t :=
    fun a => a.elim (fun b => b rfl) (fun b => b rfl)
  induction e with
  | vac F => intro t ht; exact (empty F t ht).elim
  | ofWord w =>
    intro t ht
    simp only [DiskLabel.ofWord]
    split
    next e =>
      exact (empty Holonomy.disk t
          (by simpa [DiskLabel.ofWord, WordRealization.obj, e] using ht)).elim
    · refine ⟨_, List.mem_singleton.mpr rfl, t, ?_⟩
      change (DirectEmbedding.refl Holonomy.disk).toCylinderPlacement.f t = _
      rw [DirectEmbedding.in_refl]; rfl
  | @pushforward _ _ p x _ ih =>
    intro t ht
    refine loads p x ht ?_ (.shift p _) ih
    have el : (p.unaryOperation R h).embedding = p.toCylinderPlacement :=
      (R.emptyBoundaryOps.unary_supported ..).1
    have d : (p.unaryOperation R h).Supported := (R.emptyBoundaryOps.unary_supported ..).2
    rw [←el]
    exact ht.elim (fun a => d.1 _ a) (fun a => d.2 _ a)
  | @join _ _ _ p x y _ _ ih k =>
    intro t ht
    have d : (p.two R h).Supported := (R.emptyBoundaryOps.binary_supported ..).2.2
    have el : (p.two R h).leftEmbedding = p.l.toCylinderPlacement := (R.emptyBoundaryOps.binary_supported ..).1
    have er : (p.two R h).rightEmbedding = p.r.toCylinderPlacement :=
      (R.emptyBoundaryOps.binary_supported ..).2.1
    have : t ∈ range p.l.toCylinderPlacement.f ∪ range p.r.toCylinderPlacement.f := by
      rw [←el, ←er]
      exact ht.elim (fun a => d.1 _ _ a) (fun a => d.2 _ _ a)
    rcases this with a|a
    · obtain ⟨n, hn, s⟩ := loads p.l x ht a (RestrictsTo.join p ..).1 ih
      exact ⟨n, List.mem_append.mpr (.inl hn), s⟩
    · obtain ⟨n, hn, s⟩ := loads p.r y ht a (RestrictsTo.join p ..).2 k
      exact ⟨n, List.mem_append.mpr (.inr hn), s⟩

private lemma wire_eq {x y : DiskLabel h F} (hx : Generated D x) (hy : Generated D y)
    (e : x.nodes = y.nodes) : x.boundaryLabel = y.boundaryLabel := by
  have both (t) :
      x.boundaryLabel.tangle.w t = y.boundaryLabel.tangle.w t ∧ x.boundaryLabel.phase t =
        y.boundaryLabel.phase t := by
    by_cases a : ∃ a ∈ x.nodes, t ∈ range a.directEmbedding.toCylinderPlacement.f
    · obtain ⟨n, hn, s, rfl⟩ := a
      have b := hx.restrictsTo n hn
      have c := hy.restrictsTo n (e ▸ hn)
      exact ⟨(LocalDiffeoAt.cancel (n.directEmbedding.toCylinderPlacement.preservesOrientation.regular s)).mp
        (congrFun (b.w.trans c.w.symm) _), congrFun (b.u.trans c.u.symm) _⟩
    have z (w : PhasedTangle (nil h F.cylinder)) (g : ¬ InSupport w t) :
        w.tangle.w t = 0 ∧ w.phase t = 1 :=
      ⟨by_contradiction fun k => g (.inl k), by_contradiction fun k => g (.inr k)⟩
    obtain ⟨bx, cx⟩ := z x.boundaryLabel (fun u => a (hx.covered t u))
    rw [e] at a
    obtain ⟨by', cy⟩ := z y.boundaryLabel (fun u => a (hy.covered t u))
    exact ⟨bx.trans by'.symm, cx.trans cy.symm⟩
  exact PhasedTangle.ext (funext fun t => (both t).1) (funext fun t => (both t).2)

lemma Configuration.ext {x y : Holonomy.Configuration D F} (e : x.nodes = y.nodes) : x = y := by
  have wire := wire_eq x.generated y.generated e
  have ins : x.inscription = y.inscription := by
    rw [x.generated.inscription_eq_flatMap, y.generated.inscription_eq_flatMap, e]
  rcases x with ⟨⟨w, ⟨⟨n, f⟩, _⟩, g, l⟩, _⟩
  rcases y with ⟨⟨w', ⟨⟨n', f'⟩, _⟩, g', l'⟩, _⟩
  dsimp only at e wire
  subst w' l'
  change List.ofFn (fun i => (f i, g i)) = List.ofFn (fun i => (f' i, g' i)) at ins
  have len : n = n' := by simpa using congrArg List.length ins
  subst n'
  have h := List.ofFn_injective ins
  have : f = f' := funext fun i => congrArg Prod.fst (congrFun h i)
  have : g = g' := funext fun i => congrArg Prod.snd (congrFun h i)
  subst f' g'
  rfl

lemma PlacedWord.load_refl (n : PlacedWord h F) : n.postcompose (.refl F) = n := by
  rw [PlacedWord.postcompose, DirectEmbedding.compose_refl]

lemma PlacedWord.load_load (n : PlacedWord h F) (p : DirectEmbedding F G)
    (q : DirectEmbedding G H) :
    (n.postcompose p).postcompose q = n.postcompose (p.comp q) := by
  simp [PlacedWord.postcompose, DirectEmbedding.compose_assoc]

namespace Configuration

lemma nodes_vac : (Configuration.vac D F).nodes = [] := rfl

lemma nodes_seed (w) :
    (Configuration.ofWord D w).nodes =
      if w.n = 0 then [] else [⟨w, .refl Holonomy.disk⟩] := rfl

lemma nodes_shift (x : Holonomy.Configuration D F) (p : DirectEmbedding F G) :
    (x.pushforward p).nodes = x.nodes.map (·.postcompose p) := rfl

lemma nodes_join (x : Holonomy.Configuration D F) (y : Holonomy.Configuration D G)
    (p : SplitDirectEmbedding F G H) :
    (x.join p y).nodes =
      x.nodes.map (·.postcompose p.l) ++ y.nodes.map (·.postcompose p.r) := rfl

lemma seed_diskLabel : Configuration.ofWord D .nil = .vac D disk := ext rfl

lemma shift_refl (x : Holonomy.Configuration D F) : x.pushforward (.refl F) = x := by
  apply ext; simp -proj [nodes_shift, PlacedWord.load_refl]

lemma vac_shift (p : DirectEmbedding F G) :
    (Configuration.vac D F).pushforward p = .vac D G := ext rfl

lemma join_vac (p : SplitDirectEmbedding F G H) (x : Holonomy.Configuration D F) :
    x.join p (.vac D G) = x.pushforward p.l := by
  apply ext
  simp -proj [nodes_join, nodes_vac, nodes_shift]

def atWire (x : Holonomy.Configuration D F) {w : PhasedTangle (nil h F.cylinder)}
    (e : x.boundaryLabel = w) :
    Holonomy.Configuration D F where
  toDiskLabel := {x.toDiskLabel with boundaryLabel := w}
  generated := by cases e; exact x.generated

lemma atWire_eq (x : Holonomy.Configuration D F) {w : PhasedTangle (nil h F.cylinder)}
    (e : x.boundaryLabel = w) :
    x.atWire e = x := ext rfl

lemma torus_wire (D : AnnularModelAt R b models h) (w : Word h) :
    ((Configuration.ofWord D w).pushforward strip).boundaryLabel =
      (onTorus models.annulusInTorus R D.words).obj w := by
  change (R.emptyBoundaryOps.one h _ _ strip.toCylinderPlacement).obj (D.words.obj w) = _
  rw [toCylinderPlacement_strip]
  by_cases hw : w.n = 0
  · simp only [WordRealization.obj, ite_eq_left hw]
    exact R.emptyBoundaryOps.unary_empty ..
  · conv => rhs; rw [WordRealization.obj, ite_eq_right hw]
    rfl

abbrev torusConfig (D : AnnularModelAt R b models h) (w : Word h) :
    Holonomy.Configuration D torus :=
  ((ofWord D w).pushforward strip).atWire (torus_wire D w)

lemma ribbon_eq (D : AnnularModelAt R b models h) (w : Word h) :
    torusConfig D w = (ofWord D w).pushforward strip := ext rfl

lemma ribbon_diskLabel (D : AnnularModelAt R b models h) :
    torusConfig D .nil = vac D torus := ext rfl

lemma ribbon_here (D : AnnularModelAt R b models h) (w : Word h) (i) :
    (torusConfig D w).centers i = (1, 0) := by
  change (Circle.exp 0, (0 : Band)) = _
  simp

end Configuration

end Holonomy

end

end OAI.Geometry.ExoticSphere
