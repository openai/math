import OAI.Geometry.Manifold.Collars.EuclideanModels
import OAI.Geometry.Skein.LasagnaModule
import OAI.Topology.AlexanderSpanier.Cohomology

/-!
Labelled fillings modulo isotopy, insertion, reparametrization and linearity give the graded
morphism spaces for tangles.
-/

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

structure OrientedAmbient extends OpenManifold 4 where
  dir : X → Manifold.TangentOrientation.ModelOrientation atlas.E 4

abbrev fillingAmbient (W : Manifold.Collars.OrientedManifold 4) : OrientedAmbient :=
  ⟨W.toOpenManifold, W.orientation.field⟩

structure Label (K : BallOperations) where
  boundaryLink : FramedLink
  g : Bidegree
  x : K.Label boundaryLink g

structure InputBall (W : OrientedAmbient) where
  c : (TangleCategory.Euclidean 4).atlas.PartialDiffeo W.atlas
  covers : closedDisk 4 ⊆ c.source
  pos (x : AmbientSpace) (hx : x ∈ c.source) :
    ∃ h : (TangleCategory.Euclidean 4).atlas.LocalDiffeoAt W.atlas c x,
      Manifold.TangentOrientation.map (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv h) 4 (standardOrientation 4) = W.dir (c x)

structure LabelledBall (K : BallOperations) (W : OrientedAmbient) extends InputBall W where
  lbl : Label K

variable {K : BallOperations} {W W' : OrientedAmbient}

def InputBall.body (b : InputBall W) := b.c '' closedDisk 4

def InputBall.opening (b : InputBall W) := b.c '' disk 4

def LabelledBall.Disjoint (a b : LabelledBall K W) : Prop := _root_.Disjoint a.body b.body

structure Filling (K : BallOperations) (W : OrientedAmbient) where
  w : Frame W.toOpenManifold
  neat : Neat (n := 2) _ w
  list : List (LabelledBall K W)
  pair : list.Pairwise LabelledBall.Disjoint
  collar : ∀ i ∈ list, ∀ x ∈ closedDisk 4, pullFrame (TangleCategory.Euclidean 4) i.c w =ᶠ[𝓝 x] i.lbl.boundaryLink.cone.frame

def Filling.plain (W : OrientedAmbient) (w : Frame W.toOpenManifold) (h : Neat (n := 2) _ w) :
    TangleCategory.Filling K W := ⟨w, h,[], .nil, by simp⟩

def Filling.empty (W : OrientedAmbient) : TangleCategory.Filling K W :=
  .plain _ (fun _ => 0) (fun _ h => (h rfl).elim)

def Filling.exterior (s : TangleCategory.Filling K W) : Set W.X :=
  (⋃ i ∈ s.list, i.opening)ᶜ

def Filling.exteriorSurface (s : TangleCategory.Filling K W) : Set W.X :=
  s.exterior ∩ support s.w

def Filling.degree (s : TangleCategory.Filling K W) : Bidegree :=
  (s.list.map fun i => i.lbl.g).sum + (0, -Topology.AlexanderSpanier.χ s.exteriorSurface)

/-- Germ transport of a chart and label. -/
def LabelledBall.Reparametrization (f : W.X → W'.X) (i : LabelledBall K W) (j : LabelledBall K W') :
    Prop :=
  i.lbl = j.lbl ∧ ∀ x ∈ closedDisk 4, f ∘ i.c =ᶠ[𝓝 x] j.c

/-- Transport a list (one block). -/
def Filling.Sends (s : TangleCategory.Filling K W) (f : W.X → W'.X) :=
  List.Forall₂ (LabelledBall.Reparametrization f) s.list

structure BallOperation (K : BallOperations) (L : FramedLink) where
  n : ℕ
  l : Fin n → FramedLink
  g : Fin n → Bidegree
  input : K.Labels l g
  d : BallDiagram l L

variable {L : FramedLink}

def BallOperation.degree (D : BallOperation K L) := outputDegree D.g (K.qShift D.d)

def BallOperation.value (D : BallOperation K L) : K.Label L D.degree := K.enclose D.d D.g D.input

def BallOperation.Items (D : BallOperation K L) (c : AmbientSpace → W.X)
    (l : List (LabelledBall K W)) :
    Prop :=
  List.Forall₂ (fun i y =>
    y.lbl = ⟨D.l i, D.g i, D.input i⟩ ∧
    ∀ z ∈ closedDisk 4, c ∘ (D.d.ball i).chart =ᶠ[𝓝 z] y.c)
    (List.finRange D.n) l

def Filling.Insert (s t : TangleCategory.Filling K W) : Prop :=
  ∃ (r l m : List (LabelledBall K W)) (b : InputBall W) (L : FramedLink) (D : BallOperation K L),
    s.list = r ++ (⟨b, ⟨L, D.degree, D.value⟩⟩ :: l) ∧
    t.list = r ++ m ++ l ∧ D.Items b.c m ∧
    EqOn s.w t.w b.openingᶜ ∧
    EqOn (pullFrame (TangleCategory.Euclidean 4) b.c t.w) D.d.surface.frame (disk 4)

def LabelledBall.Reparametrizes (a b : LabelledBall K W) : Prop :=
  a.body = b.body ∧ a.opening = b.opening ∧
    ∃ f : LinkEquiv a.lbl.boundaryLink b.lbl.boundaryLink,
      (∀ z : ThreeSphere, a.c z = b.c (f.map z)) ∧
      b.lbl = ⟨_, a.lbl.g, K.reparam f _ a.lbl.x⟩

def Filling.Isotopic (a b : TangleCategory.Filling K W) : Prop :=
  ∃ f : ℝ → W.atlas.Diffeo W.atlas,
    (f 0 : W.X → W.X) = id ∧
    ((SmoothStructure.self ℝ (show Module.finrank ℝ ℝ = 1 by simp)).prod
      W.atlas).SmoothMap W.atlas (fun (r, x) => f r x) ∧
    (∃ s : Set W.X, IsCompact s ∧ ∀ r, EqOn (f r) id sᶜ) ∧
    a.w = pullFrame W.toOpenManifold (f 1) b.w ∧
    a.Sends (f 1) b.list

abbrev AdmissibleFamily (K : BallOperations) (W : OrientedAmbient) :=
  Set (TangleCategory.Filling K W)

abbrev Generator {P : AdmissibleFamily K W} (r : P) := Finsupp.single r (1 : ℂ)

def relist (l r : List (LabelledBall K W)) (b : InputBall W) {L : FramedLink} {g : Bidegree}
    (x : K.Label L g) :=
  l ++ (⟨b, ⟨L, g, x⟩⟩ :: r)

inductive Relation (P : AdmissibleFamily K W) : (P →₀ ℂ) → Prop
| move (a b : P) : a.1.Isotopic b.1 → Relation P (Generator a - Generator b)
| insert (a b : P) : a.1.Insert b.1 → Relation P (Generator a - Generator b)
| reparametrizes (a b : P) :
  List.Forall₂ LabelledBall.Reparametrizes a.1.list b.1.list → EqOn a.1.w b.1.w a.1.exterior →
  Relation P (Generator a - Generator b)
| permute (a b : P) l r i j :
  a.1.list = l ++ (i :: j :: r) → b.1.list = l ++ (j :: i :: r) →
  a.1.w = b.1.w →
  Relation P (Generator a - ((-1 : ℂ)^(i.lbl.g.1 * j.lbl.g.1)) • Generator b)
| linearity (a b c : P) l r h L g (x y : K.Label L g) (α β : ℂ) :
  a.1.list = relist l r h (α • x + β • y) →
  b.1.list = relist l r h x → c.1.list = relist l r h y →
  a.1.w = b.1.w → a.1.w = c.1.w →
  Relation P (Generator a - α • Generator b - β • Generator c)

def relationSpace (P : AdmissibleFamily K W) : Submodule ℂ (P →₀ ℂ) :=
  Submodule.span ℂ {u | Relation P u}

abbrev SkeinModule (P : AdmissibleFamily K W) := (P →₀ ℂ) ⧸ relationSpace P

def mkClass {P : AdmissibleFamily K W} (s : P) : SkeinModule P :=
  (relationSpace P).mkQ (Generator s)

def fills (K : BallOperations) (M : Manifold.Collars.CollaredPiece 3)
    (p : Link M.orientedBoundary) :
    AdmissibleFamily K (fillingAmbient M.inside) :=
  {s | Collared M s.w p.w ∧ RelCompact M s.exteriorSurface}

end

end OAI.Geometry.Skein.TangleCategory

/-! ## Geometry of holes -/

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Set Function Filter _root_.Topology Manifold.Gluing Skein

variable {K : BallOperations} {W V : OrientedAmbient}

namespace InputBall
variable (i : InputBall W)

theorem opening_subset : i.opening ⊆ i.body :=
  image_mono Metric.ball_subset_closedBall

theorem opening_nonempty : i.opening.Nonempty :=
  (Metric.nonempty_ball.mpr zero_lt_one).image _

theorem body_nonempty : i.body.Nonempty := i.opening_nonempty.mono i.opening_subset

theorem disk_subset : disk 4 ⊆ i.c.source :=
  Metric.ball_subset_closedBall.trans i.covers

theorem compact_body : IsCompact i.body :=
  (isCompact_closedBall ..).image_of_continuousOn
    (i.c.contMDiffOn_toFun.continuousOn.mono i.covers)

theorem open_opening : IsOpen i.opening :=
  i.c.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball i.disk_subset

theorem c_body {x : AmbientSpace} (hx : x ∈ i.c.source) :
    i.c x ∈ i.body ↔ x ∈ closedDisk 4 :=
  ⟨fun ⟨_, h, e⟩ => i.c.injOn (i.covers h) hx e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem c_opening {x : AmbientSpace} (hx : x ∈ i.c.source) :
    i.c x ∈ i.opening ↔ x ∈ disk 4 :=
  ⟨fun ⟨_, h, e⟩ => i.c.injOn (i.disk_subset h) hx e ▸ h, fun h => ⟨_, h, rfl⟩⟩

end InputBall

variable {f : W.X → V.X} {i : LabelledBall K W} {j : LabelledBall K V}

theorem LabelledBall.Reparametrization.chart (h : LabelledBall.Reparametrization f i j) :
    EqOn (f ∘ i.c) j.c (closedDisk 4) := fun x hx => (h.2 x hx).self_of_nhds

theorem LabelledBall.Reparametrization.body (h : LabelledBall.Reparametrization f i j) :
    f '' i.body = j.body :=
  (image_comp ..).symm.trans h.chart.image_eq

theorem LabelledBall.Reparametrization.opening (h : LabelledBall.Reparametrization f i j) :
    f '' i.opening = j.opening :=
  (image_comp ..).symm.trans (h.chart.mono Metric.ball_subset_closedBall).image_eq

def openings (l : List (LabelledBall K W)) := ⋃ i ∈ l, i.opening

def balls (l : List (LabelledBall K W)) := ⋃ i ∈ l, i.body

variable {l r : List (LabelledBall K W)} {s : List (LabelledBall K V)}

theorem mem_openings {x : W.X} : x ∈ openings l ↔ ∃ h ∈ l, x ∈ h.opening := by simp [openings]

theorem openings_nil : openings ([] : List (LabelledBall K W)) = ∅ := by simp [openings]

theorem openings_cons : openings (i :: l) = i.opening ∪ openings l := by
  ext; simp [mem_openings]

theorem openings_append : openings (l ++ r) = openings l ∪ openings r := by
  ext; simp [mem_openings, or_and_right, exists_or]

theorem openings_map (h : List.Forall₂ (LabelledBall.Reparametrization f) l s) :
    f '' openings l = openings s := by
  induction h with
  | nil => simp [openings_nil]
  | cons e _ ih => rw [openings_cons, image_union, ih, openings_cons, e.opening]

theorem mem_balls {x : W.X} : x ∈ balls l ↔ ∃ h ∈ l, x ∈ h.body := by simp [balls]

theorem balls_nil : balls ([] : List (LabelledBall K W)) = ∅ := by simp [balls]

theorem balls_cons : balls (i :: l) = i.body ∪ balls l := by
  ext; simp [mem_balls]

theorem balls_append : balls (l ++ r) = balls l ∪ balls r := by
  ext; simp [mem_balls, or_and_right, exists_or]

theorem balls_map (h : List.Forall₂ (LabelledBall.Reparametrization f) l s) :
    f '' balls l = balls s := by
  induction h with
  | nil => simp [balls_nil]
  | cons e _ ih => rw [balls_cons, image_union, ih, balls_cons, e.body]

theorem openings_subset : openings l ⊆ balls l :=
  iUnion₂_mono fun _ _ => InputBall.opening_subset _

theorem openings_open : IsOpen (openings l) :=
  isOpen_biUnion fun i _ => i.open_opening

theorem balls_compact (l : List (LabelledBall K W)) : IsCompact (balls l) :=
  l.finite_toSet.isCompact_biUnion fun i _ => i.compact_body

theorem pair_append :
    (l ++ r).Pairwise LabelledBall.Disjoint ↔ l.Pairwise LabelledBall.Disjoint ∧
      r.Pairwise LabelledBall.Disjoint ∧
      Disjoint (balls l) (balls r) := by
  simp only [List.pairwise_append, balls, disjoint_iUnion_left]
  simp [disjoint_iUnion_right, LabelledBall.Disjoint]

theorem pair_cons :
    (i :: l).Pairwise LabelledBall.Disjoint ↔ Disjoint i.body (balls l) ∧
      l.Pairwise LabelledBall.Disjoint := by
  simp [List.pairwise_cons, balls, disjoint_iUnion_right, LabelledBall.Disjoint]

namespace Filling

variable (b : TangleCategory.Filling K W)

theorem exterior_openings : b.exterior = (openings b.list)ᶜ := rfl

theorem exteriorSurface_openings : b.exteriorSurface = (openings b.list)ᶜ ∩ support b.w := rfl

theorem closed_exterior : IsClosed b.exterior := openings_open.isClosed_compl

theorem balls_closedManifold : (balls b.list)ᶜ ⊆ b.exterior :=
  compl_subset_compl.mpr openings_subset

theorem exteriorSurface_closedManifold {x : W.X} (hx : x ∉ balls b.list) :
    x ∈ b.exteriorSurface ↔ x ∈ support b.w :=
  and_iff_right (b.balls_closedManifold hx)

theorem disjoint {k : LabelledBall K W} (hi : i ∈ b.list) (hk : k ∈ b.list) (ne : i ≠ k) :
    Disjoint i.body k.body := by
  have : Std.Symm (@LabelledBall.Disjoint K W) := ⟨fun _ _ h => Disjoint.symm h⟩
  exact b.pair.forall hi hk ne

theorem exterior_avoids (hi : i ∈ b.list) : b.exterior ⊆ i.openingᶜ :=
  fun _ h t => h (mem_openings.mpr ⟨_, hi, t⟩)

theorem exterior_labelledBall (hi : i ∈ b.list) {x : W.X} (hx : x ∈ i.body) :
    x ∈ b.exterior ↔ x ∉ i.opening := by
  refine ⟨fun h => b.exterior_avoids hi h, fun h t => ?_⟩
  obtain ⟨k, hk, e⟩ := mem_openings.mp t
  by_cases eq : i = k
  · exact h (eq ▸ e)
  · exact disjoint_left.mp (b.disjoint hi hk eq) hx (k.opening_subset e)

theorem exterior_eventually_labelledBall [T2Space W.X]
    (hi : i ∈ b.list) {x : W.X} (hx : x ∈ i.body) :
    ∀ᶠ y in 𝓝 x, y ∈ b.exterior ↔ y ∉ i.opening := by
  have v : ∀ᶠ y in 𝓝 x, ∀ k ∈ b.list, i ≠ k → y ∉ k.body := by
    refine b.list.finite_toSet.eventually_all.mpr fun k hk => ?_
    by_cases eq : i = k
    · exact Eventually.of_forall fun _ n => (n eq).elim
    exact (k.compact_body.isClosed.isOpen_compl.eventually_mem
      (disjoint_left.mp (b.disjoint hi hk eq) hx)).mono fun _ e _ => e

  filter_upwards [v] with y he
  refine ⟨fun h => b.exterior_avoids hi h, fun h t => ?_⟩
  obtain ⟨k, hk, e⟩ := mem_openings.mp t
  by_cases eq : i = k
  · exact h (eq ▸ e)
  · exact he k hk eq (k.opening_subset e)

end Filling

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

abbrev openBall := (TangleCategory.Euclidean 4).restrict ⟨disk 4, Metric.isOpen_ball⟩

def ball : OrientedAmbient := ⟨openBall, fun _ => standardOrientation 4⟩

variable {K : BallOperations} {L : FramedLink}

open scoped Classical in
def toOpenBall : AmbientSpace → ball.X := fun x =>
  if h : x ∈ disk 4 then ⟨x, h⟩ else ⟨(0 : AmbientSpace), Metric.mem_ball_self (by norm_num)⟩

def Represents (D : BallOperation K L) (b : TangleCategory.Filling K ball) : Prop :=
  b.w = pullFrame ball.toOpenManifold (B := TangleCategory.Euclidean 4)
    (fun x => x.val) D.d.surface.frame ∧
  D.Items toOpenBall b.list

def ballFillings (K : BallOperations) (L : FramedLink) : AdmissibleFamily K ball :=
  {s | ∃ D : BallOperation K L, Represents D s}

open scoped DirectSum

abbrev GradedLabel (K : BallOperations) (L : FramedLink) := ⨁ g, K.Label L g

structure BallEvaluation (K : BallOperations) where
  exists_rep {L : FramedLink} (D : BallOperation K L) : ∃ b, Represents D b
  read (L : FramedLink) : SkeinModule (ballFillings K L) ≃ₗ[ℂ] GradedLabel K L
  eval_class {L : FramedLink} (D : BallOperation K L) {b : ballFillings K L} : Represents D b.val →
    read L (mkClass b) = DirectSum.of _ D.degree D.value

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

def interval (M : Manifold.Collars.OrientedManifold 3) : OrientedAmbient where
  toOpenManifold := M.toOpenManifold.prod openUnitInterval
  dir z := -(Orientation.extend M.atlas.dim (M.orientation.field z.1))

def HasBoundary (M : Manifold.Collars.CollaredPiece 2) {p : BoundaryPoints M} (a b : Tangle M p)
    (w : Frame (interval M.inside).toOpenManifold) : Prop :=
  ∃ d : OpenUnit,
    (∀ x t, t < d → w (x, t) = (a.w x).comp (.fst ..)) ∧
    (∀ x (t : OpenUnit), 1-t.val < d.val → w (x, t) = (b.w x).comp (.fst ..)) ∧
    (let U := (M.bd.prod openUnitInterval).prod openUnitInterval
     ∀ x s t, s < d →
       pullFrame U (B := (interval M.inside).toOpenManifold) (Prod.map M.body.innerCollar id) w
         ((x, s), t) =
       pullFrame U (B := M.bd) (fun z => z.1.1) p.w ((x, s), t))

def Films (K : BallOperations) {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
    (a b : Tangle M p) :
    AdmissibleFamily K (interval M.inside) :=
  {s | HasBoundary M a b s.w ∧ IsClosed s.exteriorSurface ∧
    IsCompact (closure (Prod.map M.interiorInclusion (Subtype.val : OpenUnit → ℝ) '' s.exteriorSurface))}

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
  {a : Tangle M p}

def ProductFilling (s : Films K a a) : Prop :=
  s.1.list = [] ∧
  s.1.w = pullFrame (interval M.inside).toOpenManifold Prod.fst a.w

def lower (t : OpenUnit) : OpenUnit :=
  ⟨t/2, by rcases t with ⟨t, h₁, h₂⟩; constructor <;> dsimp <;> linarith⟩

def upper (t : OpenUnit) : OpenUnit :=
  ⟨(1+t.val)/2, by rcases t with ⟨t, h₁, h₂⟩; constructor <;> dsimp <;> linarith⟩

def Join {b c : Tangle M p} (r : Films K b c) (s : Films K a b) (t : Films K a c) : Prop :=
  let W := (interval M.inside).toOpenManifold
  pullFrame W (B := W) (Prod.map id lower) t.1.w = s.1.w ∧
  pullFrame W (B := W) (Prod.map id upper) t.1.w = r.1.w ∧
  (∀ x, t.1.w (x, ⟨1/2, by norm_num⟩) = (b.w x).comp (.fst ..)) ∧
  ∃ l m, r.1.Sends (W' := interval M.inside) (Prod.map id upper) l ∧ s.1.Sends (W' := interval M.inside) (Prod.map id lower) m ∧
    t.1.list = l ++ m

def degree {b : Tangle M p} (s : Films K a b) : Bidegree :=
  s.1.degree + (0, ((support p.w).ncard : ℤ)/2)

abbrev Hom (K : BallOperations) {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
    (a b : Tangle M p) :=
  SkeinModule (Films K a b)

/-- The ordinary category for all 3-chambers. -/
structure FilmComposition (K : BallOperations) where
  id {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} (a : Tangle M p) : Hom K a a
  comp {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b c : Tangle M p} :
    Hom K b c →ₗ[ℂ] Hom K a b →ₗ[ℂ] Hom K a c
  id_eq {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} (a : Tangle M p) :
    ∃ s : Films K a a, ProductFilling s ∧ id a = mkClass s
  comp_eq {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b c : Tangle M p}
      (r : Films K b c) (s : Films K a b) :
    ∃ t, Join r s t ∧ comp (mkClass r) (mkClass s) = mkClass t
  left {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b : Tangle M p} (x : Hom K a b) :
    comp (id b) x = x
  right {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b : Tangle M p} (x : Hom K a b) :
    comp x (id a) = x
  assoc {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b c d : Tangle M p}
      (z : Hom K c d) (y : Hom K b c) (x : Hom K a b) :
    comp (comp z y) x = comp z (comp y x)

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Skein

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
  {a b : Tangle M p}

def Homogeneous (g : Bidegree) (x : Hom K a b) : Prop :=
  x ∈ Submodule.span ℂ {y : Hom K a b | ∃ s, mkClass s = y ∧ degree s = g}

lemma homogeneous_mkClass (s : Films K a b) : Homogeneous (degree s) (mkClass s) :=
  Submodule.subset_span ⟨s, rfl, rfl⟩

abbrev UnlabelledFilm (K : BallOperations) {M : Manifold.Collars.CollaredPiece 2}
    {p : BoundaryPoints M} (a b : Tangle M p) :=
  {s : Films K a b // s.val.list = []}

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

variable {M N : OpenManifold 2}

def FramedPoints.ends (p : FramedPoints M) (q : FramedPoints N) : FramedPoints (M.sum N) where
  sites := p.sites.disjSum q.sites
  atSite := by
    rintro (x|x) h
    · exact (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv
          (M.atlas.localDiffeo_inl N.atlas x)).symm.trans
        (p.atSite x (Finset.inl_mem_disjSum.mp h))
    · exact (Manifold.TangentOrientation.AtlasOrientation.derivativeEquiv
          (M.atlas.localDiffeo_inr N.atlas x)).symm.trans
        (q.atSite x (Finset.inr_mem_disjSum.mp h))

abbrev Configuration (Y : Manifold.Collars.OrientedManifold 2) := FramedPoints Y.toOpenManifold

abbrev CylinderTangle {Y : Manifold.Collars.OrientedManifold 2} (p q : Configuration Y) :=
  Tangle Y.cylinder (p.ends q)

abbrev emptyConfig (Y : Manifold.Collars.OrientedManifold 2) : Configuration Y :=
  FramedPoints.empty _

def emptyTangle (Y : Manifold.Collars.OrientedManifold 2) :
    CylinderTangle (emptyConfig Y) (emptyConfig Y) :=
  Tangle.nil _ (by simp [emptyConfig, FramedPoints.empty, FramedPoints.ends]; rfl)

variable {Y : Manifold.Collars.OrientedManifold 2}
open scoped Classical

def positiveAt (p : Configuration Y) (x : Y.X) : Bool :=
  decide (∃ h : x ∈ p.sites,
    Manifold.TangentOrientation.map (p.atSite x h) 2 (Y.orientation.field x) = standardOrientation 2)

def charge (p : Configuration Y) : ℤ :=
  ∑ x ∈ p.sites, if positiveAt p x then 1 else -1

variable {p q r : Configuration Y}

abbrev cylinder (Y : Manifold.Collars.OrientedManifold 2) := Y.toOpenManifold.prod openBand

def Straight (a : CylinderTangle p p) : Prop :=
  a.w = pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst p.w

def leftHalf (x : Band) : Band :=
  ⟨(x.val-1)/2, by rcases x with ⟨x, h, k⟩; constructor <;> dsimp <;> linarith⟩

def rightHalf (x : Band) : Band :=
  ⟨(x.val+1)/2, by rcases x with ⟨x, h, k⟩; constructor <;> dsimp <;> linarith⟩

def Stacked (a : CylinderTangle p q) (b : CylinderTangle q r) (c : CylinderTangle p r) : Prop :=
  pullFrame (cylinder Y) (B := cylinder Y) (Prod.map id leftHalf) c.w = a.w ∧
  pullFrame (cylinder Y) (B := cylinder Y) (Prod.map id rightHalf) c.w = b.w ∧
  (∀ x, c.w (x, 0) = pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst q.w (x, 0))

end

end OAI.Geometry.Skein.TangleCategory

namespace OAI.Geometry.Skein.TangleCategory

noncomputable section

open Manifold.Gluing Manifold.Cutting Set Filter Function
open scoped _root_.Manifold _root_.Topology
open Skein

structure Site where
  m : Manifold.Collars.CollaredPiece 2
  p : BoundaryPoints m

abbrev Site.obj (A : Site) := Tangle A.m A.p

variable {A B C : Site}

abbrev Placement (A B : Site) := Manifold.Collars.OrientedEmbedding A.m.inside B.m.inside

structure UnaryPlacement (A B : Site) where
  s : Placement A B
  obj : A.obj → B.obj
  inner (a) : pullFrame _ s.f (obj a).w = a.w
  outside (a b) : EqOn (obj a).w (obj b).w (range s.f)ᶜ

structure BinaryPlacement (A B C : Site) where
  l : Placement A C
  r : Placement B C
  disjointRanges : Disjoint (range l.f) (range r.f)
  obj : A.obj → B.obj → C.obj
  innerL (a b) : pullFrame _ l.f (obj a b).w = a.w
  innerR (a b) : pullFrame _ r.f (obj a b).w = b.w
  outside (a b c d) : EqOn (obj a b).w (obj c d).w (range l.f ∪ range r.f)ᶜ

variable {K : BallOperations}

def SupportedIn {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M} {a b : Tangle M p}
    (d : Films K a b) (u : Set M.inside.X) : Prop :=
  EqOn d.1.w (pullFrame (interval M.inside).toOpenManifold Prod.fst a.w) (Prod.fst ⁻¹' u)

abbrev Site.band (A : Site) := interval A.m.inside

def RestrictsTo (s : Placement A B) (i : TangleCategory.Filling K A.band)
    (j : TangleCategory.Filling K B.band)
    (l : List (LabelledBall K B.band)) : Prop :=
  i.Sends (W' := B.band) (Prod.map s.f id) l ∧
  pullFrame A.band.toOpenManifold (B := B.band.toOpenManifold) (Prod.map s.f id) j.w = i.w

structure FillingOperations (K : BallOperations) where
  one {A B : Site} (p : UnaryPlacement A B) {a b : A.obj} :
    Hom K a b →ₗ[ℂ] Hom K (p.obj a) (p.obj b)
  two {A B C : Site} (p : BinaryPlacement A B C) {a a' : A.obj} {b b' : B.obj} :
    Hom K a a' →ₗ[ℂ] Hom K b b' →ₗ[ℂ] Hom K (p.obj a b) (p.obj a' b')
  unary {A B : Site} (p : UnaryPlacement A B) {a b : A.obj} (i : Films K a b) :
    ∃ d : Films K (p.obj a) (p.obj b), RestrictsTo p.s i.1 d.1 d.1.list ∧
      SupportedIn d (range p.s.f)ᶜ ∧ one p (mkClass i) = mkClass d
  binary {A B C : Site} (p : BinaryPlacement A B C) {a a' : A.obj} {b b' : B.obj}
      (i : Films K a a') (j : Films K b b') :
    ∃ (d : Films K (p.obj a b) (p.obj a' b')), ∃ l r, d.1.list = l ++ r ∧
      RestrictsTo p.l i.1 d.1 l ∧ RestrictsTo p.r j.1 d.1 r ∧
      SupportedIn d (range p.l.f ∪ range p.r.f)ᶜ ∧
      two p (mkClass i) (mkClass j) = mkClass d

abbrev ClosedSite (m : Manifold.Collars.CollaredPiece 2) : Site := ⟨m, FramedPoints.empty _⟩

abbrev spanSite (Y : Manifold.Collars.OrientedManifold 2) (p q : Configuration Y) : Site :=
  ⟨Y.cylinder, p.ends q⟩

def UnaryPlacement.bare (p : UnaryPlacement A B) : Prop := ∀ a, support (p.obj a).w ⊆ range p.s.f

def BinaryPlacement.bare (p : BinaryPlacement A B C) : Prop :=
  ∀ a b, support (p.obj a b).w ⊆ range p.l.f ∪ range p.r.f

structure SplitPlace {n : ℕ} (X Y Z : Manifold.Collars.OrientedManifold n) where
  l : Manifold.Collars.OrientedEmbedding X Z
  r : Manifold.Collars.OrientedEmbedding Y Z
  disjointRanges : Disjoint (range l.f) (range r.f)

structure TangleOperations where
  unit {Y : Manifold.Collars.OrientedManifold 2} (p : Configuration Y) : CylinderTangle p p
  isUnit {Y : Manifold.Collars.OrientedManifold 2} (p : Configuration Y) : Straight (unit p)

  stack {Y : Manifold.Collars.OrientedManifold 2} (p q r : Configuration Y) :
    BinaryPlacement (spanSite Y p q) (spanSite Y q r) (spanSite Y p r)
  stack_eq {Y : Manifold.Collars.OrientedManifold 2} (p q r : Configuration Y) :
    (stack p q r).l.f = Prod.map id leftHalf ∧
    (stack p q r).r.f = Prod.map id rightHalf ∧
    ∀ a b, Stacked (p := p) (q := q) (r := r) a b ((stack p q r).obj a b)

  send {X Y : Manifold.Collars.OrientedManifold 2} (e : Manifold.Collars.OrientedEmbedding X Y) : Configuration X → Configuration Y
  sends {X Y : Manifold.Collars.OrientedManifold 2} (e : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X) :
    pullFrame X.toOpenManifold e.f (send e p).w = p.w ∧ support (send e p).w ⊆ range e.f
  «over» {X Y : Manifold.Collars.OrientedManifold 2} (e : Manifold.Collars.OrientedEmbedding X Y) (p q : Configuration X) :
    UnaryPlacement (spanSite X p q) (spanSite Y (send e p) (send e q))
  over_eq {X Y : Manifold.Collars.OrientedManifold 2} (e : Manifold.Collars.OrientedEmbedding X Y) (p q : Configuration X) :
    («over» e p q).s.f = Prod.map e.f id ∧ («over» e p q).bare

  union {X Y Z : Manifold.Collars.OrientedManifold 2} (e : SplitPlace X Y Z) (a : Configuration X) (b : Configuration Y) : Configuration Z
  union_eq {X Y Z : Manifold.Collars.OrientedManifold 2} (e : SplitPlace X Y Z) (a : Configuration X) (b : Configuration Y) :
    (union e a b).w = (send e.l a).w + (send e.r b).w
  beside {X Y Z : Manifold.Collars.OrientedManifold 2} (e : SplitPlace X Y Z)
      (a c : Configuration X) (b d : Configuration Y) :
    BinaryPlacement (spanSite X a c) (spanSite Y b d) (spanSite Z (union e a b) (union e c d))
  beside_eq {X Y Z : Manifold.Collars.OrientedManifold 2} (e : SplitPlace X Y Z)
      (a c : Configuration X) (b d : Configuration Y) :
    let p := beside e a c b d
    p.l.f = Prod.map e.l.f id ∧ p.r.f = Prod.map e.r.f id ∧ p.bare

  inOne {M N : Manifold.Collars.CollaredPiece 2} (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    UnaryPlacement (ClosedSite M) (ClosedSite N)
  inOne_eq {M N : Manifold.Collars.CollaredPiece 2} (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (inOne e).s = e ∧ (inOne e).bare
  inTwo {L M N : Manifold.Collars.CollaredPiece 2} (e : SplitPlace L.inside M.inside N.inside) :
    BinaryPlacement (ClosedSite L) (ClosedSite M) (ClosedSite N)
  inTwo_eq {L M N : Manifold.Collars.CollaredPiece 2} (e : SplitPlace L.inside M.inside N.inside) :
    (inTwo e).l = e.l ∧ (inTwo e).r = e.r ∧ (inTwo e).bare

structure Placements (K : BallOperations) extends TangleOperations, FillingOperations K

end

end OAI.Geometry.Skein.TangleCategory
