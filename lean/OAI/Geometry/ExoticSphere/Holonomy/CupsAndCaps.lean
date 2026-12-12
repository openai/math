import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure
import OAI.Geometry.Skein.CupCap.SnakeIsotopies
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.Cylinder.Gluing
import OAI.Geometry.Skein.CylinderMovie.Composition

/-!
Cup and cap placements give a zigzag in the disk and a closed strand around the annulus.
-/

/-!
## Knot

For the bare torus sheet calculation.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy.StrandDiagrams

open Set Function
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.CylinderMovie

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModelAt R b models .bare}
variable {F G H : ProductChart}
variable {m n k l : ℕ}
variable {K : BallOperations} {Q : FilmEvaluation K R}

def digits (w : Fin n → Bool) : Word .bare :=
  ⟨⟨n, w⟩, nofun⟩

abbrev TensorIndex (n : ℕ) := Fin n → BasisIndex

abbrev TensorMatrix (m n : ℕ) := Matrix (TensorIndex n) (TensorIndex m) ℂ

structure Label (D : AnnularModelAt R b models .bare) (F : ProductChart) (n : ℕ) where
  boundaryLabel : EnhancedSewing.PhasedTangle (nil .bare F.cylinder)
  word : Fin n → Bool
  centers : Fin n → F.surface.X
  nodes : List (PlacedWord .bare F)
  generated : Generated D ⟨boundaryLabel, digits word, centers, nodes⟩

namespace Label

def configuration (x : Label D F n) : Configuration D F :=
  ⟨_, x.generated⟩

def recover (x : Configuration D F) : Label D F x.word.n :=
  ⟨x.boundaryLabel, x.word.sign, x.centers, x.nodes, x.generated⟩

lemma ext {x y : Label D F n} (h : x.nodes = y.nodes) : x = y := by
  have e : x.configuration = y.configuration := Configuration.ext h
  have eh : HEq (recover x.configuration) (recover y.configuration) := by rw [e]
  exact eq_of_heq eh

def vac (D : AnnularModelAt R b models .bare) (F : ProductChart) : Label D F 0 :=
  recover (.vac D F)

def ofWord (D : AnnularModelAt R b models .bare) (w : Fin n → Bool) : Label D Holonomy.disk n :=
  recover (.ofWord D (digits w))

def pushforward (p : DirectEmbedding F G) (x : Label D F n) : Label D G n :=
  recover (x.configuration.pushforward p)

def join (p : SplitDirectEmbedding F G H) (x : Label D F m) (y : Label D G n) : Label D H (m + n) :=
  recover (x.configuration.join p y.configuration)

lemma nodes_shift (p : DirectEmbedding F G) (x : Label D F n) :
    (x.pushforward p).nodes = x.nodes.map (·.postcompose p) := rfl

lemma nodes_join (p : SplitDirectEmbedding F G H) (x : Label D F m) (y : Label D G n) :
    (x.join p y).nodes =
    x.nodes.map (·.postcompose p.l) ++ y.nodes.map (·.postcompose p.r) := rfl

lemma vac_shift (p : DirectEmbedding F G) : (vac D F).pushforward p = vac D G := ext rfl

lemma vac_join (p : SplitDirectEmbedding F G H) (y : Label D G 1) :
    (vac D F).join p y = y.pushforward p.r := ext rfl

lemma join_vac (p : SplitDirectEmbedding F G H) (x : Label D F n) :
    x.join p (vac D G) = x.pushforward p.l := ext (congrArg
      (fun c => c.nodes) (Configuration.join_vac p x.configuration))

open Skein.FramedFamily in
lemma wire_mem {h : PhaseMode} {D : AnnularModelAt R b models h}
    {x y : DiskLabel h F} (hx : Generated D x) (hy : Generated D y)
    (e : ∀ n, n ∈ x.nodes ↔ n ∈ y.nodes) : x.boundaryLabel = y.boundaryLabel := by
  have both (t) :
      x.boundaryLabel.tangle.w t = y.boundaryLabel.tangle.w t ∧ x.boundaryLabel.phase t =
        y.boundaryLabel.phase t := by
    by_cases a : ∃ a ∈ x.nodes, t ∈ range a.directEmbedding.toCylinderPlacement.f
    · obtain ⟨n, hn, s, rfl⟩ := a
      have b := hx.restrictsTo n hn
      have c := hy.restrictsTo n ((e n).mp hn)
      exact ⟨(LocalDiffeoAt.cancel (n.directEmbedding.toCylinderPlacement.preservesOrientation.regular s)).mp
        (congrFun (b.w.trans c.w.symm) _), congrFun (b.u.trans c.u.symm) _⟩
    have z (w : EnhancedSewing.PhasedTangle (nil h F.cylinder)) (g : ¬ InSupport w t) :
        w.tangle.w t = 0 ∧ w.phase t = 1 :=
      ⟨by_contradiction fun k => g (.inl k), by_contradiction fun k => g (.inr k)⟩
    obtain ⟨bx, cx⟩ := z x.boundaryLabel (fun u => a (hx.covered t u))
    simp_rw [e] at a
    obtain ⟨by', cy⟩ := z y.boundaryLabel (fun u => a (hy.covered t u))
    exact ⟨bx.trans by'.symm, cx.trans cy.symm⟩
  exact PhasedTangle.ext (funext fun t => (both t).1) (funext fun t => (both t).2)

lemma wire_switch (p : SplitDirectEmbedding F G H) (x : Label D F m) (y : Label D G n) :
    (x.join p y).boundaryLabel = (y.join p.switch x).boundaryLabel :=
  wire_mem (x.join p y).generated (y.join p.switch x).generated (fun a => by
    change a ∈ (x.join p y).nodes ↔ a ∈ (y.join p.switch x).nodes
    rw [nodes_join, nodes_join, List.mem_append, List.mem_append]
    exact or_comm)

end Label

structure Isotopy (K : BallOperations) (x : Label D F m) (y : Label D F n) where
  movie : WireMovie K x.boundaryLabel y.boundaryLabel

namespace Isotopy

variable {x : Label D F m} {y : Label D F n} {z : Label D F k}

def castEndpoints {x' : Label D F m} {y' : Label D F n}
    (s : StrandDiagrams.Isotopy K x y) (e : x = x') (f : y = y') : StrandDiagrams.Isotopy K x' y' :=
  ⟨castEnds s.movie
    (congrArg (fun a => decoratedTangle a.boundaryLabel) e)
    (congrArg (fun a => decoratedTangle a.boundaryLabel) f)⟩

def changeSource {x' : Label D F k}
    (s : StrandDiagrams.Isotopy K x y) (e : x'.boundaryLabel = x.boundaryLabel) :
      StrandDiagrams.Isotopy K x' y :=
  ⟨castEnds s.movie (congrArg decoratedTangle e.symm) rfl⟩

variable [HasMovieOperations]

def id (K : BallOperations) (x : Label D F m) : StrandDiagrams.Isotopy K x x :=
  ⟨idle K (decoratedTangle x.boundaryLabel)⟩

def comp (s : StrandDiagrams.Isotopy K y z) (t : StrandDiagrams.Isotopy K x y) :
    StrandDiagrams.Isotopy K x z :=
  ⟨splice s.movie t.movie⟩

def pushforward (p : DirectEmbedding F G) (s : StrandDiagrams.Isotopy K x y) :
    StrandDiagrams.Isotopy K (x.pushforward p) (y.pushforward p) :=
  ⟨mapWire (p.unaryOperation R _) s.movie⟩

def join (p : SplitDirectEmbedding F G H) (s : StrandDiagrams.Isotopy K x y)
    {x' : Label D G k} {y' : Label D G l} (t : StrandDiagrams.Isotopy K x' y') :
    StrandDiagrams.Isotopy K (x.join p x') (y.join p y') :=
  ⟨pairWire (p.two R _) s.movie t.movie⟩

variable (A : HolonomyReader D) (P : GradedEvaluation Q)

def value (ρ : LocalSystem F.surface.X) (s : StrandDiagrams.Isotopy K x y) : TensorMatrix m n :=
  A.read ρ x.configuration y.configuration (P.evaluate s.movie)

lemma value_sew (ρ : LocalSystem F.surface.X) {x' : Label D F m} {y' : Label D F n}
    (s : StrandDiagrams.Isotopy K x y) (e : x = x') (f : y = y') :
    (s.castEndpoints e f).value A P ρ = s.value A P ρ := by subst x' y'; rfl

lemma value_id (hf : F.Decomposable) (ρ : LocalSystem F.surface.X) (x : Label D F m) :
    (id K x).value A P ρ = 1 := by
  dsimp only [value, id]
  erw [P.idle]
  exact A.map_id hf _ _

lemma value_comp (hf : F.Decomposable) (ρ : LocalSystem F.surface.X)
    (s : StrandDiagrams.Isotopy K y z)
    (t : StrandDiagrams.Isotopy K x y) :
    (s.comp t).value A P ρ = s.value A P ρ * t.value A P ρ := by
  dsimp only [value, comp]
  rw [P.splice]
  exact A.map_comp hf ρ x.configuration y.configuration z.configuration _ _

lemma value_shift (hf : F.Decomposable) (hg : G.Decomposable) (p : DirectEmbedding F G)
    (ρ : LocalSystem G.surface.X)
    (s : StrandDiagrams.Isotopy K x y) :
    (s.pushforward p).value A P ρ = s.value A P (p.pull ρ) := by
  dsimp only [value, pushforward]
  rw [P.placeUnary]
  exact A.map_embedding hf hg p ρ x.configuration y.configuration _

lemma value_join (hf : F.Decomposable) (hg : G.Decomposable) (hh : H.Decomposable)
    (p : SplitDirectEmbedding F G H) (ρ : LocalSystem H.surface.X)
      (s : StrandDiagrams.Isotopy K x y)
    {x' : Label D G k} {y' : Label D G l} (t : StrandDiagrams.Isotopy K x' y') (i j a b) :
    (s.join p t).value A P ρ (Fin.append i a) (Fin.append j b) =
    s.value A P (p.l.pull ρ) i j * t.value A P (p.r.pull ρ) a b := by
  dsimp only [value, join]
  rw [P.pair]
  exact A.map_tensor hf hg hh p ρ x.configuration y.configuration x'.configuration y'.configuration
    _ _ i j a b

private def via {a b : EnhancedSewing.PhasedTangle (nil .bare F.cylinder)}
    (e : a = b) : (R.emptyBoundaryCategory .bare _).cohomHom a b :=
  e ▸ (R.emptyBoundaryCategory _ _).one a

private lemma evaluation_castSource {a b c : EnhancedSewing.PhasedTangle (nil .bare F.cylinder)}
    (s : WireMovie K b c) (e : a = b) :
    P.evaluate (x := a) (castEnds s (congrArg decoratedTangle e.symm) rfl)
      = P.evaluate s ⋄ via e := by
  subst a
  change P.evaluate s = P.evaluate s ⋄ (R.emptyBoundaryCategory .bare _).one b
  rw [Morita.cohomComp_id]

def turn (ρ : LocalSystem F.surface.X) (x' : Label D F k)
    (x : Label D F m) (e : x'.boundaryLabel = x.boundaryLabel) : TensorMatrix k m :=
  A.read ρ x'.configuration x.configuration (Configuration.cross _ _ e)

lemma value_undo (hf : F.Decomposable) (ρ : LocalSystem F.surface.X)
    (s : StrandDiagrams.Isotopy K x y)
    {x' : Label D F k} (e : x'.boundaryLabel = x.boundaryLabel) :
    (s.changeSource e).value A P ρ = s.value A P ρ *
      turn A ρ x' x e := by
  dsimp only [value, changeSource]
  rw [evaluation_castSource P]
  exact A.map_comp hf ρ x'.configuration x.configuration y.configuration _ _

end Isotopy

open Isotopy

structure ZigzagPlacement (i l : SplitDirectEmbedding Holonomy.disk Holonomy.disk
      Holonomy.disk) where
  j : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk
  k : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk
  left : i.l.comp j.l = k.l
  middle : i.r.comp j.l = l.l.comp k.r
  right : j.r = l.r.comp k.r

variable {i l₀ : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk}

lemma ZigzagPlacement.join_assoc (p : ZigzagPlacement i l₀) (x y : Label D Holonomy.disk 1) :
    (x.join i y).join p.j x = x.join p.k (y.join l₀ x) := by
  apply Label.ext
  simp -proj [Label.nodes_join, Function.comp_def, PlacedWord.load_load,
    p.left, p.right, p.middle]

/-- Placement around the loop. -/
structure LoopPlacement (i l : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk) where
  band : DirectEmbedding Holonomy.disk torus
  join : DirectEmbedding Holonomy.disk torus
  left_eq_right : i.l.comp band = l.r.comp join
  right_eq_left : i.r.comp band = l.l.comp join

lemma LoopPlacement.shift_join (q : LoopPlacement i l₀) (x y : Label D Holonomy.disk 1) :
    (x.join i y).pushforward q.band = (x.join l₀.switch y).pushforward q.join := by
  apply Label.ext
  simp -proj [Label.nodes_join, Label.nodes_shift,
    Function.comp_def, PlacedWord.load_load, SplitDirectEmbedding.switch, q.left_eq_right, q.right_eq_left]

variable [HasMovieOperations] {x y : Label D Holonomy.disk 1}
variable (cup : StrandDiagrams.Isotopy K (.vac D Holonomy.disk) (x.join i y))
variable (cap : StrandDiagrams.Isotopy K (y.join l₀ x) (.vac D Holonomy.disk))

def zig (p : ZigzagPlacement i l₀) :
    StrandDiagrams.Isotopy K (x.pushforward p.j.r) (x.pushforward p.k.l) :=
  (((Isotopy.id K x).join p.k cap).castEndpoints rfl (Label.join_vac p.k x)).comp
    ((cup.join p.j (Isotopy.id K x)).castEndpoints (Label.vac_join p.j x) (p.join_assoc x y))

/-- The loop. -/
def loop (q : LoopPlacement i l₀) :
    StrandDiagrams.Isotopy K (.vac D torus) (.vac D torus) :=
  (((cap.changeSource (x' := x.join l₀.switch y) (Label.wire_switch l₀ y x).symm).pushforward
        q.join).castEndpoints rfl
    (Label.vac_shift q.join)).comp
    ((cup.pushforward q.band).castEndpoints (Label.vac_shift q.band) (q.shift_join x y))

/-! ## Matrix identity -/

omit [HasMovieOperations] in
private lemma sum_cols (m n) (f : TensorIndex (m+n) → ℂ) :
    ∑ i, f i = ∑ i : TensorIndex m, ∑ j : TensorIndex n, f (Fin.append i j) := by
  rw [← (Fin.appendEquiv m n).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Cap with opposite input order. -/
private lemma undo_cap (A : HolonomyReader D) (P : GradedEvaluation Q) (sw : SymmetricOnDisks A)
    (ρ : LocalSystem Holonomy.disk.surface.X) (a : TensorIndex 0) (b c : TensorIndex 1) :
    (cap.changeSource (x' := x.join l₀.switch y) (Label.wire_switch l₀ y x).symm).value A P ρ a
      (Fin.append b c) =
    cap.value A P ρ a (Fin.append c b) := by
  rw [value_undo A P disk_decomposable, Matrix.mul_apply, sum_cols 1 1]
  have g (j k : TensorIndex 1) :
      turn A ρ (x.join l₀.switch y) (y.join l₀ x) (Label.wire_switch _ y x).symm
        (Fin.append j k) (Fin.append b c) =
      if b = k ∧ c = j then 1 else 0 :=
    sw l₀.switch _ _ _ _ _ _ _ _
  simp [g, mul_ite, ite_and]

omit [HasMovieOperations] in
private lemma reassoc (i j k : TensorIndex 1) :
    Fin.append (Fin.append i j) k = Fin.append i (Fin.append j k) := by
  funext a
  fin_cases a <;> rfl

private lemma zig_entry (A : HolonomyReader D) (P : GradedEvaluation Q)
    (p : ZigzagPlacement i l₀) (ρ : LocalSystem Holonomy.disk.surface.X) (a a' : TensorIndex 1)
    (b : TensorIndex 0) :
    (zig cup cap p).value A P ρ a a' =
      ∑ c : TensorIndex 1,
        cap.value A P (p.k.r.pull ρ) b (Fin.append c a') *
        cup.value A P (p.j.l.pull ρ) (Fin.append a c) b := by
  rw [zig, value_comp A P disk_decomposable, value_sew, value_sew,
    Matrix.mul_apply, sum_cols 1 (1+1)]
  simp_rw [sum_cols 1 1]
  have lhs (d : TensorIndex 1) (w : TensorIndex (1+1)) :
      value A P ρ ((Isotopy.id K x).join p.k cap) a (Fin.append d w) =
        if a = d then cap.value A P (p.k.r.pull ρ) b w else 0 := by
    have eb : Fin.append a b = a := by funext i; fin_cases i; rfl
    conv_lhs => rw [← eb]
    rw [value_join A P disk_decomposable disk_decomposable disk_decomposable,
        value_id A P disk_decomposable]
    simp [Matrix.one_apply]
  have rhs (d c e : TensorIndex 1) :
      value A P ρ (cup.join p.j (Isotopy.id K x))
        ((Fin.append d (Fin.append c e)) : TensorIndex (1+(1+1))) a' =
        if e = a' then cup.value A P (p.j.l.pull ρ) (Fin.append d c) b else 0 := by
    have eb : Fin.append b a' = a' := by funext i; fin_cases i; rfl
    conv_lhs => rw [← eb, ← reassoc]
    rw [value_join A P disk_decomposable disk_decomposable disk_decomposable,
        value_id A P disk_decomposable]
    simp [Matrix.one_apply]
  simp [lhs, rhs, mul_ite, ite_mul]

lemma loop_trace_zig (hs : torus.Decomposable)
    (A : HolonomyReader D) (P : GradedEvaluation Q) (sw : SymmetricOnDisks A)
    (p : ZigzagPlacement i l₀) (q : LoopPlacement i l₀)
    (ρ : LocalSystem Holonomy.disk.surface.X) (τ : LocalSystem torus.surface.X)
    (L : p.j.l.pull ρ = q.band.pull τ) (R : p.k.r.pull ρ = q.join.pull τ) :
    (loop cup cap q).value A P τ = ((zig cup cap p).value A P ρ).trace • 1 := by
  rw [loop, value_comp A P hs, value_sew, value_sew,
    value_shift A P disk_decomposable hs, value_shift A P disk_decomposable hs]
  ext a b
  obtain rfl : b = a := Subsingleton.elim ..
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.mul_apply, sum_cols 1 1, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.diag_apply, zig_entry _ _ _ _ _ _ _ _ b, L, R]
    exact Finset.sum_congr rfl fun k _ => by rw [undo_cap _ _ _ sw]

end Holonomy.StrandDiagrams

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy.StrandDiagrams

open Set Function
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.CylinderMovie

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModelAt R b models .bare}
variable {F G H : ProductChart}
variable {m n k l : ℕ}
variable {K : BallOperations} {Q : FilmEvaluation K R}

open Skein.CylinderReparam LittleDisks Skein.Cylinder

def placeAt (g : Interval) : DirectEmbedding Holonomy.disk disk :=
  .straight _ _ {
    f := Prod.map id g.bandMap
    preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.bandOrientation).prod (Rect.positive_endpoint g)
    inj := injective_id.prodMap fun _ _ h => Subtype.ext (g.inj (congrArg Subtype.val h))
  }

lemma placeAt_mul (g h : Interval) : placeAt (g*h) = (placeAt h).comp (placeAt g) :=
  DirectEmbedding.ext (funext fun _ =>
    Prod.ext rfl (Prod.ext rfl (Subtype.ext (LittleDisk.mul_f g h _))))

def pairAt (i : OrderedPair) : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk where
  l := placeAt i.l
  r := placeAt i.r
  disjointImages := disjoint_left.mpr (by
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    have h : i.l.f a.2.val < i.r.f b.2.val :=
      (i.l.mono a.2.prop.2).trans (i.le.trans_lt (i.r.mono b.2.prop.1))
    exact h.ne (congrArg (fun z => z.2.val) e.symm))

variable {i j k₀ l₀ : OrderedPair}

def bends (a : CupCap.Align i j k₀ l₀) :
    ZigzagPlacement (StrandDiagrams.pairAt i) (StrandDiagrams.pairAt l₀) where
  j := StrandDiagrams.pairAt j
  k := StrandDiagrams.pairAt k₀
  left := (placeAt_mul j.l i.l).symm.trans (congrArg placeAt a.left)
  middle := (placeAt_mul j.l i.r).symm.trans
    ((congrArg placeAt a.middle).trans (placeAt_mul _ _))
  right := (congrArg placeAt a.right).trans (placeAt_mul _ _)

lemma toCylinderPlacement_placeAt (g : Interval) :
    (placeAt g).toCylinderPlacement.f = Prod.map id g.bandMap := by
  funext x
  obtain ⟨x, rfl⟩ := Holonomy.disk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

open Skein.FramedFamily in
lemma placeAt_slide (g h : Interval) :
    SmoothFamilyOn (vec ℝ) (fun t : unitInterval => placeAt (g.slide h t.val)) := by
  have dim : SmoothChangeOn (vec ℝ) R unitInterval unitInterval id :=
    { maps := fun _ h => h
      smooth := fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin }
  have hw : RectFamily (vec ℝ) unitInterval
      (fun t => (⟨.refl _, g.slide h t⟩ : Rect models.annulus models.annulus)) :=
    ⟨fun _ _ => smoothAt_snd.smoothGermWithin, (Interval.slide_high g h).reparam dim⟩
  refine SmoothFamily.smoothFamilyOn (F := Holonomy.disk) (G := Holonomy.disk) (P := vec ℝ)
    (s := unitInterval) (p := fun t => placeAt (g.slide h t)) ?_
  intro x hx
  let P := (vec ℝ).prod (total Holonomy.disk.surface).toOpenManifold
  let f (t : P.X) := (t.1, diskFrame.f t.2)
  have hs : SmoothAt P ((vec ℝ).prod models.annulus.cylinder.inside.toOpenManifold) f x :=
    smoothAt_fst.pair ((LocalDiffeoAt.smoothAt (diskFrame.preservesOrientation.regular _)).comp smoothAt_snd)
  have z := SmoothGermWithin.comp (A := P) (x := x) (f := f)
    (B := (vec ℝ).prod models.annulus.cylinder.inside.toOpenManifold) (s := Prod.fst ⁻¹' unitInterval)
    (t := Prod.fst ⁻¹' unitInterval) (hw.placement (f x) hx) hs.smoothGermWithin hx
    (Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => h))
  exact z.fst.fst.pair (z.fst.snd.pair z.snd)

abbrev o : SurfacePoints .bare models.annulus := 0

abbrev markedCircle := label o o

abbrev Outside := site (nil .bare Holonomy.disk.cylinder)

abbrev Inside := markedCircle.signature

lemma edge_eq : Inside = Outside := label_signature o o

abbrev liftWire (x : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder)) :
    DecoratedTangle Inside :=
  (decoratedTangle x).retag edge_eq.symm

lemma lift_vacuum : liftWire emptyTangle = constantDecoration markedCircle.src := by
  apply DecoratedTangle.ext
  rw [constantDecoration, ExtendedDecoration.act_through]
  have hd : markedCircle.src.field = 0 := by
    refine Field.ext ?_ rfl
    change (TangleCategory.FramedPoints.empty _).w = 0
    funext y; simp [TangleCategory.FramedPoints.w, TangleCategory.FramedPoints.empty]
  rw [hd, gaugePull_zero]; rfl

variable [IntervalOperations]

lemma liftWire_shift (R : PhasedCategories) (g : Interval)
    (x : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder)) :
    liftWire (((placeAt g).unaryOperation R _).obj x) = rescale (liftWire x) g := by
  let u := (placeAt g).unaryOperation R .bare
  suffices (phasedUnary u).retag
      (fun _ => edge_eq.symm) edge_eq.symm = rescaleOp markedCircle g from
    congrArg (fun t => applyUnary t (liftWire x)) this
  refine Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun
      ?_) (fun _ => liftWire emptyTangle) ?_
  · exact (congrArg Manifold.Collars.OrientedEmbedding.f
        (R.emptyBoundaryOps.unary_supported _ _ _ _).1).trans
      ((toCylinderPlacement_placeAt _).trans (rescaleSpec markedCircle g).place.symm)
  · change liftWire (u.obj emptyTangle) = rescale (liftWire emptyTangle) g
    rw [show u.obj emptyTangle = emptyTangle from R.emptyBoundaryOps.unary_empty .., lift_vacuum]
    exact (rescale_constantDecoration _ g).symm

abbrev pair (R : PhasedCategories) (i : OrderedPair) := (StrandDiagrams.pairAt i).two R .bare

abbrev inner (i : OrderedPair) : JoinOp (e := markedCircle) (d := markedCircle) rfl := joinOp rfl i

lemma by_L (R : PhasedCategories) (i : OrderedPair) (y : EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder))
    (h : liftWire ((StrandDiagrams.pair R i).obj emptyTangle y) = concat (liftWire emptyTangle)
        (liftWire y) rfl i) :
    (slotL (phasedBinary (StrandDiagrams.pair R i)) (decoratedTangle y)).retag
      (fun _ => edge_eq.symm) edge_eq.symm =
    slotL (inner i) (liftWire y) := by
  refine Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun
      ?_) (fun _ => liftWire emptyTangle) h
  exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.emptyBoundaryOps.binary_supported _ _ _ _
        _).1).trans
    ((toCylinderPlacement_placeAt _).trans (joinSpec _ i).placeL.symm)

lemma by_R (R : PhasedCategories) (i : OrderedPair) (x : EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder))
    (h : liftWire ((StrandDiagrams.pair R i).obj x emptyTangle) = concat (liftWire x)
        (liftWire emptyTangle) rfl i) :
    (slotR (phasedBinary (StrandDiagrams.pair R i)) (decoratedTangle x)).retag
      (fun _ => edge_eq.symm) edge_eq.symm =
    slotR (inner i) (liftWire x) := by
  refine Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun
      ?_) (fun _ => liftWire emptyTangle) h
  exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.emptyBoundaryOps.binary_supported _ _ _ _
        _).2.1).trans
    ((toCylinderPlacement_placeAt _).trans (joinSpec _ i).placeR.symm)

lemma liftWire_join (R : PhasedCategories) (i : OrderedPair)
    (x y : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder)) :
    liftWire ((StrandDiagrams.pair R i).obj x y) = concat (liftWire x) (liftWire y) rfl i := by
  have h :
      liftWire ((StrandDiagrams.pair R i).obj emptyTangle emptyTangle) =
        concat (liftWire emptyTangle) (liftWire emptyTangle) rfl i := by
    rw [show (StrandDiagrams.pair R i).obj emptyTangle emptyTangle =
        emptyTangle from R.emptyBoundaryOps.binary_empty .., lift_vacuum]
    exact ((constantDecoration_concat _ i).trans (rescale_constantDecoration ..)).symm
  have k := congrArg (fun F => applyUnary F (liftWire y)) (by_R R i emptyTangle h)
  exact congrArg (fun F => applyUnary F (liftWire x)) (by_L R i y k)

variable [HasMovieOperations]

section Negative
variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {s t : Background h M}
  {u v : Background h N}
variable {x y z : DecoratedTangle s} {x' y' z' : DecoratedTangle t}

omit [HasMovieOperations] [IntervalOperations] in
lemma same_ends {a : Movie K x y} {b : Movie K x' y'} (st : s = t) (ab : a.val = b.val) :
    x.retag st = x' ∧ y.retag st = y' := by
  cases st
  exact Movie.endCondition a |>.unique (Movie.endCondition b) (congrArg (·.field) ab)

omit [IntervalOperations] in
lemma neg_splice (st : s = t) (a : Movie K y z) (b : Movie K x y)
    (a' : Movie K y' z') (b' : Movie K x' y')
    (ea : a.val = a'.val) (eb : b.val = b'.val) :
    (splice a b).val = (splice a' b').val := by
  cases st
  obtain ⟨rfl, rfl⟩ : y = y' ∧ z = z' := same_ends rfl ea
  have : x = x' := (same_ends rfl eb).1
  subst x'
  rw [Subtype.ext ea, Subtype.ext eb]

omit [IntervalOperations] in
lemma neg_plant (st : s = t) (uv : u = v)
    {p : Unary s u} {q : Unary t v}
    (a : Movie K x y) (b : Movie K x' y')
    (eq : p.retag (fun _ => st) uv = q) (ab : a.val = b.val) :
    (placeUnary p a).val = (placeUnary q b).val := by
  cases st
  cases uv
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := same_ends rfl ab
  change p = q at eq
  rw [eq, Subtype.ext ab]

def castMotion (st : s = t) (j : ObjectPath x y)
    (l : x.retag st = x') (r : y.retag st = y') : ObjectPath x' y' where
  curve a := (j.curve a).retag st
  start := by rw [j.start,l]
  finish := by rw [j.finish,r]
  smoothFamily := j.smoothFamily.retag _

omit [IntervalOperations] in
lemma neg_castMotion (st : s = t) (j : ObjectPath x y)
    (l : x.retag st = x') (r : y.retag st = y') :
    ((castMotion st j l r).trace K).val = (j.trace K).val := by
  subst t x' y'; rfl

end Negative

lemma slot_L (R : PhasedCategories) (i : OrderedPair) {x y : EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder)} (a : WireMovie K x y)
    (z : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder))
    {u v : DecoratedTangle markedCircle.signature} (b : Movie K u v) (ab : a.val = b.val) :
    (pairWire (StrandDiagrams.pair R i) a (idle K (decoratedTangle z))).val =
      (concatPathClass b (idle K (liftWire z)) rfl i).val := by
  unfold pairWire concatPathClass
  rw [← placeUnary_slotL, ← placeUnary_slotL]
  exact neg_plant edge_eq.symm edge_eq.symm a b
    (by_L R i z (liftWire_join R i emptyTangle z)) ab

lemma slot_R (R : PhasedCategories) (i : OrderedPair) {x y : EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder)} (a : WireMovie K x y)
    (z : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder))
    {u v : DecoratedTangle markedCircle.signature} (b : Movie K u v) (ab : a.val = b.val) :
    (pairWire (StrandDiagrams.pair R i) (idle K (decoratedTangle z)) a).val =
      (concatPathClass (idle K (liftWire z)) b rfl i).val := by
  unfold pairWire concatPathClass
  rw [← placeUnary_slotR, ← placeUnary_slotR]
  exact neg_plant edge_eq.symm edge_eq.symm a b
    (by_R R i z (liftWire_join R i z emptyTangle)) ab

abbrev image (x : Label D Holonomy.disk n) : DecoratedTangle markedCircle.signature :=
  liftWire x.boundaryLabel

omit [HasMovieOperations] in
lemma image_shift (g : Interval) (x : Label D Holonomy.disk n) :
    image (x.pushforward (placeAt g)) = rescale (image x) g := liftWire_shift R g _

omit [HasMovieOperations] in
lemma image_join (i : OrderedPair) (x : Label D Holonomy.disk m) (y : Label D Holonomy.disk n) :
    image (x.join (StrandDiagrams.pairAt i) y) = concat (image x) (image y) rfl i :=
  liftWire_join R i _ _

def lowerRestrictToAtlas {x : Label D Holonomy.disk m} {y : Label D Holonomy.disk n}
    {a b : DecoratedTangle markedCircle.signature} (s : Movie K a b)
    (e : image x = a) (f : image y = b) :
    StrandDiagrams.Isotopy K x y :=
  ⟨retag edge_eq (castEnds s e.symm f.symm)⟩

variable {x y : Label D Holonomy.disk 1}
variable (opposed : (image x).mirror = image y)

def cup (K : BallOperations) (opposed : (image x).mirror = image y) (i : OrderedPair) :
    StrandDiagrams.Isotopy K (.vac D Holonomy.disk) (x.join (StrandDiagrams.pairAt i) y) :=
  lowerRestrictToAtlas (CupCap.cupMovie K (image x) i)
    lift_vacuum (by rw [image_join, ← opposed])

def cap (K : BallOperations) (opposed : (image x).mirror = image y) (l : OrderedPair) :
    StrandDiagrams.Isotopy K (y.join (StrandDiagrams.pairAt l) x) (.vac D Holonomy.disk) :=
  lowerRestrictToAtlas (CupCap.capMovie K (image x) l)
    (by rw [image_join, ← opposed]) lift_vacuum

lemma zig_neg (a : CupCap.Align i j k₀ l₀) :
    (zig (cup K opposed i) (cap K opposed l₀) (bends a)).movie.val =
    (CupCap.zig K (image x) a).val := by
  unfold zig Isotopy.comp CupCap.zig
  refine neg_splice edge_eq.symm _ _ _ _ ?_ ?_
  · exact slot_R R k₀ (cap K opposed l₀).movie x.boundaryLabel (CupCap.capMovie K (image x) l₀) rfl
  · exact slot_L R j (cup K opposed i).movie x.boundaryLabel (CupCap.cupMovie K (image x) i) rfl

def transportMatrix (x : Label D Holonomy.disk n) (g h : Interval)
    (ρ : LocalSystem Holonomy.disk.surface.X) :
    TensorMatrix n n :=
  tensorMatrix x.configuration.word (fun i => ρ.transport ⟦route (placeAt_slide g h) (x.centers i)⟧)

abbrev onConfiguration (x : Label D Holonomy.disk n) (g h : Interval) (t : unitInterval) :=
  x.pushforward (placeAt (g.slide h t))

omit [HasMovieOperations] in
lemma on_image (x : Label D Holonomy.disk n) (g h : Interval) (t : unitInterval) :
    ((rescalePath (image x) g h).curve t).retag edge_eq =
      decoratedTangle (onConfiguration x g h t).boundaryLabel :=
  congrArg (DecoratedTangle.retag edge_eq) (image_shift (g.slide h t) x).symm

omit [HasMovieOperations] in
lemma on_image_start (x : Label D Holonomy.disk n) (g h : Interval) :
    (rescale (image x) g).retag edge_eq =
      decoratedTangle (onConfiguration x g h 0).boundaryLabel := by
  simpa only [show (0 : unitInterval).val = 0 from rfl, (rescalePath ..).start]
    using on_image x g h 0

omit [HasMovieOperations] in
lemma on_image_finish (x : Label D Holonomy.disk n) (g h : Interval) :
    (rescale (image x) h).retag edge_eq =
      decoratedTangle (onConfiguration x g h 1).boundaryLabel := by
  simpa only [show (1 : unitInterval).val = 1 from rfl, (rescalePath ..).finish]
    using on_image x g h 1

def configurationBoundaryPath (x : Label D Holonomy.disk n) (g h : Interval) :
    ObjectPath (decoratedTangle (onConfiguration x g h 0).boundaryLabel)
      (decoratedTangle (onConfiguration x g h 1).boundaryLabel) :=
  castMotion edge_eq (rescalePath (image x) g h)
    (on_image_start x g h) (on_image_finish x g h)

open Skein.BallGerm

def slideMovie (K : BallOperations) (x : Label D Holonomy.disk n) (g h : Interval) :
    StrandDiagrams.Isotopy K (onConfiguration x g h 0) (onConfiguration x g h 1) :=
  ⟨(configurationBoundaryPath x g h).trace K⟩

def walking (K : BallOperations) (x : Label D Holonomy.disk n) (g h : Interval) :
    StrandDiagrams.Isotopy K (x.pushforward (placeAt g)) (x.pushforward (placeAt h)) :=
  (slideMovie K x g h).castEndpoints
    (congrArg (fun z => x.pushforward (placeAt z)) (g.slide_zero h))
    (congrArg (fun z => x.pushforward (placeAt z)) (g.slide_one h))

lemma neg_walking (K : BallOperations) (x : Label D Holonomy.disk n) (g h : Interval) :
    (walking K x g h).movie.val = ((rescalePath (image x) g h).trace K).val :=
  neg_castMotion edge_eq (rescalePath (image x) g h)
    (on_image_start x g h) (on_image_finish x g h)

lemma retake_zig (a : CupCap.Align i j k₀ l₀) :
    CupCap.MovieIsotopy
      (zig (cup K opposed i) (cap K opposed l₀) (bends a)).movie
      (walking K x j.r k₀.l).movie := by
  unfold CupCap.MovieIsotopy
  rw [zig_neg, neg_walking]
  exact CupCap.snakeIsotopies.zig_rescale K (image x) a

variable (A : HolonomyReader D) (P : GradedEvaluation Q)
  (lift : WireTransport R .bare)
  (step : MotionCompatible A lift)
  (evaluationTransportLaw : TransportsEvaluation lift P)

include step evaluationTransportLaw in
lemma walking_value (x : Label D Holonomy.disk n) (g h : Interval)
    (ρ : LocalSystem Holonomy.disk.surface.X) :
    (walking K x g h).value A P ρ = transportMatrix x g h ρ := by
  rw [walking, Isotopy.value_sew]
  dsimp only [Isotopy.value, slideMovie]
  have hp : SmoothMotion (fun t => (onConfiguration x g h t).boundaryLabel) :=
    shift_smoothMotion (placeAt_slide g h) x.configuration
  erw [evaluationTransportLaw _ hp (configurationBoundaryPath x g h) (on_image x g h)]
  exact step.shift disk_decomposable disk_decomposable _ (placeAt_slide g h) ρ x.configuration hp

include step evaluationTransportLaw in
lemma zig_value (a : CupCap.Align i j k₀ l₀) (ρ : LocalSystem Holonomy.disk.surface.X) :
    (zig (cup K opposed i) (cap K opposed l₀) (bends a)).value A P ρ =
    transportMatrix x j.r k₀.l ρ := by
  rw [← walking_value A P lift step evaluationTransportLaw]
  unfold Isotopy.value
  exact congrArg _ ((P.respectsRelations _ _).motion (retake_zig opposed a))

end Holonomy.StrandDiagrams

end

end OAI.Geometry.ExoticSphere
