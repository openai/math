import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases
import OAI.Geometry.Skein.PhasedTangle.Plots

/-!
Smooth motion transports framed strands. The two disk evaluations are related by erasure of the
phase.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.FramedFamily

set_option backward.isDefEq.respectTransparency false

section Smoothness

variable {F G H : ProductChart}
variable {n : ℕ} {P : OpenManifold n}

/-- Wide form, parameterized by the ambient manifold. -/
abbrev SmoothFamily (P : OpenManifold n) (s : Set P.X) (p : P.X → DirectEmbedding F G) :=
  PlacesFamilyOn P s (fun t => (p t).place)

def SmoothFamilyOn (P : OpenManifold n) {s : Set P.X} (p : s → DirectEmbedding F G) :=
  ∀ r : P.X → s, Retracts r → SmoothFamily P s (p ∘ r)

private lemma smoothOn_placement_comp {s : Set P.X} {p : P.X → DirectEmbedding F G}
    (h : SmoothFamily P s p)
    {m} {A : OpenManifold m} {f : A.X → P.X × (total F.surface).X} {x : A.X} {t : Set A.X}
    (hf : SmoothGermWithin A (P.prod (total F.surface).toOpenManifold) f t x)
    (hx : x ∈ t) (ht : MapsTo f t (Prod.fst ⁻¹' s)) :
    SmoothGermWithin A (total G.surface).toOpenManifold
      (fun y => (p (f y).1).place.f (f y).2) t x :=
  SmoothGermWithin.comp (f := f) (x := x) (t := Prod.fst ⁻¹' s)
    (A := A) (B := P.prod (total F.surface).toOpenManifold)
    (g := fun y => (p y.1).place.f y.2) (h _ (ht hx)) hf hx
    (by filter_upwards [self_mem_nhdsWithin] using fun _ hy => ht hy)

lemma SmoothFamily.smoothPlacement {s : Set P.X} {p : P.X → DirectEmbedding F G}
    (h : SmoothFamily P s p) :
    PlacesFamilyOn P s (fun t => (p t).toCylinderPlacement) := by
  intro x hx
  let pre : P.X × F.cylinder.inside.X → P.X × (total F.surface).X :=
    fun x => (x.1, F.rev.f x.2)
  have spr : SmoothAt (P.prod F.cylinder.inside.toOpenManifold)
      (P.prod (total F.surface).toOpenManifold) pre x :=
    smoothAt_fst.pair ((LocalDiffeoAt.smoothAt (h := F.rev.preservesOrientation.regular x.2)).comp smoothAt_snd)
  let t : Set (P.X × F.cylinder.inside.X) := Prod.fst ⁻¹' s
  exact (LocalDiffeoAt.smoothAt (G.chart.preservesOrientation.regular _)).compOn
    (smoothOn_placement_comp h (spr.smoothGermWithin (s := t)) hx (fun _ a => a)) hx

lemma SmoothFamily.base {s : Set P.X} {p : P.X → DirectEmbedding F G} (h : SmoothFamily P s p)
    (y : F.surface.X) (x : P.X) (hx : x ∈ s) :
    SmoothGermWithin P G.surface.toOpenManifold (fun t => (p t).base y) s x := by
  have prec : SmoothAt P (P.prod (total F.surface).toOpenManifold) (fun t => (t, 1, y)) x :=
    smoothAt_id.pair (smoothAt_const (B := (total F.surface).toOpenManifold) (1, y))
  have done := smoothOn_placement_comp h (prec.smoothGermWithin (s := s)) hx (fun _ a => a)
  exact done.snd.congr (Eventually.of_forall fun t => (p t).base_eq 1 y)

lemma SmoothFamily.smoothFamilyOn {s : Set P.X} {p : P.X → DirectEmbedding F G}
    (h : SmoothFamily P s p) :
    SmoothFamilyOn P (fun t : s => p t) := by
  intro r hr x hx
  refine (h x hx).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change _ = (p (r y.1)).place.f y.2
  rw [hr.fix hy]

lemma SmoothFamilyOn.path {s : Set P.X} {p : s → DirectEmbedding F G} (h : SmoothFamilyOn P p)
    (y : F.surface.X) :
    Continuous fun t => (p t).base y := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r, hr⟩ := exists_retract (s := s) ⟨_, t.prop⟩
  have hw : ContinuousOn (fun x => (p (r x)).base y) s :=
    fun z hz => (SmoothFamily.base (h r hr) y z hz).continuous hz
  have hi : Continuous (fun z : s => (p (r z)).base y) := hw.domRestrict
  simp_rw [hr _] at hi
  exact hi.continuousAt

variable (R₀ : PhasedCategories) (h : PhaseMode)

lemma SmoothFamilyOn.op {s : Set P.X} {p : s → DirectEmbedding F G} (f : SmoothFamilyOn P p) :
    InsertionFamily P (fun t => phasedUnary ((p t).unaryOperation R₀ h)) := by
  unfold DirectEmbedding.unaryOperation
  rw [emptyInsertions_unique R₀.emptyBoundaryOps emptyInsertions]
  intro r hr
  exact emptyUnary_family h (SmoothFamily.smoothPlacement (f r hr))

lemma SmoothFamilyOn.op₂ {s : Set P.X} {p : s → SplitDirectEmbedding F G H}
    (f : SmoothFamilyOn P (fun t => (p t).l)) (g : SmoothFamilyOn P (fun t => (p t).r)) :
    InsertionFamily P (fun t => phasedBinary ((p t).two R₀ h)) := by
  unfold SplitDirectEmbedding.two
  rw [emptyInsertions_unique R₀.emptyBoundaryOps emptyInsertions]
  intro r hr
  exact emptyBinary_family h (SmoothFamily.smoothPlacement (f r hr))
    (SmoothFamily.smoothPlacement (g r hr))

end Smoothness

open unitInterval

variable {R₀ : PhasedCategories} {b : CylinderOps} {h : PhaseMode}
  {D : AnnularModelAt R₀ b models h}
variable {F G H : ProductChart}

abbrev SmoothMotion {M : Manifold.Collars.CollaredPiece 2} (x : I → PhasedTangle (nil h M)) :=
  DecoratedTanglePlot (fun t => decoratedTangle (x t))

/-- Geometry transports. When applying, the `WireTransport` is supplied by spatial. -/
abbrev WireTransport (R₀ : PhasedCategories) (h : PhaseMode) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (x : I → PhasedTangle (nil h M)), SmoothMotion x →
    Morita.CohomologyIso (R₀.emptyBoundaryCategory h M) (x 0) (x 1)

/-- Motion along a smooth `DirectEmbedding`. -/
def route {p : I → DirectEmbedding F G} (hp : SmoothFamilyOn (vec ℝ) p) (a : F.surface.X) :
    _root_.Path ((p 0).base a) ((p 1).base a) :=
  ⟨⟨_, hp.path a⟩, rfl, rfl⟩

lemma shift_smoothMotion {p : I → DirectEmbedding F G} (hp : SmoothFamilyOn (vec ℝ) p)
    (x : Configuration D F) :
    SmoothMotion (fun t => (x.pushforward (p t)).boundaryLabel) :=
  (hp.op R₀ h).plot.insert_plot (fun _ _ => decoratedTangle x.boundaryLabel)
    (fun _ => DecoratedTanglePlot.const _)

/-- Smooth motion compatibility. -/
structure MotionCompatible (A : HolonomyReader D) (m : WireTransport R₀ h) : Prop where
  shift {F G : ProductChart} (hf : F.Decomposable) (hg : G.Decomposable)
    (p : I → DirectEmbedding F G) (hp : SmoothFamilyOn (vec ℝ) p)
    (ρ : LocalSystem G.surface.X) (x : Configuration D F) (g) :
    A.read ρ (x.pushforward (p 0)) (x.pushforward (p 1)) (m (fun t => (x.pushforward (p t)).boundaryLabel) g).val =
      tensorMatrix x.word (fun i => ρ.transport ⟦route hp (x.centers i)⟧)
  join {F G H : ProductChart} (hf : F.Decomposable) (hg : G.Decomposable) (hh : H.Decomposable)
    (p : I → SplitDirectEmbedding F G H)
    (hl : SmoothFamilyOn (vec ℝ) (fun t => (p t).l))
    (hr : SmoothFamilyOn (vec ℝ) (fun t => (p t).r))
    (ρ : LocalSystem H.surface.X) (x : Configuration D F) (y : Configuration D G) (g) :
    A.read ρ (x.join (p 0) y) (x.join (p 1) y) (m (fun t => (x.join (p t) y).boundaryLabel) g).val =
      tensorMatrix (x.word.append y.word)
        (Fin.append
          (fun i => ρ.transport ⟦route hl (x.centers i)⟧)
          (fun i => ρ.transport ⟦route hr (y.centers i)⟧))

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy
open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.FramedFamily
open unitInterval
set_option backward.isDefEq.respectTransparency false

abbrev ProductChart.SurfaceCategory (F : ProductChart) (R : PhasedCategories) (h : PhaseMode) :=
  (R.emptyBoundaryCategory h F.cylinder).bundled

def ProductChart.down (F : ProductChart) (x : F.cylinder.inside.X) : F.surface.X :=
  (F.rev.f x).2

variable {h : PhaseMode}

structure SignedConfiguration (F : ProductChart) (w : Word h) (pt : Fin w.n → F.surface.X)
    (c : Skein.TangleCategory.Configuration F.surface) : Prop where
  inj : Injective pt
  hit : ∀ x, x ∈ c.sites ↔ x ∈ range pt
  sign (i : Fin w.n) : Skein.TangleCategory.positiveAt c (pt i) = w.sign i

def RealizesWord (F : ProductChart) (w : Word h) (pt : Fin w.n → F.surface.X)
    (x : PhasedTangle (nil h F.cylinder)) : Prop :=
  ∃ c : Skein.TangleCategory.Configuration F.surface, SignedConfiguration F w pt c ∧
    x.tangle.w = Skein.TangleCategory.pullFrame _ (B := F.surface.toOpenManifold) F.down c.w

structure FramedWord (h : PhaseMode) (F : ProductChart) where
  word : Word h
  points : Fin word.n → F.surface.X
  boundaryLabel : PhasedTangle (nil h F.cylinder)
  realizesWord : RealizesWord F word points boundaryLabel

variable {R : PhasedCategories} {b : CylinderOps} {F : ProductChart}
variable {u v w : Word h}
variable {p : Fin u.n → F.surface.X} {q : Fin v.n → F.surface.X} {t : Fin w.n → F.surface.X}
variable {x y z : PhasedTangle (nil h F.cylinder)}

abbrev RealizesWord.framedWord (P : RealizesWord F u p x) : FramedWord h F :=
  ⟨u, p, x, P⟩

structure StrandRepresentation (F : ProductChart) (R : PhasedCategories) (h : PhaseMode) extends
    Representation (ι := FramedWord h F) FramedWord.word (S := F.SurfaceCategory R h)
      FramedWord.boundaryLabel

namespace StrandRepresentation
variable (r : StrandRepresentation F R h)

def matrix (P : RealizesWord F u p x) (Q : RealizesWord F v q y) :
    (F.SurfaceCategory R h).cohomology x y →ₗ[ℂ] RepHom u v :=
  r.map (i := P.framedWord) (j := Q.framedWord)

lemma zoom_one (P : RealizesWord F u p x) :
    r.matrix P P ((F.SurfaceCategory R h).one x) = 1 :=
  r.one P.framedWord

lemma zoom_mul (P : RealizesWord F u p x) (Q : RealizesWord F v q y)
    (T : RealizesWord F w t z) (f : (F.SurfaceCategory R h).cohomology y z)
    (g : (F.SurfaceCategory R h).cohomology x y) :
    r.matrix P T (f ⋄ g) = r.matrix Q T f * r.matrix P Q g :=
  r.mul (i := P.framedWord) (j := Q.framedWord) (k := T.framedWord) f g

end StrandRepresentation

structure RespectsMotion (F : ProductChart)
    (m : WireTransport R h) extends StrandRepresentation F R h where
  motion {u : Word h} {x : I → PhasedTangle (nil h F.cylinder)}
    {p : I → Fin u.n → F.surface.X}
    (P : ∀ t, RealizesWord F u (p t) (x t)) (cp : Continuous p)
    (hx : SmoothMotion x) :
    toStrandRepresentation.matrix (P 0) (P 1) (m x hx).val = 1
  permutation {u v : Word h} {x : PhasedTangle (nil h F.cylinder)}
    {p : Fin u.n → F.surface.X} {q : Fin v.n → F.surface.X}
    (P : RealizesWord F u p x) (Q : RealizesWord F v q x)
    (e : Fin u.n ≃ Fin v.n) (pq : q ∘ e = p) (i j) :
    toStrandRepresentation.matrix P Q ((F.SurfaceCategory R h).one x) i j =
      if j = i ∘ e then 1 else 0

def below : disk.surface.X → disk.surface.X :=
  Prod.map id Skein.TangleCategory.leftHalf

def above : disk.surface.X → disk.surface.X :=
  Prod.map id Skein.TangleCategory.rightHalf

/-- Tensor rule, unary and binary. -/
structure StrandRepresentation.TensorCompatible (r : StrandRepresentation F R h) : Prop where
  unary (e : DirectEmbedding F F) (a b : FramedWord h F) (f)
    (pa : RealizesWord F a.word (e.base ∘ a.points) ((e.unaryOperation R h).obj a.boundaryLabel))
    (pb : RealizesWord F b.word (e.base ∘ b.points) ((e.unaryOperation R h).obj b.boundaryLabel)) :
    r.matrix pa pb ((R.one (e.unaryOperation R h)).mapCohomology f) = r.matrix a.realizesWord b.realizesWord f
  binary (e : SplitDirectEmbedding F F F) (a b l n : FramedWord h F) (f g)
    (pa : RealizesWord F (a.word.append l.word) (Fin.append (e.l.base ∘ a.points) (e.r.base ∘ l.points))
      ((e.two R h).obj a.boundaryLabel l.boundaryLabel))
    (pb : RealizesWord F (b.word.append n.word) (Fin.append (e.l.base ∘ b.points) (e.r.base ∘ n.points))
      ((e.two R h).obj b.boundaryLabel n.boundaryLabel)) (i j k d) :
    r.matrix pa pb ((R.binaryOp (e.two R h)).mapCohomology₂ f g) (Fin.append i k) (Fin.append j d) =
      r.matrix a.realizesWord b.realizesWord f i j * r.matrix l.realizesWord n.realizesWord g k d

structure DiskModelReader (m : WireTransport R h)
    (D : AnnularModelAt R b models h) extends RespectsMotion disk m where
  tensorCompatible : toStrandRepresentation.TensorCompatible
  points (w : Word h) : Fin w.n → disk.surface.X
  middle (w : Word h) : ∀ i, (points w i).1 = 0
  rises (w : Word h) : StrictMono (fun i => (points w i).2)
  realizesWord (w : Word h) : RealizesWord disk w (points w) (D.words.obj w)
  seed_zoom (u v : Word h) (f) :
    toStrandRepresentation.matrix (realizesWord u) (realizesWord v) f = D.matrices.map f
  stack (u v : Word h) : RealizesWord disk (u.append v)
    (Fin.append (below ∘ points u) (above ∘ points v))
    ((stackingOperation b models.annulus h).obj (D.words.obj u) (D.words.obj v))
  fuse (u v : Word h) :
    toStrandRepresentation.matrix (stack u v) (realizesWord (u.append v)) (D.tensorIso.app u v).val = 1

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {R : PhasedCategories} {b : CylinderOps}

structure CompatibleReaders (D : ∀ h, AnnularModelAt R b models h)
    (l : ∀ h, WireTransport R h) (d : PhaseErasure R) where
  holonomyReader (h : PhaseMode) : HolonomyReader (D h)
  matched (h : PhaseMode) : (holonomyReader h).Matched
  symmetry (h : PhaseMode) : SymmetricOnDisks (holonomyReader h)
  motion (h : PhaseMode) : MotionCompatible (holonomyReader h) (l h)
  erase {F : ProductChart} (hf : F.Decomposable) (ρ : LocalSystem F.surface.X)
      (u : (R.emptyBoundaryCategory .lifted F.cylinder).cohomHom emptyTangle emptyTangle) (hu : Morita.Homogeneous 0 u) :
    (holonomyReader .bare).read ρ (.vac _ F) (.vac _ F)
        ((d.erase (nil .lifted F.cylinder)).mapCohomology (x := emptyTangle) (y := emptyTangle) u :) =
      (holonomyReader .lifted).read ρ (.vac _ F) (.vac _ F) u

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy

open Skein.EnhancedSewing Skein.PhasedTangle Skein.CylinderMovie OAI.Algebra.BigradedComplex Skein
  OAI.CategoryTheory.BigradedDG
open unitInterval

abbrev ClosedWires (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :=
  EnhancedSewing.PhasedTangle (nil h M)

variable {h : PhaseMode} {R : PhasedCategories} {M N P : Manifold.Collars.CollaredPiece 2}

def transportWire (m : WireTransport R h) {x y : ClosedWires h M}
    (p : I → ClosedWires h M) (hp : SmoothMotion p) (l : p 0 = x) (r : p 1 = y) :
    Morita.CohomologyIso (R.emptyBoundaryCategory h M) x y := by subst x y; exact m p hp

structure FunctorialTransport (m : WireTransport R h) : Prop where
  prism {M : Manifold.Collars.CollaredPiece 2}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Topology.AffinePlot.Cell s)
    (x : s → ClosedWires h M) (hx : DecoratedTanglePlot (fun i => decoratedTangle (x i)))
    (a b c : I → s)
    (ha : Topology.AffinePlot.IsPLMap a) (hb : Topology.AffinePlot.IsPLMap b) (hc : Topology.AffinePlot.IsPLMap c)
    (sa : a 0 = c 0) (sp : b 0 = a 1) (sb : b 1 = c 1) :
    (transportWire m (x ∘ b) (hx.reindex hb) (congrArg x sp) (congrArg x sb)).val ⋄
      (transportWire m (x ∘ a) (hx.reindex ha) (congrArg x sa) rfl).val =
      (m (x ∘ c) (hx.reindex hc)).val
  stationary {M : Manifold.Collars.CollaredPiece 2} (x : ClosedWires h M) :
    (m (fun _ => x) (.const _)).val = (R.emptyBoundaryCategory h M).one x
  one {M N : Manifold.Collars.CollaredPiece 2}
    (u : UnaryOp (nil h M) (nil h N)) (p : I → ClosedWires h M) (s : SmoothMotion p) (t) :
    (R.one u).mapCohomology (m p s).val = (m (u.obj ∘ p) t).val
  two {M N P : Manifold.Collars.CollaredPiece 2}
    (u : BinaryOp (nil h M) (nil h N) (nil h P)) (p : I → ClosedWires h M) (q : I → ClosedWires h N)
    (s : SmoothMotion p) (t : SmoothMotion q) (r) :
    (R.binaryOp u).mapCohomology₂ (m p s).val (m q t).val = (m (fun i => u.obj (p i) (q i)) r).val
  one_nat {M N : Manifold.Collars.CollaredPiece 2}
    (u : I → UnaryOp (nil h M) (nil h N)) (h : InsertionPlot (fun i => phasedUnary (u i)))
    (x y : ClosedWires _ M) (f s t) :
    (m (fun i => (u i).obj y) t).val ⋄ (R.one (u 0)).mapCohomology f =
      (R.one (u 1)).mapCohomology f ⋄ (m (fun i => (u i).obj x) s).val
  two_nat {M N P : Manifold.Collars.CollaredPiece 2}
    (u : I → BinaryOp (nil h M) (nil h N) (nil h P))
    (h : InsertionPlot (fun i => phasedBinary (u i)))
    (x y : ClosedWires _ M) (a b : ClosedWires _ N) (f g s t) :
    (m (fun i => (u i).obj y b) t).val ⋄ (R.binaryOp (u 0)).mapCohomology₂ f g =
      (R.binaryOp (u 1)).mapCohomology₂ f g ⋄ (m (fun i => (u i).obj x a) s).val

def TransportErasure (m : ∀ h, WireTransport R h) (d : PhaseErasure R) : Prop :=
  ∀ {M} (p : I → ClosedWires .lifted M) (s : SmoothMotion p) (t),
    (d.forgetPhase _).mapCohomology (m .lifted p s).val = (m .bare (PhasedTangle.forget ∘ p) t).val

def TransportsEvaluation [HasMovieOperations] {K : BallOperations} {r : FilmEvaluation K R}
    (m : WireTransport R h) (p : GradedEvaluation r) : Prop :=
  ∀ {M} (x : I → ClosedWires h M) (s : SmoothMotion x)
    (j : ObjectPath (decoratedTangle (x 0)) (decoratedTangle (x 1))) (_eq : ∀ i : I, j.curve i.val =
        decoratedTangle (x i)),
    p.evaluate (j.trace K) = (m x s).val

end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! ## Alignment of disk readings with erasure -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.DiskModelReader
open Skein.EnhancedSewing AnnularWords

section

variable {A : ProductChart} {x : Word .lifted}
variable {p : Fin x.n → A.surface.X} {a : PhasedTangle (nil .lifted A.cylinder)}

lemma realizesWord_forget (P : RealizesWord A x p a) : RealizesWord A x.erase p a.forget := by
  obtain ⟨c, pc, h⟩ := P
  exact ⟨c, ⟨pc.inj, pc.hit, pc.sign⟩, h⟩

def forgetPhase (z : FramedWord .lifted A) : FramedWord .bare A :=
  (realizesWord_forget z.realizesWord).framedWord

end

variable {R : PhasedCategories}

structure CompatibleErasure {b : CylinderOps} {D : ∀ h, AnnularModelAt R b models h}
    {m : ∀ h, WireTransport R h} (d : PhaseErasure R) (z : ∀ h, DiskModelReader (m h) (D h)) :
      Prop where
  ff : (d.forgetPhase (nil .lifted disk.cylinder)).FullyFaithful
  forget_labels (x : Word .lifted) : ((D .lifted).words.obj x).forget = (D .bare).words.obj x.erase
  pts (x : Word .lifted) : (z .lifted).points x = (z .bare).points x.erase
  forget_matrix {x y : Word .lifted} {p q a b} (P : RealizesWord disk x p a) (Q : RealizesWord disk y q b) (f) :
    (z .lifted).matrix P Q f = (z .bare).matrix (realizesWord_forget P) (realizesWord_forget Q) ((d.forgetPhase (nil .lifted disk.cylinder)).mapCohomology (i := a) (i' := b) f)

end Holonomy.DiskModelReader

end

end OAI.Geometry.ExoticSphere
