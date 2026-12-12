import OAI.Geometry.Skein.SeparatingCut.Phase
import OAI.Geometry.Skein.TangleCategory

/-!
A phase on a surface or its collar specifies framed boundary points for sewing.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function
open scoped _root_.Manifold _root_.Topology

inductive PhaseMode
 | bare
 | lifted
deriving DecidableEq

variable {h : PhaseMode} {n : ℕ}

def NormalEquation {M : OpenManifold n} (w : Frame M) (x : M.X) (f : M.X → Skein.Euclidean 2) :
    Prop :=
  ContMDiffAt M.atlas.I (TangleCategory.Euclidean 2).atlas.I 1 f x ∧
  (∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support w → f y = 0) ∧
  mfderiv M.atlas.I (TangleCategory.Euclidean 2).atlas.I f x = w x

structure CompatiblePhase (h : PhaseMode) {M : OpenManifold n} (w : Frame M) (R : Set M.X)
    (u : M.X → Circle) : Prop where
  bare_eq_one : h = .bare → u = 1
  off (x) : x ∈ R → x ∉ TangleCategory.support w → ContinuousWithinAt u R x
  onSheet : h = .lifted → ∀ (x), x ∈ R → x ∈ TangleCategory.support w → ∀ f, NormalEquation w x f →
    ContinuousWithinAt (u / (SeparatingCut.Phases.unitDirection ∘ f)) R x

theorem CompatiblePhase.empty {M : OpenManifold n} (w : Frame M) (hw : w = fun _ => 0) (R) :
    CompatiblePhase h w R 1 := by
  subst w
  exact ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const,
    fun _ _ _ a => (a rfl).elim⟩

structure PhasedPoints (h : PhaseMode) (B : OpenManifold 2) where
  points : FramedPoints B
  phase : B.X → Circle
  compatiblePhase : CompatiblePhase h points.w univ phase
  compactSupport : IsCompact (closure (mulSupport phase))

  -- Unique extra datum, convenient to make operations on empty configurations stricter.
  emptyDecidable : Decidable (points = FramedPoints.empty _ ∧ phase = 1)

variable {M : Manifold.Collars.CollaredPiece 2} {B : OpenManifold 2}

instance : Zero (PhasedPoints h B) :=
  ⟨⟨.empty _, 1, .empty _ (by ext x; simp [FramedPoints.w, FramedPoints.empty]) _,
    by simp, .isTrue ⟨rfl,rfl⟩⟩⟩

@[ext] theorem PhasedPoints.ext {p q : PhasedPoints h B} (h₁ : p.points = q.points)
    (h₂ : p.phase = q.phase) :
    p = q := by
  cases p; cases q
  dsimp only at *
  subst_vars
  congr
  exact Subsingleton.elim _ _

def PhasedPoints.decidableEqZero (p : PhasedPoints h B) : Decidable (p = 0) :=
  @decidable_of_iff _ _
    ⟨fun h => PhasedPoints.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩ p.emptyDecidable

structure PhasedSite (h : PhaseMode) where
  piece : Manifold.Collars.CollaredPiece 2
  ends : PhasedPoints h piece.bd

variable {s t : PhasedSite h}

abbrev PhasedSite.site (s : PhasedSite h) : Site := ⟨s.piece, s.ends.points⟩

abbrev nil (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) : PhasedSite h := ⟨M, 0⟩

abbrev closedSite (h : PhaseMode) (N : Manifold.Collars.OrientedManifold 3) : PhasedSite h :=
  nil h N.withoutBoundary

def CollarPhase {M : Manifold.Collars.CollaredPiece n}
    (u : M.inside.X → Circle) (v : M.bd.X → Circle) :=
  ∃ d : OpenUnit, ∀ x : M.bd.X × OpenUnit, x.2 < d →
    u (M.body.innerCollar x) = v x.1

structure PhasedTangle (s : PhasedSite h) where
  tangle : s.site.obj
  phase : s.piece.inside.X → Circle
  compatiblePhase : CompatiblePhase h tangle.w univ phase
  collar : CollarPhase (M := s.piece) phase s.ends.phase
  compactSupport : IsCompact (closure (s.piece.interiorInclusion '' mulSupport phase))

instance : CoeSort (PhasedSite h) Type := ⟨PhasedTangle⟩

@[ext] theorem PhasedTangle.ext {a b : PhasedTangle s} (hw : a.tangle.w = b.tangle.w)
    (hu : a.phase = b.phase) :
    a = b := by
  rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩
  dsimp only at *
  subst_vars
  rfl

def emptyTangle : PhasedTangle (nil h M) :=
  ⟨Tangle.empty _, 1, .empty _ rfl _, ⟨⟨1/2, by norm_num⟩, by intros; rfl⟩,
    by simp⟩

abbrev PhasedSite.minus (s : PhasedSite h) : PhasedSite h := ⟨s.piece.neg, s.ends⟩

def PhasedTangle.minus (x : PhasedTangle s) : PhasedTangle s.minus :=
  ⟨⟨x.tangle.w, x.tangle.neat, x.tangle.collar, x.tangle.relCompact⟩, x.phase, x.compatiblePhase,
      x.collar, x.compactSupport⟩

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function
open scoped _root_.Manifold _root_.Topology

variable {h : PhaseMode} {s t u : PhasedSite h} {M N : Manifold.Collars.CollaredPiece 2}

structure PhaseData {s : PhasedSite h} (a : s.site.obj) where
  phase : s.piece.inside.X → Circle
  compatiblePhase : CompatiblePhase h a.w univ phase
  collar : CollarPhase (M := s.piece) phase s.ends.phase
  compactSupport : IsCompact (closure (s.piece.interiorInclusion '' mulSupport phase))

abbrev PhaseData.toTangle {s : PhasedSite h} {a : s.site.obj} (c : PhaseData a) : PhasedTangle s :=
  ⟨a, c.phase, c.compatiblePhase, c.collar, c.compactSupport⟩

structure UnaryOp (s t : PhasedSite h) where
  underlying : UnaryPlacement s.site t.site
  phaseData (a : PhasedTangle s) : PhaseData (s := t) (underlying.obj a.tangle)
  «over» (a : PhasedTangle s) : (phaseData a).phase ∘ underlying.s.f = a.phase
  out (a b : PhasedTangle s) : EqOn (phaseData a).phase (phaseData b).phase (range underlying.s.f)ᶜ

abbrev UnaryOp.embedding (f : UnaryOp s t) := f.underlying.s

abbrev UnaryOp.obj (f : UnaryOp s t) (a : PhasedTangle s) : PhasedTangle t :=
  (f.phaseData a).toTangle

structure BinaryOp (s t u : PhasedSite h) where
  underlying : BinaryPlacement s.site t.site u.site
  phaseData (a : PhasedTangle s) (b : PhasedTangle t) : PhaseData (s := u) (underlying.obj a.tangle b.tangle)
  overL (a : PhasedTangle s) (b : PhasedTangle t) : (phaseData a b).phase ∘ underlying.l.f = a.phase
  overR (a : PhasedTangle s) (b : PhasedTangle t) : (phaseData a b).phase ∘ underlying.r.f = b.phase
  out (a : PhasedTangle s) (b : PhasedTangle t) (c d) : EqOn (phaseData a b).phase (phaseData c d).phase
    (range underlying.l.f ∪ range underlying.r.f)ᶜ

abbrev BinaryOp.leftEmbedding (f : BinaryOp s t u) := f.underlying.l

abbrev BinaryOp.rightEmbedding (f : BinaryOp s t u) := f.underlying.r

abbrev BinaryOp.obj (f : BinaryOp s t u) (a : PhasedTangle s) (b : PhasedTangle t) :
    PhasedTangle u :=
  (f.phaseData a b).toTangle

def UnaryOp.Supported (f : UnaryOp s t) : Prop :=
  f.underlying.bare ∧ ∀ a, mulSupport (f.obj a).phase ⊆ range f.embedding.f

def BinaryOp.Supported (f : BinaryOp s t u) : Prop :=
  f.underlying.bare ∧ ∀ a b, mulSupport (f.obj a b).phase ⊆ range f.leftEmbedding.f ∪
    range f.rightEmbedding.f

structure EmptyBoundaryOps where
  one (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    UnaryOp (nil h M) (nil h N)
  unary_supported (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (one h M N e).embedding = e ∧ (one h M N e).Supported
  unary_empty (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (one h M N e).obj EnhancedSewing.emptyTangle = EnhancedSewing.emptyTangle
  binaryOp (h : PhaseMode) (M N R : Manifold.Collars.CollaredPiece 2) (e : SplitPlace M.inside N.inside R.inside) :
    BinaryOp (nil h M) (nil h N) (nil h R)
  binary_supported (h : PhaseMode) (M N R : Manifold.Collars.CollaredPiece 2) (e : SplitPlace M.inside N.inside R.inside) :
    let f := binaryOp h M N R e
    f.leftEmbedding = e.l ∧ f.rightEmbedding = e.r ∧ f.Supported
  binary_empty (h : PhaseMode) (M N R : Manifold.Collars.CollaredPiece 2) (e : SplitPlace M.inside N.inside R.inside) :
    (binaryOp h M N R e).obj EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle = EnhancedSewing.emptyTangle

end

end OAI.Geometry.Skein.EnhancedSewing
