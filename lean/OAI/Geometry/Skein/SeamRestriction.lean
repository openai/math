import OAI.Geometry.Manifold.Collars.OrientedCuts
import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.FramedOverlays
import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
Joined diagrams with product form near the seam restrict to the two given diagrams on the cut
pieces.
-/

/-! ## `Gluing` joining with literal seam product -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily Skein.PhasedTangle

variable {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b}
  {Y : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
variable (c : Gluing) (s : Manifold.Collars.OrientedCut Y L M) (p : PhasedPoints h b)
variable (x : PhasedTangle (endAt L p)) (y : PhasedTangle (endAt M p))

/-- Literal product on seam. -/
def Skein.EnhancedSewing.Gluing.PreservesSeam : Prop :=
  ∀ {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b}
    {Y : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
    (s : Manifold.Collars.OrientedCut Y L M) (p : PhasedPoints h b)
    (x : PhasedTangle (endAt L p)) (y : PhasedTangle (endAt M p)) (z : b.X),
    gaugePull (b.prod openBand) s.tube 1 (decoratedTangle (c.join s p x y)).field (z, 0) =
    gaugePull (b.prod openBand) Prod.fst 1 (makeField p.points.w p.phase) (z, 0)

lemma Skein.EnhancedSewing.Gluing.restrict_left :
    gaugePull (Inner ⟨b, L⟩) s.left.f 1 (decoratedTangle (c.join s p x y)).field =
      (decoratedTangle x).field := by
  rw [← (c.embeddings_eq s p).1]
  exact (phasedBinary (c.pair s p)).pull_insert (both (decoratedTangle x) (decoratedTangle y)) false

lemma Skein.EnhancedSewing.Gluing.restrict_right :
    gaugePull (Inner ⟨b, M⟩) s.right.f 1 (decoratedTangle (c.join s p x y)).field =
      (decoratedTangle y).field := by
  rw [← (c.embeddings_eq s p).2]
  exact (phasedBinary (c.pair s p)).pull_insert (both (decoratedTangle x) (decoratedTangle y)) true

lemma Skein.EnhancedSewing.Gluing.join_inj {x x' : PhasedTangle (endAt L p)}
    {y y' : PhasedTangle (endAt M p)}
    (e : c.join s p x y = c.join s p x' y') :
    x = x' ∧ y = y' := by
  constructor
  · refine (basedTangleEquiv _).injective (DecoratedTangle.ext ?_)
    show (decoratedTangle x).field = (decoratedTangle x').field
    rw [← c.restrict_left s p x y, ← c.restrict_left s p x' y', e]
  · refine (basedTangleEquiv _).injective (DecoratedTangle.ext ?_)
    show (decoratedTangle y).field = (decoratedTangle y').field
    rw [← c.restrict_right s p x y, ← c.restrict_right s p x' y', e]

variable {c s p x y}

lemma Manifold.Collars.OrientedCut.mem_left_or_right_or_seam {n} {b : OpenManifold n}
    {L M : Manifold.Collars.OrientedBody b}
    {Y : Manifold.Collars.OrientedManifold (n+1)} (s : Manifold.Collars.OrientedCut Y L M)
      (z : Y.X) :
    z ∈ range s.left.f ∨ z ∈ range s.right.f ∨ ∃ x, z = s.tube (x, 0) := by
  rw [s.left_range, s.right_range]
  by_cases r : z ∈ range s.j
  · by_cases l : z ∈ range s.i
    · right; right
      obtain ⟨x, rfl⟩ := l
      obtain ⟨y, rfl⟩ := (s.pushout.mem_right_iff x).mp r
      exact ⟨y, by rw [← Band.neg_zero]; exact (s.tube_neg y 0).symm⟩
    · exact Or.inr (.inl l)
  · exact Or.inl r

lemma Manifold.Collars.OrientedCut.here_run {n} {b : OpenManifold n}
    {L M : Manifold.Collars.OrientedBody b}
    {Y : Manifold.Collars.OrientedManifold (n+1)} (s : Manifold.Collars.OrientedCut Y L M) (z) :
    LocalDiffeoAt (b.prod openBand) Y.toOpenManifold s.tube z := s.smoothCut.tube_local z

lemma Skein.EnhancedSewing.Gluing.PreservesSeam.eq_join (h : PreservesSeam c)
    {w : PhasedTangle (closedSite _ Y)}
    (l : gaugePull (Inner ⟨b, L⟩) s.left.f 1 (decoratedTangle w).field = (decoratedTangle x).field)
    (r : gaugePull (Inner ⟨b, M⟩) s.right.f 1 (decoratedTangle w).field = (decoratedTangle y).field)
    (m : ∀ z, gaugePull (b.prod openBand) s.tube 1 (decoratedTangle w).field (z, 0) =
         gaugePull (b.prod openBand) Prod.fst 1 (makeField p.points.w p.phase) (z, 0)) :
    w = c.join s p x y := by
  refine (basedTangleEquiv _).injective (DecoratedTangle.ext (funext fun z => ?_))
  rcases s.mem_left_or_right_or_seam z with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact (gaugePull_cancel (place_here s.left z).bij.2).mp
      (congrFun (l.trans (c.restrict_left s p x y).symm) z)
  · exact (gaugePull_cancel (place_here s.right z).bij.2).mp
      (congrFun (r.trans (c.restrict_right s p x y).symm) z)
  · exact (gaugePull_cancel (s.here_run _).bij.2).mp ((m z).trans (h s p x y z).symm)

/- The collar formula transports precisely from each side. -/
private lemma Skein.EnhancedSewing.Gluing.side {H : Manifold.Collars.OrientedBody b}
    {f : Manifold.Collars.OrientedEmbedding (Manifold.Collars.CollaredPiece.inside ⟨_, H⟩) Y}
    {g : OpenUnit → Band} (hg : ∀ t, LocalDiffeoAt openUnitInterval openBand g t)
    (e : ∀ x t, f.f (H.manifold.innerCollar (x, t)) = s.tube (x, g t))
    {w : Field Y.toOpenManifold} {a : Field (Inner ⟨_, H⟩)}
    (ha : gaugePull (Inner ⟨_, H⟩) f.f 1 w = a)
    (p : Field b) (x : b.X) (t : OpenUnit) :
    gaugePull (b.prod openBand) s.tube 1 w (x, g t) =
      gaugePull (b.prod openBand) Prod.fst 1 p (x, g t) ↔
      MatchesBoundary ⟨b, H⟩ p a (x, t) := by
  subst a
  have G : LocalDiffeoAt (b.prod openUnitInterval) (b.prod openBand) (Prod.map id g) (x, t) :=
    localDiffeoAt_id.prod (hg t)
  let E := Skein.PrismEvaluation.SmoothProbe.self (b.prod openUnitInterval) (x, t)
  let V := E.via G.smoothAt
  let J := E.via (strip_here ⟨b, H⟩ _).smoothAt
  have eq : V.pullbackAt (gaugePull _ s.tube 1 w) = J.pullbackAt (gaugePull _ f.f 1 w) := by
    rw [V.pullbackAt_comp (s.here_run _).smoothAt, J.pullbackAt_comp (place_here f _).smoothAt]
    refine Skein.PrismEvaluation.SmoothProbe.germ _ _ (.of_forall fun z => ?_) w
    exact (e z.1 z.2).symm
  have eq' : V.pullbackAt (gaugePull _ Prod.fst 1 p) = E.fst.pullbackAt p :=
    V.pullbackAt_comp smoothAt_fst p
  change _ ↔ J.pullbackAt (gaugePull _ f.f 1 w) = E.fst.pullbackAt p
  rw [← eq, ← eq']
  exact (gaugePull_cancel G.bij.2).symm

variable (s)

lemma Manifold.Collars.OrientedCut.from_left {w : Field Y.toOpenManifold}
    {a : Field (Inner ⟨b, L⟩)}
    (ha : gaugePull (Inner ⟨_, L⟩) s.left.f 1 w = a)
    (p : Field b) (x : b.X) (t : OpenUnit) :
    gaugePull (b.prod openBand) s.tube 1 w (x, negBand t) =
      gaugePull (b.prod openBand) Prod.fst 1 p (x, negBand t) ↔
      MatchesBoundary ⟨b, L⟩ p a (x, t) :=
  Skein.EnhancedSewing.Gluing.side (f := s.left) localDiffeo_negBand s.left_innerCollar ha p x t

lemma Manifold.Collars.OrientedCut.from_right {w : Field Y.toOpenManifold}
    {a : Field (Inner ⟨b, M⟩)}
    (ha : gaugePull (Inner ⟨_, M⟩) s.right.f 1 w = a)
    (p : Field b) (x : b.X) (t : OpenUnit) :
    gaugePull (b.prod openBand) s.tube 1 w (x, posBand t) =
      gaugePull (b.prod openBand) Prod.fst 1 p (x, posBand t) ↔
      MatchesBoundary ⟨b, M⟩ p a (x, t) :=
  Skein.EnhancedSewing.Gluing.side (f := s.right) localDiffeo_posBand s.right_innerCollar ha p x t

variable {s}

lemma Skein.EnhancedSewing.Gluing.PreservesSeam.collar (g : PreservesSeam c)
    (s : Manifold.Collars.OrientedCut Y L M) (p : PhasedPoints h b)
    (x : PhasedTangle (endAt L p)) (y : PhasedTangle (endAt M p)) :
    ∃ d : OpenUnit, ∀ z (t : Band), |t.val| < d.val →
      gaugePull (b.prod openBand) s.tube 1 (decoratedTangle (c.join s p x y)).field (z, t) =
        gaugePull (b.prod openBand) Prod.fst 1 (makeField p.points.w p.phase) (z, t) := by
  obtain ⟨d, l⟩ := (decoratedTangle x).collar
  obtain ⟨e, r⟩ := (decoratedTangle y).collar
  refine ⟨min d e, fun z t ht => ?_⟩
  rcases lt_trichotomy t.val 0 with h|h|h
  · let u : OpenUnit := ⟨-t.val, neg_pos.mpr h, neg_lt.mpr t.2.1⟩
    rw [show t = negBand u from Subtype.ext (neg_neg _).symm]
    rw [abs_of_neg h] at ht
    exact (s.from_left (c.restrict_left s p x y) _ _ u).mpr
      (l (z, u) ((show u < min d e from ht).trans_le (min_le_left _ _)))
  · rw [show t = 0 from Subtype.ext h]
    exact g s p x y z
  · let u : OpenUnit := ⟨t.val, h, t.2.2⟩
    rw [abs_of_pos h] at ht
    exact (s.from_right (c.restrict_right s p x y) _ _ u).mpr
      (r (z, u) ((show u < min d e from ht).trans_le (min_le_right _ _)))

end

end OAI.Geometry

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily Skein.PhasedTangle

variable {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b}
  {Y : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
variable (s : Manifold.Collars.OrientedCut Y L M)

lemma Manifold.Collars.OrientedCut.far_left :
    Tendsto s.left.f (atInfinity ⟨b, L⟩) (cocompact Y.X) := by
  rw [s.viaLeft]
  exact s.pushout.closed_left.tendsto_cocompact.comp tendsto_comap

lemma Manifold.Collars.OrientedCut.far_right :
    Tendsto s.right.f (atInfinity ⟨b, M⟩) (cocompact Y.X) := by
  rw [s.viaRight]
  exact s.pushout.closed_right.tendsto_cocompact.comp tendsto_comap

private lemma Skein.PhasedTangle.exists_restriction (p : PhasedPoints h b)
    (w : PhasedTangle (closedSite h Y)) {H : Manifold.Collars.OrientedBody b}
    (f : Manifold.Collars.OrientedEmbedding (Manifold.Collars.CollaredPiece.inside ⟨b, H⟩) Y)
    (hf : Tendsto f.f (atInfinity ⟨b, H⟩) (cocompact Y.X))
    (l : ∀ᶠ z in nearBoundary ⟨b, H⟩,
      MatchesBoundary ⟨b, H⟩ (makeField p.points.w p.phase)
        (gaugePull (Inner ⟨b, H⟩) f.f 1 (decoratedTangle w).field) z) :
    ∃ x : PhasedTangle (endAt H p), gaugePull (Inner ⟨b, H⟩) f.f 1 (decoratedTangle w).field =
      (decoratedTangle x).field := by
  have sm : ∀ᶠ z in cocompact Y.X, (decoratedTangle w).field z = 0 :=
    (decoratedTangle w).trivialAtInfinity.filter_mono (map_le_iff_le_comap.mp tendsto_id)
  refine ⟨basedTangle _ (realize ((decoratedTangle w).compatible.pull (place_here f))
     ((hf.eventually sm).mono fun _ e => gaugePull_one_zero e) l), rfl⟩

lemma Skein.EnhancedSewing.Gluing.PreservesSeam.exists_join {c : Gluing} (g : c.PreservesSeam)
    (p : PhasedPoints h b) (w : PhasedTangle (closedSite h Y))
    (e : ∃ d : OpenUnit, ∀ z (t : Band), |t.val| < d.val →
      gaugePull (b.prod openBand) s.tube 1 (decoratedTangle w).field (z, t) =
        gaugePull (b.prod openBand) Prod.fst 1 (makeField p.points.w p.phase) (z, t)) :
    ∃ x y, w = c.join s p x y := by
  obtain ⟨d, e⟩ := e
  obtain ⟨x, l⟩ := exists_restriction p w s.left s.far_left ⟨d, fun z hz =>
    (s.from_left rfl _ _ _).mp (e _ _ (by
      change |-z.2.val| < d.val
      rwa [abs_neg, abs_of_pos z.2.2.1]))⟩
  obtain ⟨y, r⟩ := exists_restriction p w s.right s.far_right ⟨d, fun z hz =>
    (s.from_right rfl _ _ _).mp (e _ _ (by
      change |z.2.val| < d.val
      rwa [abs_of_pos z.2.2.1]))⟩
  exact ⟨x,y,g.eq_join l r (fun z => e z 0 (show |(0:ℝ)| < _ from abs_zero.trans_lt d.2.1))⟩

end

end OAI.Geometry
