import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.Skein.SupportedInsertions

/-!
Evaluate mixed diagrams after unary and binary insertions and changes of labels on a closed wire.
-/

/-! ## Mixed-link calculus for placement -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing Skein.FramedCurve Set Function
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {F : Skein.TangleOperad} {h : PhaseMode} {L M N : Manifold.Collars.CollaredPiece 2}

namespace ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation

variable (g : MixedEvaluation F) (i : Skein.TangleOperad.Color h M)
  (k : Skein.TangleOperad.Color h N)
variable (p : Unary i.background k.background)

lemma normalizedValues_unary (hp : p.SupportedOnImages) (cl : k.background.Closed)
    {a n x} (hx : x ∈ g.normalizedValues i 0 a n) :
    F.one i k p x ∈ g.normalizedValues k 0 (a.place (p.placements ())) n := by
  have := g.place (fun _ => i) k p hp cl
    (a := fun _ => a) (x := fun _ => x) (k := fun _ => n) (fun _ => hx)
  simpa [Insertion.fiber, Ribbon.many_unit] using this

lemma val_unary (hp : p.SupportedOnImages) (cl : k.background.Closed)
    {a u x} (hx : x ∈ g.val i u a) :
    F.one i k p x ∈ g.val k (pushCharge (p.placements ()) u) (a.place (p.placements ())) := by
  have := g.val_place (fun _ => i) k p hp cl
    (a := fun _ => a) (x := fun _ => x) (u := fun _ => u) (fun _ => hx)

  simpa [Insertion.wt, Insertion.fiber, Ribbon.many_unit] using this

end ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation

section Binary
variable {B : Bool → Manifold.Collars.CollaredPiece 2}

namespace ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation
variable (g : MixedEvaluation F) (i : ∀ j, Skein.TangleOperad.Color h (B j))
  (k : Skein.TangleOperad.Color h N)
variable (p : Insertion (fun j => (i j).background) k.background)

private lemma binaryD (a b) :
    Disjoint (Ribbon.place a (p.placements false)).s (Ribbon.place b (p.placements true)).s :=
  p.sep (both a b) (show false ≠ true by decide)

lemma normalizedValues_binary (hp : p.SupportedOnImages) (cl : k.background.Closed)
    {a n b m x y} (hx : x ∈ g.normalizedValues (i false) 0 a n) (hy : y ∈ g.normalizedValues
        (i true) 0 b m) :
    F.twoOp i k p x y ∈ g.normalizedValues k 0
      ((a.place (p.placements false)).union (b.place (p.placements true)) (binaryD i k p a b))
      (n + m) := by
  have t := g.place i k p hp cl (a := both a b) (x := both x y)
    (k := both n m) (both hx hy)
  rw [Insertion.fiber, Ribbon.many_bool, Fintype.sum_bool] at t
  rw [add_comm n m]
  exact t

lemma val_binary (hp : p.SupportedOnImages) (cl : k.background.Closed)
    {a u b v x y} (hx : x ∈ g.val (i false) u a) (hy : y ∈ g.val (i true) v b) :
    F.twoOp i k p x y ∈ g.val k (pushCharge (p.placements false) u +
        pushCharge (p.placements true) v)
      ((a.place (p.placements false)).union (b.place (p.placements true)) (binaryD i k p a b)) := by
  have t := g.val_place i k p hp cl (a := both a b) (x := both x y)
    (u := both u v) (both hx hy)
  rw [Insertion.fiber, Ribbon.many_bool, Insertion.wt, Fintype.sum_bool, add_comm] at t
  exact t

end ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation
end Binary

namespace ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation
variable (g : MixedEvaluation F)

section Uno
variable (p : UnaryOp (nil h M) (nil h N))

lemma normalizedValues_uno (d : p.Supported) {a n x} (hx : x ∈ g.normalizedValues
      (Skein.TangleOperad.Color.empty h M) 0 a n) :
    F.insertOne p x ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h N) 0
      (a.place p.embedding) n :=
  g.normalizedValues_unary (Skein.TangleOperad.Color.empty h M) (Skein.TangleOperad.Color.empty h N)
    (phasedUnary p) d.supportedOnImages rfl hx

lemma val_uno (d : p.Supported) {u a x} (hx : x ∈ g.val (Skein.TangleOperad.Color.empty h M) u a) :
    F.insertOne p x ∈ g.val (Skein.TangleOperad.Color.empty h N) (pushCharge p.embedding u)
      (a.place p.embedding) :=
  g.val_unary (Skein.TangleOperad.Color.empty h M) (Skein.TangleOperad.Color.empty h N)
    (phasedUnary p) d.supportedOnImages rfl hx

end Uno

section Two
variable (p : BinaryOp (nil h L) (nil h M) (nil h N))

lemma normalizedValues_two (d : p.Supported)
    {n m a b x y} (hx : x ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h L) 0 a n)
    (hy : y ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h M) 0 b m) :
    F.insertTwo p x y ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h N) 0
      ((a.place p.leftEmbedding).union (b.place p.rightEmbedding) (p.disjoint_placedLinks a b))
        (n + m) :=
  g.normalizedValues_binary (fun j => Skein.TangleOperad.Color.ofBoundary
      (pairAt (nil h L) (nil h M) j)) (Skein.TangleOperad.Color.empty h N)
    (phasedBinary p) d.supportedOnImages rfl hx hy

lemma val_two (d : p.Supported)
    {u v a b x y} (hx : x ∈ g.val (Skein.TangleOperad.Color.empty h L) u a)
    (hy : y ∈ g.val (Skein.TangleOperad.Color.empty h M) v b) :
    F.insertTwo p x y ∈ g.val (Skein.TangleOperad.Color.empty h N) (pushCharge p.leftEmbedding u +
        pushCharge p.rightEmbedding v)
      ((a.place p.leftEmbedding).union (b.place p.rightEmbedding) (p.disjoint_placedLinks a b)) :=
  g.val_binary (fun j => Skein.TangleOperad.Color.ofBoundary (pairAt (nil h L) (nil h M) j))
    (Skein.TangleOperad.Color.empty h N)
    (phasedBinary p) d.supportedOnImages rfl hx hy

end Two

lemma normalizedValues_uno_put (P : F.OperadLaws) (p : UnaryOp (nil h M) (nil h N))
    (d : p.Supported)
    {n a x} (hx : F.objectOfBasedTangle x ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h M)
        0 a n) :
    F.objectOfBasedTangle (p.obj x) ∈ g.normalizedValues (Skein.TangleOperad.Color.empty h N) 0
      (a.place p.embedding) n :=
  g.normalizedValues_like (g.normalizedValues_uno p d hx) (P.insertOne_objectOfBasedTangle p x)

end ExoticSphere.Annulus.MixedDiagrams.MixedEvaluation

end

end OAI.Geometry

/-! ## Sites and gauges for closed wires -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing Skein.FramedCurve Set Function Skein.FramedFamily
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {F : Skein.TangleOperad} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

namespace ExoticSphere.Annulus.MixedDiagrams

namespace MixedEvaluation
variable (g : MixedEvaluation F) (i k : Skein.TangleOperad.Color h M)
  (p : Unary i.background k.background)

lemma val_gauge (hp : (p.placements ()).f = id) (cl : k.background.Closed)
    {u a x} (hx : x ∈ g.val i u a) :
    F.one i k p x ∈ g.val k u a := by
  have h := g.val_unary i k p (Insertion.supportedOnImages_of_gauge p hp) cl hx
  have e : p.placements () = .refl _ := Manifold.Collars.OrientedEmbedding.ext_fun hp
  have wt : pushCharge (.refl _) u = u := Topology.HermitianLine.Hc.push_id u
  rwa [e, Ribbon.place_refl, wt] at h

end MixedEvaluation

namespace FramedDiagrams
variable (g : FramedDiagrams) {X : Manifold.Collars.OrientedManifold 3}
include g

lemma live_exists (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) (u : Charge M.inside) :
    ∃ i : Skein.TangleOperad.Color h M, i.background.RealizedClosedWeight u := by
  have l := g.live_bare (i := (Skein.TangleOperad.Color.empty .bare M).background) rfl u
  cases h with
  | bare => exact ⟨Skein.TangleOperad.Color.empty .bare M,l⟩
  | lifted =>
    obtain ⟨a, h⟩ := l.2
    exact ⟨Skein.TangleOperad.Color.ofBackground (addBackground a.tangle), rfl,
        addBackgroundDecoratedTangle a.tangle, h⟩

lemma parity2 (a b : Ribbon X.toOpenManifold) {u v}
    (h : a.s = b.s) (ha : a.AdmitsFraming u) (hb : b.AdmitsFraming v) :
    ∃ w, u = v + (w + w) := by
  obtain ⟨f, t, s, x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := g.parity X hb t (s.trans h)
  exact ⟨x-y, by abel⟩

lemma blank_exists {J : Type} [Fintype J] {M : J → Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Skein.TangleOperad.Color h (M j)) (k : Skein.TangleOperad.Color h N)
    (e : ∀ j, Manifold.Collars.OrientedEmbedding (M j).inside N.inside)
      (hd : ColoredLink.DisjointRanges e)
    (u : ∀ j, Charge (M j).inside)
    (li : ∀ j, (i j).background.RealizedClosedWeight (u j))
    (lk : k.background.RealizedClosedWeight (∑ j, pushCharge (e j) (u j))) :
    ∃ p : Insertion (fun j => (i j).background) k.background, p.placements = e ∧
      p.SupportedOnImages := by
  choose a ha using fun j => (li j).2
  let m j := ColoredLink.blueLink (a j).tangle.w (g.regular (a j) (li j).closed)
  let b := ColoredLink.pack e hd m
  let f j := pushFrame (e j) (a j).tangle.w
  have eq : b.blue = ∑ j, f j := ColoredLink.many_blue _
  have red : b.red = 0 := by
    refine (ColoredLink.many_red _).trans (Finset.sum_eq_zero ?_)
    exact fun j _ => pushesFrame_zero (e j)
  have w : cohomologyClass _ b.blue = ∑ j, pushCharge (e j) (u j) := calc
    _ = b.charge := by simp only [ColoredLink.charge, red, cohomologyClass_zero, add_zero]
    _ = _ := (ColoredLink.charge_pack ..).trans (Finset.sum_congr rfl (fun j _ =>
      congrArg _ ((ColoredLink.charge_blueLink ..).trans (ha j))))
  obtain ⟨z, hz⟩ :=
    g.exists_tangle_with_framing b.compactFramingBlue (w.symm ▸ lk : k.background.RealizedClosedWeight
        (cohomologyClass _ b.blue))
  have carry_f j : PushesFrame (e j) (a j).tangle.w (f j) := PushesFrame.canonical ..
  have back j :
      Skein.TangleCategory.pullFrame (Inner (M j)) (e j).f z.tangle.w = (a j).tangle.w := by
    refine Eq.trans ?_ (carry_f j).back'
    funext x
    unfold Skein.TangleCategory.pullFrame
    rw [hz, eq, Finset.sum_apply, Fintype.sum_eq_single j]
    exact fun j' n => (carry_f j').off _ (disjoint_right.mp (hd n) (mem_range_self x))
  obtain ⟨p, hp, hz'⟩ := (insertionSample_insertion e hd a z back).exists
  refine ⟨p, hp, p.supportedOnImages_at (fun j => (a j).tangle) ?_⟩
  rw [hp, ← p.underlying_insert a, hz', hz, eq]
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero
    (fun j _ => (carry_f j).off _ (fun h => hx (mem_iUnion_of_mem j h)))

end FramedDiagrams
end ExoticSphere.Annulus.MixedDiagrams

end

end OAI.Geometry
