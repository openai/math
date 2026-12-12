import OAI.Geometry.ExoticSphere.Sweep.PathSubdivision

/-!
Compare two cuts of a sweep by subdividing the transport and applying the snake identities.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

namespace Step

/-- A collection of operations, graded by support and exchange degree. -/
abbrev Class (C : Interpretation X) (s : Skein.WeightedTangle.Site M) :=
  SupportPair M.inside.X → Degree → Step C s → Prop

variable {V F : SupportPair M.inside.X} {a b : Step C s} {p q : Degree} {K : Class C s}

def perp (K : Class C s) : Class C s :=
  fun V p a => ∀ ⦃F q b⦄, K F q b → Separated V F → CommutesUpTo a b (koszulSign p q)

lemma polarization (h : K V p a) : perp (perp K) V p a := by
  intro _ _ _ g sep
  rw [koszulSign_comm]
  exact (g h sep.symm).symm (koszulSign_sq ..)

inductive Primitive (D : Transport W g) (d : Portless s) :
    SupportPair M.inside.X → Degree → Step C s → Prop
  | window {N : Manifold.Collars.CollaredPiece 2} (A : Window N M) {f : Arrow C (vac N)} {p} (gr : f.grade p) :
      Primitive D d A.support p (A.step W d f)
  | pass {P : Topology.Prism} {p q : P} (x : ClosedPath X g (fun _ => vac M) p q) :
      Primitive D d (zone x) 0 (transportStep D d x)

end Step

def AdmissibleStep (D : Transport W g) (d : Portless s) : Step.Class C s :=
  Step.perp (Step.perp (Step.Primitive D d))

namespace AdmissibleStep
variable {D : Transport W g} {d : Portless s}
    {V F : SupportPair M.inside.X} {a b : Step C s} {p q : Degree}

lemma primitive (h : Step.Primitive D d V p a) :
    Step.perp (Step.Primitive D d) V p a := by
  intro _ _ _ k sep
  cases h with
  | window A gr =>
    cases k with
    | window B gr' => exact A.commutesUpTo B W d sep gr gr'
    | pass x =>
      rw [koszulSign_zero]
      exact (transportStep_commutes_window D d x A _ sep.symm).symm (one_mul _)
  | pass x =>
    rw [koszulSign_comm, koszulSign_zero]
    cases k with
    | window B gr => exact transportStep_commutes_window D d x B _ sep
    | pass y => exact commutesUpTo_square D d x y sep

lemma test (h : AdmissibleStep D d V p a) :
    Step.perp (Step.Primitive D d) V p a :=
  fun _ _ _ k => h (primitive k)

lemma commutesUpTo (h : AdmissibleStep D d V p a) (k : AdmissibleStep D d F q b)
    (sep : Separated V F) :
    CommutesUpTo a b (koszulSign p q) :=
  h (test k) sep

lemma mono (h : AdmissibleStep D d V p a) (s : V ≤ F) :
    AdmissibleStep D d F p a :=
  fun _ _ _ k sep => h k (sep.mono s le_rfl)

lemma rep (h : AdmissibleStep D d V p a) (e : p.1 = q.1) :
    AdmissibleStep D d V q a := by
  intro _ _ _ k sep
  have m := h k sep
  rw [koszulSign, e] at m
  exact m

lemma zero (h : AdmissibleStep D d V p a) (e : p.1 = 0) :
    AdmissibleStep D d V 0 a := h.rep e

lemma commutesUpTo_left (h : AdmissibleStep D d V 0 a) (k : AdmissibleStep D d F q b)
    (sep : Separated V F) : CommutesUpTo a b 1 := by
  have m := h.commutesUpTo k sep
  rwa [koszulSign_comm, koszulSign_zero] at m

lemma commutesUpTo_right (h : AdmissibleStep D d V p a) (k : AdmissibleStep D d F 0 b)
    (sep : Separated V F) : CommutesUpTo a b 1 := by
  have m := h.commutesUpTo k sep
  rwa [koszulSign_zero] at m

lemma mul (h : AdmissibleStep D d V p a) (k : AdmissibleStep D d V q b) :
    AdmissibleStep D d V (p+q) (a*b) := by
  intro _ _ _ z sep
  rw [add_koszulSign]
  exact (h z sep).mul_left (k z sep)

lemma left (h : AdmissibleStep D d V 0 a) (k : AdmissibleStep D d V q b) :
    AdmissibleStep D d V q (a*b) :=
  zero_add q ▸ h.mul k

end AdmissibleStep

lemma Window.admissibleStep (A : Window N M) (D : Transport W g) (d : Portless s)
    {f : Arrow C (vac N)} {p} (gr : f.grade p) :
    AdmissibleStep D d A.support p (A.step W d f) :=
  Step.polarization (.window A gr)

lemma transportStep_admissible (D : Transport W g) (d : Portless s)
    {p q : P} (x : ClosedPath X g (fun _ => vac M) p q) :
    AdmissibleStep D d (zone x) 0 (transportStep D d x) :=
  Step.polarization (.pass x)

structure StepContext (W : FunctorialAction C) (g : Prop) (c : Sweep.Slots U M)
    (s : Skein.WeightedTangle.Site M) where
  transport : Transport W g
  portless : Portless s

namespace StepContext

variable {c : Sweep.Slots U M}
  (G : StepContext W g c s)
  {z : ClosedTerm X True (vacuumStrip U)}

abbrev AllowedSteps (i : Interval) :=
  AdmissibleStep G.transport G.portless (c.window i).support

def localStroke (i : Interval) := (c.window i).step W G.portless

def transportStep (o : c.ok (i ⊔ j)) (z : ClosedTerm X True (vacuumStrip U)) :=
  Sweep.transportStep G.transport G.portless (movingWindowPath c g o z)

def start (A : DualPair C t z) := G.localStroke t.first A.eta

def stop (A : DualPair C t z) := G.localStroke t.last A.eps

lemma localStroke_admissibleStep (i : Interval) {f : Arrow C (vacuumStrip U)} {p} (gr : f.grade p) :
    G.AllowedSteps i p (G.localStroke i f) :=
  (c.window i).admissibleStep G.transport G.portless gr

lemma transportStep_admissible (o : c.ok (i ⊔ j)) (z : ClosedTerm X True (vacuumStrip U)) :
    G.AllowedSteps (i ⊔ j) 0 (G.transportStep o z) :=
  (Sweep.transportStep_admissible G.transport G.portless _).mono (zone_movingWindowPath c g o z)

lemma start_admissibleStep (A : DualPair C t z) : G.AllowedSteps t.first 0 (G.start A) :=
  (G.localStroke_admissibleStep _ A.grade_eta).zero A.homDegree_zero

lemma stop_admissibleStep (A : DualPair C t z) : G.AllowedSteps t.last 0 (G.stop A) :=
  (G.localStroke_admissibleStep _ A.grade_eps).zero (by simp [A.homDegree_zero])

lemma localStroke_mul (i : Interval) {a b : Arrow C (vacuumStrip U)} (e : a.src = b.tgt) :
    G.localStroke i (a*b) = G.localStroke i a * G.localStroke i b :=
  (c.window i).step_mul W G.portless a b e

lemma inner (o : c.ok k) (a : i ≤ k) {f v}
    (h : v ∈ (inside U k i).step W (vacuumStrip_portless U) f) :
    G.localStroke k v ≤ G.localStroke i f := by
  have r := (c.window k).pre_step W G.portless _ h
  rwa [c.pre_window o a] at r

lemma snake_le (A : DualPair C t z) (o : c.ok t.hull) :
    G.localStroke t.hull (A.snake W) ≤ G.stop A * G.start A := by
  rw [DualPair.snake, OrderedTriple.zigzag, G.localStroke_mul _ (A.join W)]
  apply Step.mul_mono
  · exact G.inner o t.last_le ((pairSlots U t.lh t.last_le t.l_last).right_step z W A.eps)
  · exact G.inner o t.first_le ((pairSlots U t.first_le t.rh t.first_r).left_step z W A.eta)

end StepContext

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

private lemma turn {os ot us vt is' it : Step C s} {k : ℂ}
    (vo : CommutesUpTo vt ot 1)
    (iu : CommutesUpTo it us 1)
    (oo : CommutesUpTo os ot 1)
    (ii : CommutesUpTo it is' 1)
    (vu : CommutesUpTo vt us k)
    (ou : CommutesUpTo os us 1)
    (vi : CommutesUpTo vt is' 1) :
    os * (vt * (ot*it) * us) * is' =
      k • (ot * (us * (os*is') * vt) * it) := by
  simp only [mul_assoc]
  rw [vo.commute_assoc, iu.commute_assoc, oo.commute_assoc, ii.comm,
    vu.assoc, Step.smul_right, Step.smul_right, ou.commute_assoc, vi.commute_assoc]

variable {c : Sweep.Slots U M} {V : SupportPair M.inside.X}
  {z y : ClosedTerm X True (vacuumStrip U)}

lemma AdmissibleInterval.shortLeg (h : AdmissibleInterval c V t.hull) : Leg c V t.r t.l :=
  h.leg t.rh t.lh

namespace StepContext

variable (G : StepContext W g c s)

def phase (o : c.ok (i ⊔ j)) (z : ClosedTerm X True (vacuumStrip U))
    (f : Arrow C (vacuumStrip U)) :=
  G.transportStep o z * G.localStroke i f

lemma phase_admissibleStep (o : c.ok (i ⊔ j)) (z : ClosedTerm X True (vacuumStrip U))
    {f : Arrow C (vacuumStrip U)} {p} (gr : f.grade p) :
    G.AllowedSteps (i ⊔ j) p (G.phase o z f) :=
  (G.transportStep_admissible o z).left ((G.localStroke_admissibleStep _ gr).mono
      (c.support_mono o le_sup_left))

lemma short_le (h : AdmissibleInterval c V t.hull) (hy : AdmissibleSweepTerm c V g y)
    {A : DualPair C t y} {r} (a : A.ScaledSnake G.transport r) :
    r • h.shortLeg.walk G.transport G.portless hy ≤ G.stop A * G.start A := by
  refine (Step.smul_mono _ (h.shortLeg.walk_short G.transport G.portless hy h t.lr_hull)).trans ?_
  rw [← Window.step_smul]
  change G.localStroke _ (_ • G.transport.transportId (t.directPath g y)) ≤ _
  rw [← a]
  exact G.snake_le A h.ok

lemma transportable_assoc {hz : AdmissibleSweepTerm c V g z} {hy : AdmissibleSweepTerm c V g y} {f}
    (p : Transportable G.transport G.portless hz hy f)
    (L : Leg c V i j) (a : Step C s) :
    L.walk G.transport G.portless hy * (G.localStroke i f * a) =
      G.localStroke j f * (L.walk G.transport G.portless hz * a) := by
  rw [localStroke, localStroke, ← mul_assoc, p.walk L, mul_assoc]

lemma unravel {hz : AdmissibleSweepTerm c V g z} {hy : AdmissibleSweepTerm c V g y}
    {f g'} (p : Transportable G.transport G.portless hz hy f)
    (q : Transportable G.transport G.portless hy hz g')
    (h : AdmissibleInterval c V t.hull)
    (L : Leg c V i j) (R : Leg c V t.l k)
    (dest : c.window j = c.window t.r)
    {a : Step C s}
    (split : a ≤ R.walk G.transport G.portless hz * h.shortLeg.walk G.transport G.portless hz *
      L.walk G.transport G.portless hz)
    {A : DualPair C t y} {r} (scale : A.ScaledSnake G.transport r) :
    r • (a * G.localStroke i (g' * f)) ≤
      G.phase R.span z g' * (G.stop A * G.start A) * G.phase L.span y f := by
  refine (Step.smul_mono _ (Step.mul_mono split le_rfl)).trans ?_
  have hj : G.localStroke j = G.localStroke t.r := by unfold localStroke; rw [dest]
  rw [G.localStroke_mul _ (q.route.join p.route), mul_assoc, mul_assoc,
    G.transportable_assoc q L, hj, G.transportable_assoc q h.shortLeg]
  rw [← mul_assoc, ← mul_assoc, ← Step.smul_left, ← Step.smul_right]
  exact Step.mul_mono
    (Step.mul_mono (Step.mul_mono (R.walk_le ..) le_rfl) (G.short_le h hy scale))
    (Step.mul_mono (L.walk_le ..) le_rfl)

end StepContext

/-! Geometry of two gaps, legs across and back. -/

structure PairedGaps (c : AnnularChart U M) (V : SupportPair M.inside.X)
    (s t : OrderedTriple) : Prop where
  left : AdmissibleInterval c.slots V s.hull
  right : AdmissibleInterval c.slots V t.hull
  pair : s.hull.Pair t.hull

namespace PairedGaps

variable {c : AnnularChart U M} {s t : OrderedTriple} (h : PairedGaps c V s t)

include h
lemma across : Leg c.slots V s.l t.r.dn :=
  ⟨h.left.mono s.lh, (h.right.mono t.rh).dn,
    sup_comm s.l t.r.dn ▸ (h.pair.mono s.lh t.rh).complement⟩

lemma back : Leg c.slots V t.l s.r :=
  ⟨h.right.mono t.lh, h.left.mono s.rh,
    sup_comm t.l s.r ▸ (h.pair.mono s.rh t.lh).short⟩

lemma across_lastLeft : (s.l ⊔ t.r.dn).Pair s.last :=
  (s.l_last.pair h.left.short s.lh s.last_le).supL
    (h.pair.mono s.last_le t.rh).dn

lemma across_firstRight : (s.l ⊔ t.r.dn).Pair t.first :=
  (h.pair.mono s.lh t.first_le).supL
    (t.first_r.pair h.right.short t.first_le t.rh).dn

lemma back_lastRight : (t.l ⊔ s.r).Pair t.last :=
  (t.l_last.pair h.right.short t.lh t.last_le).supL
    (h.pair.mono s.rh t.last_le)

lemma back_firstLeft : s.first.Pair (t.l ⊔ s.r) :=
  (h.pair.mono s.first_le t.lh).supR
    (s.first_r.pair h.left.short s.first_le s.rh)

lemma apart : (s.l ⊔ t.r.dn).Pair (t.l ⊔ s.r) :=
  (h.across_firstRight.mono le_rfl t.left_le_first).supR
    (h.across_lastLeft.mono le_rfl s.right_le_last)

lemma slides {v : Skein.WeightedTangle.Site M} (G : StepContext W g c.slots v)
    (A : DualPair C s z) (B : DualPair C t y)
    {f g' : Arrow C (vacuumStrip U)} {p q}
    (gf : f.grade p) (gg : g'.grade q) :
    G.stop A * (G.phase h.back.span z g' * (G.stop B * G.start B) *
        G.phase h.across.span y f) * G.start A =
    koszulSign q p • (G.stop B * (G.phase h.across.span y f * (G.stop A * G.start A) *
        G.phase h.back.span z g') * G.start B) := by
  have u := G.phase_admissibleStep h.across.span y gf
  have v' := G.phase_admissibleStep h.back.span z gg
  exact turn
    (v'.commutesUpTo_right (G.stop_admissibleStep B) (c.separated h.back_lastRight))
    ((G.start_admissibleStep B).commutesUpTo_left u (c.separated h.across_firstRight).symm)
    ((G.stop_admissibleStep A).commutesUpTo_left (G.stop_admissibleStep B) (c.separated (h.pair.mono s.last_le t.last_le)))
    ((G.start_admissibleStep B).commutesUpTo_left (G.start_admissibleStep A) (c.separated (h.pair.mono s.first_le t.first_le)).symm)
    (v'.commutesUpTo u (c.separated h.apart).symm)
    ((G.stop_admissibleStep A).commutesUpTo_left u (c.separated h.across_lastLeft).symm)
    (v'.commutesUpTo_right (G.start_admissibleStep A) (c.separated h.back_firstLeft).symm)

end PairedGaps

lemma Interval.Before.between' (h : k.Before j) (g : j.Before i) : j ≤ i ⊔ k :=
  sup_comm k i ▸ h.between g

lemma Leg.walk_three (L : Leg c V i j) {r t : Interval}
    (u : Leg c V i r) (m : Leg c V r t) (v : Leg c V t j)
    (a : j.Before t) (b : t.Before r) (e : r.Before i)
    (D : Transport W g) (d : Portless s) (hz : AdmissibleSweepTerm c V g z) :
    L.walk D d hz ≤ v.walk D d hz * m.walk D d hz * u.walk D d hz :=
  (L.walk_split D d hz m.lo ((a.trans b).between' e)).trans <|
    Step.mul_mono
      ((L.split_r m.lo ((a.trans b).between' e)).walk_split D d hz m.hi (a.between' b)) le_rfl

lemma Leg.walk_dn {c : AnnularChart U M} (L : Leg c.slots V i j)
    (D : Transport W g) (d : Portless s) (hz : AdmissibleSweepTerm c.slots V g z) :
    Leg.walk (i := i.dn) (j := j.dn) (L.shift (-1)) D d hz = L.walk D d hz :=
  L.walk_shift ..

namespace PairedGaps
variable {c : AnnularChart U M} {S : OrderedTriple} (h : PairedGaps c V S t)
    (D : Transport W g) (d : Portless s)

lemma split_right (hy : AdmissibleSweepTerm c.slots V g y) :
    h.right.long.walk D d hy ≤ h.across.walk D d hy *
      h.left.shortLeg.walk D d hy * h.back.walk D d hy :=
  h.right.long.walk_three h.back h.left.shortLeg h.across
    (h.pair.mono S.lh t.rh).dn.1 S.lr (h.pair.mono S.rh t.lh).1 D d hy

lemma split_left (hz : AdmissibleSweepTerm c.slots V g z) :
    h.left.long.walk D d hz ≤ h.back.walk D d hz *
      h.right.shortLeg.walk D d hz * h.across.walk D d hz := by
  rw [← h.back.walk_dn, ← h.right.shortLeg.walk_dn]
  exact h.left.long.walk_three h.across (h.right.shortLeg.shift (-1)) (h.back.shift (-1))
    (h.pair.mono S.rh t.lh).1.dn t.lr.dn (h.pair.mono S.lh t.rh).dn.1 D d hz

end PairedGaps

abbrev SweepRegion.stepContext (B : SweepRegion X U s) (D : Transport W g) :
    StepContext W g B.slots s :=
  ⟨D, B.portless⟩

namespace DualPair

variable (A : DualPair C t z)
  (D : Transport W g)
  (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
  (hz : AdmissibleSweepTerm B.slots B.regionSupport g z)

def traceWithInsertion (f : Arrow C (vacuumStrip U)) :=
  A.exit W (B.backgroundSlot h) *
    (A.sweepArrow D B h hz * W.applyContext ((B.backgroundSlot h).left A.spectator).slot f) *
    A.enter W (B.backgroundSlot h)

lemma traceWithInsertion_point :
    A.traceWithInsertion D B h hz (C.idArrow z) = A.traceStroke D B h hz := by
  rw [traceWithInsertion, traceStroke, W.applyContext_idArrow]
  exact congrArg (A.exit W (B.backgroundSlot h) * · * _) (A.sweepArrow_route D B h hz).before

lemma traceWithInsertion_route (f) :
    (A.traceWithInsertion D B h hz f).Route B.background B.background :=
  ⟨(A.enter_route W (B.backgroundSlot h)).1, (A.exit_route W (B.backgroundSlot h)).2⟩

lemma traceWithInsertion_mem {f : Arrow C (vacuumStrip U)} (r : f.Route z z) :
    A.traceWithInsertion D B h hz f ∈
      (B.stepContext D).stop A * (h.long.walk D B.portless hz *
          (B.stepContext D).localStroke t.l f) * (B.stepContext D).start A := by
  have t := A.sweepArrow_route D B h hz
  have e := A.exit_route W (B.backgroundSlot h)
  have g := r.applyContext W.toContextAction ((B.backgroundSlot h).left A.spectator).slot
  exact Step.mul_mem
    (Step.mul_mem (A.exit_mem ..)
      (Step.mul_mem (h.long.walk_mem D B.portless hz _ (B.long_separated h A.spectator))
        (Window.mem_step ..) (t.join g))
      (e.join (t.mul g)))
    (A.enter_mem ..) ((e.mul (t.mul g)).join (A.enter_route ..))

lemma traceWithInsertion_expand {f : Arrow C (vacuumStrip U)} (r : f.Route z z)
    {k : ℂ} {a : Step C s}
    (go : k • (h.long.walk D B.portless hz * (B.stepContext D).localStroke t.l f) ≤ a) :
    k • A.traceWithInsertion D B h hz f ∈
      (B.stepContext D).stop A * a * (B.stepContext D).start A := by
  have m := Step.smul_mem k (A.traceWithInsertion_mem D B h hz r)
  rw [← Step.smul_left, ← Step.smul_right] at m
  exact Step.mono (Step.mul_mono (Step.mul_mono le_rfl go) le_rfl) m

end DualPair

lemma gap_slide
    {D : Transport W g}
    {B : SweepRegion X U s} {S : OrderedTriple}
    (hs : B.admissibleInterval S.hull) (ht : B.admissibleInterval t.hull)
    (sep : S.hull.Pair t.hull)
    {A : DualPair C S z} {E : DualPair C t y} {a b : ℂ}
    (scale₁ : A.ScaledSnake D a) (scale₂ : E.ScaledSnake D b)
    {hz : AdmissibleSweepTerm B.slots B.regionSupport g z}
    {hy : AdmissibleSweepTerm B.slots B.regionSupport g y}
    {u v : Arrow C (vacuumStrip U)}
    (p : Transportable D B.portless hz hy u) (q : Transportable D B.portless hy hz v)
    {i j} (gu : u.grade i) (gv : v.grade j) :
    b • A.traceWithInsertion D B hs hz (v * u) = koszulSign j i • a • E.traceWithInsertion D B ht hy
      (u * v) := by
  have h : PairedGaps B.annularChart B.regionSupport S t := ⟨hs, ht, sep⟩
  have l := A.traceWithInsertion_expand D B hs hz (q.route.mul p.route)
    ((B.stepContext D).unravel p q ht h.across h.back (B.annularChart.window_dn _) (h.split_left ..) scale₂)
  have r := E.traceWithInsertion_expand D B ht hy (p.route.mul q.route)
    ((B.stepContext D).unravel q p hs h.back h.across rfl (h.split_right ..) scale₁)
  rw [h.slides (B.stepContext D) A E gu gv] at l
  exact Step.unique _ l (Step.smul_mem _ r)
    ((A.traceWithInsertion_route D B hs hz (v*u)).1.trans (E.traceWithInsertion_route D B ht hy (u*v)).1.symm)

end Sweep

end

end OAI.Geometry.ExoticSphere
