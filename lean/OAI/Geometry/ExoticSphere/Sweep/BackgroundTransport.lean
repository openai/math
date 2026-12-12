import OAI.Geometry.ExoticSphere.Sweep.LocalSteps

/-!
Extend transport of a wire in the vacuum to a diagram with a separated background.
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
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {t : ∀ i, Skein.WeightedTangle.Site (L i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}

open _root_.CategoryTheory

/-- Field of motion of a family. -/
def area {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}
    (x : ∀ p, Term X g (t p) (s p)) :=
  supportPush Prod.snd (familyFootprint x)

lemma area_const (x : Term X g t s) :
    Sweep.area (fun _ : P => x) ≤ footprint x :=
  back_push.mp (familyFootprint_const x)

section

variable {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}
    {p q : P}

lemma path_pull (x : ∀ p, Term X g (t p) (s p)) (j : Q ⟶ P) :
    familyFootprint (fun r => x (j r)) ≤
      supportBack (Prod.map j id) (familyFootprint x) :=
  RawSupport.pull_footprint (fun p => framedSupport (x p)) (continuous_iff_continuousAt.mpr
      (tendsto_prismMap j))

lemma area_pull (x : ∀ p, Term X g (t p) (s p)) (j : Q ⟶ P) :
    Sweep.area (fun r => x (j r)) ≤ Sweep.area x :=
  back_push.mp ((path_pull x j).trans (supportBack_mono (back_push.mpr le_rfl)))

lemma footprint_area (x : ∀ p, Term X g (t p) (s p)) (r) :
    footprint (x r) ≤ Sweep.area x :=
  (familyFootprint_slice x r).trans (supportBack_mono (back_push.mpr le_rfl))

def zone (x : TermPath X g t s p q) :=
  Sweep.area x.atP ⊔ (fullSupport x.lo ⊔ fullSupport x.hi)

lemma zone_le {x : TermPath X g t s p q} {V}
    (h : Sweep.area x.atP ≤ V) (l : fullSupport x.lo ≤ V) (r : fullSupport x.hi ≤ V) :
    zone x ≤ V :=
  sup_le h (sup_le l r)

lemma area_zone (x : TermPath X g t s p q) :
    Sweep.area x.atP ≤ zone x := le_sup_left

lemma low_le (x : TermPath X g t s p q) :
    fullSupport x.lo ≤ zone x := le_sup_left.trans le_sup_right

lemma high_le (x : TermPath X g t s p q) :
    fullSupport x.hi ≤ zone x := le_sup_right.trans le_sup_right

lemma path_zone (x : TermPath X g t s p q) :
    familyFootprint x.atP ≤ supportBack Prod.snd (zone x) :=
  back_push.mpr (area_zone x)

lemma zone_fullSupport_le {x : TermPath X g t s p q} {V}
    (h : ∀ r, fullSupport (x.atP r) ≤ V) :
    zone x ≤ V :=
  zone_le (back_push.mp (familyFootprint_le h)) (h _) (h _)

variable {x : ∀ p, ClosedTerm X g (s p)} {y : ∀ p, Term X g (t p) (vac M)}

lemma Separated.total (h : Separated (Sweep.area x) (Sweep.area y)) :
    Separated (familyFootprint x) (familyFootprint y) :=
  (h.pull continuous_snd).mono (back_push.mpr le_rfl) (back_push.mpr le_rfl)

lemma totalSupport_superpose (d : ∀ p, Portless (s p)) (h : Separated (familyFootprint x)
      (familyFootprint y)) :
    totalSupport (fun p => superpose (d p) (x p) (y p) (h.path p)) = totalSupport x +
      totalSupport y := by
  simp only [totalSupport, framedSupport_superpose]; rfl

lemma path_superpose (d : ∀ p, Portless (s p)) (h : Separated (familyFootprint x)
      (familyFootprint y)) :
    familyFootprint (fun p => superpose (d p) (x p) (y p) (h.path p)) =
      familyFootprint x ⊔ familyFootprint y := by
  rw [familyFootprint, totalSupport_superpose d h]
  exact (h.mono RawSupport.reducedSupport_footprint
      RawSupport.reducedSupport_footprint).footprint_sum _

lemma area_superpose (d : ∀ p, Portless (s p)) (h : Separated (familyFootprint x)
      (familyFootprint y)) :
    Sweep.area (fun p => superpose (d p) (x p) (y p) (h.path p)) = Sweep.area x ⊔ Sweep.area y := by
  rw [Sweep.area, path_superpose d h]
  exact Prod.ext (image_union ..) (image_union ..)

variable {x : ClosedPath X g s p q} {y : TermPath X g t (fun _ => vac M) p q}

lemma Separated.motion (h : Separated (zone x) (zone y)) :
    Separated (familyFootprint x.atP) (familyFootprint y.atP) :=
  (h.pull continuous_snd).mono (path_zone x) (path_zone y)

def combine (d : ∀ p, Portless (s p))
    (x : ClosedPath X g s p q) (y : TermPath X g t (fun _ => vac M) p q)
    (h : Separated (zone x) (zone y)) :
    TermPath X g t s p q where
  atP r := superpose (d r) (x.atP r) (y.atP r) (h.motion.path r)
  plot := superpose_smoothFamily d x.plot y.plot h.motion
  start := (h.mono (low_le x) (low_le y)).disjointColors x.start y.start
  finish := (h.mono (high_le x) (high_le y)).disjointColors x.finish y.finish

lemma markedWire_lo (v : TermPath X g t s p q) : markedWire v.lo = markedWire (v.atP p) := rfl

lemma markedWire_hi (v : TermPath X g t s p q) : markedWire v.hi = markedWire (v.atP q) := rfl

lemma zone_combine (d : ∀ p, Portless (s p)) (h : Separated (zone x) (zone y)) :
    zone (combine d x y h) = zone x ⊔ zone y := by

  have a : Sweep.area (combine d x y h).atP = Sweep.area x.atP ⊔ Sweep.area y.atP :=
    area_superpose d h.motion
  have b : fullSupport (combine d x y h).lo = fullSupport x.lo ⊔ fullSupport y.lo :=
    fullSupport_adjoin (d p) _ _ (h.mono (low_le x) (low_le y))
  have c : fullSupport (combine d x y h).hi = fullSupport x.hi ⊔ fullSupport y.hi :=
    fullSupport_adjoin (d q) _ _ (h.mono (high_le x) (high_le y))
  unfold zone
  rw [a, b, c]
  ac_rfl

end

lemma zone_const (p q : P) (x : Term X True t s) :
    zone (TermPath.const (g := g) p q x) ≤ fullSupport x :=
  zone_fullSupport_le fun _ => le_rfl

section
variable {t : P → ∀ i, Skein.WeightedTangle.Site (L i)} {p q : P}

/-- Act against a constant background. -/
def under (d : Portless s) (a : ClosedTerm X True s)
    (x : TermPath X g t (fun _ => vac M) p q)
    (h : Separated (fullSupport a) (zone x)) :=
  combine (fun _ => d) (TermPath.const p q a) x
    (h.mono (zone_const _ _ _) le_rfl)

lemma markedWire_under (d : Portless s) (a : ClosedTerm X True s)
    (x : TermPath X g t (fun _ => vac M) p q)
    (h : Separated (fullSupport a) (zone x)) (i) :
    markedWire ((under d a x h).atP i) = markedWire a + markedWire (x.atP i) := rfl

lemma zone_under (d : Portless s) (a : ClosedTerm X True s)
    (x : TermPath X g t (fun _ => vac M) p q)
    (h : Separated (fullSupport a) (zone x)) :
    zone (under d a x h) ≤ fullSupport a ⊔ zone x := by
  rw [under, zone_combine]
  exact sup_le_sup (zone_const ..) le_rfl

end

variable {p q : P}

def transportLocalStep (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q) : LocalStep C d where
  support := zone x
  lo := x.lo
  hi := x.hi
  low := low_le x
  high := high_le x
  eval a h := D.transportId (under d a x h)
  src _ _ := rfl
  tgt _ _ := rfl

def transportStep (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q) :=
  (transportLocalStep D d x).step

lemma transportId_under_mem (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q)
    (a : ClosedTerm X True s) (h : Separated (fullSupport a) (zone x)) :
    D.transportId (under d a x h) ∈ transportStep D d x :=
  (transportLocalStep D d x).mem a h

lemma mem_transportStep_iff (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q) (v) :
    v ∈ transportStep D d x ↔ ∃ a h, D.transportId (under d a x h) = v :=
  Iff.rfl

lemma transportStep_commutes_window (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q)
    (B : Window N M) (f : Arrow C (vac N))
    (sep : Separated (zone x) B.support) :
    CommutesUpTo (transportStep D d x) (B.step W d f) 1 := by
  apply (transportLocalStep D d x).commutesUpTo (B.localLocalStep W d f) sep
  intro a h k
  change Separated (fullSupport a) (zone x) at h
  change Separated (fullSupport a) B.support at k
  rw [Arrow.one_action]
  let air : MovingContext X g (fun _ => vac N) (fun _ => s) p q :=
    combine (fun _ => d) (under d a x h) (TermPath.const p q (B.hole X True))
      ((k.sup_left sep).mono (zone_under ..) ((zone_const ..).trans (B.hole_fullSupport ..)))
  have fill (y : ClosedTerm X True (vac N)) :
      air.fill (TermPath.const p q y) =
      under d ((B.port d a k).fill y) x (B.load_separated d a k h sep.symm y) := by
    refine TermPath.ext (funext fun r => markedWire_ext ?_)
    change markedWire (Context.fill (air.atP r) _) =
      markedWire ((B.port d a k).fill y) + markedWire (x.atP r)
    rw [markedWire_fill, B.markedWire_load, B.markedWire_up]

    change markedWire a + markedWire (x.atP r) + markedWire (B.hole X g) + (markedWire y).push B.e =
      _
    rw [B.markedWire_hole, add_zero, add_right_comm]
  have e := D.transportId_movingContext air f
  rw [fill, fill] at e
  exact e

private lemma grid (d : Portless s) (x : P → ClosedTerm X g s) (y : Q → ClosedTerm X g (vac M))
    (px : TermPlot x) (py : TermPlot y) (sep : Separated (Sweep.area x) (Sweep.area y)) :
    ∃ f : P.prod Q → ClosedTerm X g s, TermPlot f ∧
      ∀ (i : P) (j : Q), markedWire (f (Topology.Prism.pair i j)) = markedWire (x i) +
        markedWire (y j) :=
  ⟨_, superpose_smoothFamily (fun _ => d) (px.reindex (Topology.Prism.fst P Q))
      (py.reindex (Topology.Prism.snd P Q))
    (sep.mono (area_pull x (Topology.Prism.fst P Q)) (area_pull y (Topology.Prism.snd P Q))).total,
    fun _ _ => rfl⟩

/-- Exchange via square. -/
lemma commutesUpTo_square (D : Transport W g) (d : Portless s)
    (x : ClosedPath X g (fun _ => vac M) p q)
    {l r : Q} (y : ClosedPath X g (fun _ => vac M) l r)
    (sep : Separated (zone x) (zone y)) :
    CommutesUpTo (transportStep D d x) (transportStep D d y) 1 := by
  apply (transportLocalStep D d x).commutesUpTo (transportLocalStep D d y) sep
  intro a h k
  change Separated (fullSupport a) (zone x) at h
  change Separated (fullSupport a) (zone y) at k
  refine Eq.trans ?_ (Arrow.one_action _).symm

  let A := under d a x h
  let B := under d a y k
  have px : Separated (zone A) (zone y) := (k.sup_left sep).mono (zone_under ..) le_rfl
  have py : Separated (zone B) (zone x) := (h.sup_left sep.symm).mono (zone_under ..) le_rfl
  let low := under d B.lo x (py.mono (low_le _) le_rfl)
  let high := under d B.hi x (py.mono (high_le _) le_rfl)
  let left := under d A.lo y (px.mono (low_le _) le_rfl)
  let right := under d A.hi y (px.mono (high_le _) le_rfl)
  change D.transportId high * D.transportId left = D.transportId right * D.transportId low
  obtain ⟨f, pp, fact⟩ := grid d A.atP y.atP A.plot y.plot (px.mono (area_zone A) (area_zone y))
  have pf (i : P) (j : Q) :
      markedWire (f (Topology.Prism.pair i j)) = markedWire a + markedWire (x.atP i) + markedWire (y.atP j) := by
    rw [fact]
    unfold A; rw [markedWire_under]
  exact (D.parallel_square low high left right pp
    (fun i => markedWire_ext (by unfold low B; rw [pf, markedWire_under, markedWire_lo, markedWire_under, add_right_comm]))
    (fun i => markedWire_ext (by unfold high B; rw [pf, markedWire_under, markedWire_hi, markedWire_under, add_right_comm]))
    (fun j => markedWire_ext (by unfold left A; rw [pf, markedWire_under, markedWire_lo, markedWire_under]))
    (fun j => markedWire_ext (by unfold right A; rw [pf, markedWire_under, markedWire_hi, markedWire_under]))).balance

lemma supportPush_comp {A B E : Type} (f : B → E) (j : A → B) (U) :
    supportPush f (supportPush j U) = supportPush (f ∘ j) U :=
  Prod.ext (image_image ..) (image_image ..)

section
variable {t : P → ∀ i, Skein.WeightedTangle.Site (L i)} {A : P → Window N M}

namespace SmoothWindows

lemma disjointColors_up (A : Window N M) {v : ∀ i, Skein.WeightedTangle.Site (L i)}
    (x : Term X g v (vac N)) (h : DisjointWeights x.profile) :
    DisjointWeights (A.up x).profile :=
  (A.up (x.valid h)).disjointWeights

/-- Lift into moving windows. -/
def lift (pp : SmoothWindows A)
    (x : TermPath X g t (fun _ => vac N) p q) :
    TermPath X g t (fun _ => vac M) p q where
  atP r := (A r).up (x.atP r)
  plot := pp.up x.plot
  start := disjointColors_up _ _ x.start
  finish := disjointColors_up _ _ x.finish

variable (pp : SmoothWindows A)
  (x : TermPath X g t (fun _ => vac N) p q)

lemma lift_at (i) : (pp.lift x).atP i = (A i).up (x.atP i) := rfl

lemma lift_lo : (pp.lift x).lo = (A p).up x.lo := rfl

lemma lift_hi : (pp.lift x).hi = (A q).up x.hi := rfl

lemma zone_lift {V}
    (h : ∀ r, supportPush (A r).e.f (zone x) ≤ V) :
    zone (pp.lift x) ≤ V := by
  apply zone_le
  · apply back_push.mp
    refine (pp.path_push x.atP).trans ?_
    rw [← back_push]
    refine (path_zone x).trans ⟨fun z r => (back_push.mpr (h z.1)).1 r,
      fun z r => (back_push.mpr (h z.1)).2 r⟩
  · rw [lift_lo]
    exact ((A p).fullSupport_push _).trans ((supportPush_mono (low_le x)).trans (h p))
  · rw [lift_hi]
    exact ((A q).fullSupport_push _).trans ((supportPush_mono (high_le x)).trans (h q))

end SmoothWindows
end

namespace Window

abbrev lift {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}
    (A : Window N M) (x : TermPath X g t (fun _ => vac N) p q) :=
  (SmoothWindows.const A).lift x

lemma zone_lift {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}
    (A : Window N M) (x : TermPath X g t (fun _ => vac N) p q) :
    zone (A.lift x) ≤ supportPush A.e.f (zone x) :=
  (SmoothWindows.const A).zone_lift x fun _ => le_rfl

lemma step_le_transportStep (A : Window N M) (D : Transport W g)
    {d' : Portless (vac N)} (d : Portless s)
    (x : ClosedPath X g (fun _ => vac N) p q)
    {v : Arrow C (vac N)} (m : v ∈ transportStep D d' x) :
    A.step W d v ≤ transportStep D d (A.lift x) := by
  obtain ⟨b, k, rfl⟩ := (mem_transportStep_iff ..).mp m
  intro w hw
  obtain ⟨a, h, rfl⟩ := (A.mem_iff ..).mp hw
  have sep : Separated (fullSupport ((A.port d a h).fill b)) (zone (A.lift x)) := by
    rw [A.fullSupport_load]
    exact ((h.mono le_rfl (A.push_le (zone x))).sup_left
      ((A.separated_push k).mono (A.fullSupport_push _) le_rfl)).mono le_rfl (A.zone_lift x)
  refine (mem_transportStep_iff ..).mpr ⟨_, sep, ?_⟩
  rw [← D.transportId_fill]
  refine congrArg D.transportId (TermPath.ext (funext fun i => markedWire_ext ?_))
  rw [markedWire_under, A.markedWire_load, A.markedWire_up]
  have ha : ((TermPath.const (g := g) p q (A.port d a h)).atP i).placements () = A.e := rfl
  have hb : markedWire ((TermPath.const (g := g) p q (A.port d a h)).atP i) = markedWire a :=
    A.markedWire_port d a h
  change _ = markedWire (Context.fill ((TermPath.const p q (A.port d a h)).atP i)
    ((under d' b x k).atP i))
  rw [markedWire_fill, hb, ha, markedWire_under, MarkedWire.push_add]
  rw [lift, SmoothWindows.lift_at, A.markedWire_up, add_assoc]

end Window

lemma transportId_mem_transportStep (D : Transport W g) (d : Portless (vac M))
    (x : ClosedPath X g (fun _ => vac M) p q) :
    D.transportId x ∈ transportStep D d x := by
  have sep : Separated (fullSupport (empty X True M)) (zone x) := by
    rw [fullSupport_empty]; exact Separated.bot.symm
  refine (mem_transportStep_iff ..).mpr ⟨_, sep,
    congrArg D.transportId (TermPath.ext (funext fun i => markedWire_ext ?_))⟩
  rw [markedWire_under, markedWire_empty, zero_add]

lemma Window.step_transportId_le (A : Window N M) (D : Transport W g)
    (d : Portless s)
    (x : ClosedPath X g (fun _ => vac N) p q) :
    A.step W d (D.transportId x) ≤ transportStep D d (A.lift x) :=
  A.step_le_transportStep D d x (transportId_mem_transportStep D (.vacuum A.wide) x)

end Sweep

end

end OAI.Geometry.ExoticSphere
