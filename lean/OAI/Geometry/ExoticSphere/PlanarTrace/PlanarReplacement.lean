import OAI.Geometry.ExoticSphere.Disk.CouponCharts
import OAI.Geometry.ExoticSphere.Disk.MarkedMatchings
import OAI.Geometry.ExoticSphere.PlanarTrace.EndpointOrder

/-!
The connected bands give compatible colorings after ribbon expansion, even when a local replacement
changes the connectivity of strands or adds circles.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

variable {I : Type} {q : Ends} {w : BarrelFrame} {c : I → Inset}

abbrev StationCase (q : Ends) (c : I → Inset) (w : BarrelFrame) :=
  Disk.Barrel.Configuration (fun _ => doubleEnds) q c w

abbrev SlotColoring (H : StationCase q c w) :=
  H.Coloring (fun _ => Coloring.capCup)

abbrev slotEvaluation (H : StationCase q c w) :=
  plug H (fun _ => markedMatching .capCup)

abbrev endpointImage (c : I → Inset) (i : I) (e : Bool) (k : Fin 2) :=
  (c i).f (doubleBoundary.endpoint e k)

def switchBit (e : Bool) (p : Bool × Bool) := if e then p.2 else p.1

variable {H : StationCase q c w}

lemma endpointImage_read (p : SlotColoring H) (i e k) :
    p.color (endpointImage c i e k) = switchBit e (p.colors i) := by
  cases e
  · have h : List.ofFn (fun _ : Fin 2 => switchBit false (p.colors i)) =
        List.ofFn (fun k => p.color (endpointImage c i false k)) := p.west i
    exact congrFun (List.ofFn_injective h).symm k
  · have h : List.ofFn (fun _ : Fin 2 => switchBit true (p.colors i)) =
        List.ofFn (fun k => p.color (endpointImage c i true k)) := p.east i
    exact congrFun (List.ofFn_injective h).symm k

structure ConnectedBands (H : StationCase q c w)
    {A : Type} (post : I → Bool → A) (band : A → Fin 2 → Set Solid) : Prop where
  compact (a k) : IsCompact (band a k)
  connected (a k) : IsPreconnected (band a k)
  inside (a k) : band a k ⊆ H.support
  covers : ∀ x ∈ H.support, ∃ a k, x ∈ band a k
  sep {x a b k l} : x ∈ band a k → x ∈ band b l → a = b
  endpointImage_mem (i e k) : endpointImage c i e k ∈ band (post i e) k
  join (a) : (band a 0 ∩ band a 1).Nonempty ∨ ∃ i e, post i e = a

variable {A : Type} {post : I → Bool → A} {band : A → Fin 2 → Set Solid}

namespace ConnectedBands
variable (h : ConnectedBands H post band)
include h

private lemma meet (p : SlotColoring H) (a) :
    ∃ x ∈ band a 0, ∃ y ∈ band a 1, p.color x = p.color y := by
  rcases h.join a with ⟨x,b,c⟩|⟨i,e,rfl⟩
  · exact ⟨_, b, _, c, rfl⟩
  exact ⟨_, h.endpointImage_mem .., _,
      h.endpointImage_mem .., by rw [endpointImage_read, endpointImage_read]⟩

/-- Bands read one color. -/
def nameColor (p : SlotColoring H) (a : A) := p.color (h.meet p a).choose

lemma name_here (p : SlotColoring H) {a k x} (m : x ∈ band a k) :
    p.color x = h.nameColor p a := by
  have cc (k) {x y} :=
    (h.connected a k).constant (x := x) (y := y) (p.continuousOn.mono (h.inside a k))
  obtain ⟨b, y, d, e⟩ := (h.meet p a).choose_spec
  fin_cases k
  · exact cc 0 m b
  exact (cc 1 m d).trans e.symm

lemma name_endpointImage (p : SlotColoring H) (i e) :
    switchBit e (p.colors i) = h.nameColor p (post i e) :=
  (endpointImage_read _ _ _ 0).symm.trans (h.name_here p (h.endpointImage_mem ..))

lemma name_inj : Injective h.nameColor := by
  intro p q e
  apply Configuration.Coloring.ext
  · intro x m
    obtain ⟨_, _, k⟩ := h.covers x m
    rw [h.name_here p k, h.name_here q k, e]
  intro i
  have z (r) : switchBit r (p.colors i) = switchBit r (q.colors i) := by
    rw [h.name_endpointImage, h.name_endpointImage, e]
  exact Prod.ext (z false) (z true)

variable [Finite A]

lemma name_surj : Surjective h.nameColor := by
  classical
  intro f
  let g x := if m : x ∈ H.support then f (h.covers x m).choose else false
  have eq {a k x} (e : x ∈ band a k) : g x = f a := by
    have m := h.inside _ _ e
    obtain ⟨_, l⟩ := (h.covers x m).choose_spec
    exact (dite_eq_left m).trans (congrArg f (h.sep l e))
  have c : ContinuousOn g H.support := by
    intro x m
    have z : ∀ᶠ y in 𝓝 x, ∀ a k, y ∈ band a k → x ∈ band a k := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun k => ?_
      by_cases d : x ∈ band a k
      · exact Eventually.of_forall fun _ _ => d
      exact ((h.compact a k).isClosed.isOpen_compl.eventually_mem d).mono
        (fun _ n b => (n b).elim)
    have z' : (fun _ => g x) =ᶠ[𝓝[H.support] x] g := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [z] with y z i
      obtain ⟨_, _, k⟩ := h.covers y i
      exact (eq (z _ _ k)).trans (eq k).symm
    exact tendsto_const_nhds.congr' z'
  let p : SlotColoring H := {
    color := g
    continuousOn := c
    off := fun _ i => dite_eq_right i
    colors := fun i => (f (post i false), f (post i true))
    west := fun i =>
      congrArg List.ofFn (show (fun _ => f (post i false)) =
        (fun k => g (endpointImage _ i false k)) from funext fun k => (eq (h.endpointImage_mem i false k)).symm)
    east := fun i =>
      congrArg List.ofFn (show (fun _ => f (post i true)) =
        (fun k => g (endpointImage _ i true k)) from funext fun k => (eq (h.endpointImage_mem i true k)).symm)
  }
  exact ⟨p, funext fun a => eq (h.meet p a).choose_spec.1⟩

lemma same_core {J : Type} (b : Coloring J)
    (paint : b.color ≃ (A → Bool)) (marks : I ≃ J)
    (mark : ∀ i x, b.mark (marks i) x = paint x (post i false))
    (west : ∀ (x : b.color) (p : SlotColoring H), paint x = h.nameColor p →
      b.west x = List.ofFn (fun i => p.color (q.l.endpoint false i)))
    (east : ∀ (x : b.color) (p : SlotColoring H), paint x = h.nameColor p →
      b.east x = List.ofFn (fun i => p.color (q.r.endpoint true i))) :
    (slotEvaluation H).Same (markedMatching b) := by
  let e : (slotEvaluation H).marks ≃ J :=
    ⟨fun i => marks i.1, fun j => ⟨marks.symm j, ()⟩,
      fun ⟨i, ()⟩ => congrArg (fun x => (⟨x, ()⟩ : (slotEvaluation H).marks)) (marks.symm_apply_apply i),
      marks.apply_symm_apply⟩
  let f : SlotColoring H ≃ b.color :=
    (Equiv.ofBijective h.nameColor ⟨h.name_inj, h.name_surj⟩).trans paint.symm
  have k (p : SlotColoring H) : paint (f p) = h.nameColor p := paint.apply_symm_apply _
  refine ⟨e, ⟨⟨f, fun p => west _ _ (k p), fun p => east _ _ (k p), ?_⟩⟩⟩
  rintro ⟨i, ⟨⟩⟩ (p : SlotColoring H)
  exact (mark i (f p)).trans ((congrFun (k p) _).trans (h.name_endpointImage p i false).symm)

lemma same {J : Type} (b : Coloring J)
    (paint : b.color ≃ (A → Bool)) (marks : I ≃ J)
    (mark : ∀ i x, b.mark (marks i) x = paint x (post i false))
    (a : ∀ s, Fin (q.side s).n → A)
    (z : ∀ s j, ∃ k, q.endpoint s j ∈ band (a s j) k)
    (west : ∀ x, b.west x = List.ofFn (paint x ∘ a false))
    (east : ∀ x, b.east x = List.ofFn (paint x ∘ a true)) :
    (slotEvaluation H).Same (markedMatching b) := by
  have addr (s x p) (e : paint x = h.nameColor p) :
      List.ofFn (paint x ∘ a s) = List.ofFn (fun j => p.color (q.endpoint s j)) := by
    rw [e]; exact congrArg List.ofFn (funext fun j => (h.name_here p (z s j).choose_spec).symm)
  exact h.same_core b paint marks mark
    (fun x p e => (west x).trans (addr false x p e))
    (fun x p e => (east x).trans (addr true x p e))

end ConnectedBands
end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart

def slotParam : (j : CurveShape) → ℝ → j.dom.X
| .edge => fun t => (t + 2) / 4
| .loop => fun t => spin ((t + 3) / 4)

lemma slotParam_pos (j) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation j.dir
      (slotParam j) := by
  have h (r : ℝ) :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun t => (t + r) / 4) :=
    Manifold.Orientation.positive_real (by fun_prop) (by intro x; simp)
  cases j
  · exact h 2
  exact (h 3).comp spin_positive

lemma slotParam_inj (j) : InjOn (slotParam j) {t | |t| ≤ 1} := by
  intro x m y n h
  rw [mem_ofPred, abs_le] at m n
  cases j
  · change (x+2)/4 = (y+2)/4 at h
    linarith
  have z : (x+3)/4 = (y+3)/4 :=
    spin_bij.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  linarith

lemma slotParam_inside (j) {x} (h : |x| ≤ 1) : slotParam j x ∈ j.span \ j.ends := by
  rw [abs_le] at h
  cases j
  · change (x+2)/4 ∈ seg \ ({0, 1} : Set ℝ)
    simp [seg]
    grind
  exact ⟨trivial, not_false⟩

def parameterRegion : (j : CurveShape) → Bool → Set j.dom.X
| .edge, false => Icc 0 (1/4)
| .edge, true => Icc (3/4) 1
| .loop, _ => spin '' Icc 0 (1/2)

lemma parameterRegion_compact (j e) : IsCompact (parameterRegion j e) := by
  cases j
  · cases e <;> exact isCompact_Icc
  exact isCompact_Icc.image (continuous_iff_continuousAt.mpr fun x => (spin_here x).continuous)

lemma parameterRegion_connected (j e) : IsPreconnected (parameterRegion j e) := by
  cases j
  · cases e <;> exact isPreconnected_Icc
  exact isPreconnected_Icc.image spin (fun x _ => (spin_here x).continuous.continuousWithinAt)

lemma parameterRegion_span (j e) : parameterRegion j e ⊆ j.span := by
  cases j
  · cases e <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  exact subset_univ _

lemma spin01 : spin 0 = spin 1 := by
  simpa using (spin_period 0).symm

lemma slotParam_parameterRegion (j e) : slotParam j (sign e) ∈ parameterRegion j e := by
  cases j
  · cases e <;> norm_num [slotParam, parameterRegion, sign]
  cases e
  · exact ⟨((-1)+3)/4, by norm_num, rfl⟩
  exact ⟨0, by norm_num, spin01.trans (congrArg spin (by norm_num [sign]))⟩

lemma endpointParam_parameterRegion {j : CurveShape} (h : j = .edge) (e) :
    endpointParam j e ∈ parameterRegion j e := by
  subst j
  cases e <;> norm_num [endpointParam, endParam, parameterRegion]

variable {j : CurveShape} {e : Bool}

lemma parameterRegion_edge {e'} {t} (edge : j = .edge)
    (m : t ∈ parameterRegion j e) (n : t ∈ parameterRegion j e') : e = e' := by
  subst j
  change ℝ at t
  cases e <;> cases e' <;> try rfl
  all_goals simp [parameterRegion] at m n; linarith

lemma parameterRegion_past {x} (m : |x| < 1) : slotParam j x ∉ parameterRegion j e := by
  rw [abs_lt] at m
  cases j
  · cases e <;> simp [slotParam, parameterRegion] <;> intros <;> linarith
  rintro ⟨t, ⟨l, r⟩, k⟩
  have b : (x+3)/4 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rcases l.eq_or_lt with rfl|l
  · have := spin_bij.injOn (right_mem_Ioc.mpr zero_lt_one) b (spin01.symm.trans k)
    linarith
  have := spin_bij.injOn ⟨l, by linarith⟩ b k
  linarith

lemma parameterRegion_split {t} (h : t ∈ j.span) :
    (∃ e, t ∈ parameterRegion j e) ∨ ∃ x, |x| < 1 ∧ slotParam j x = t := by
  cases j
  · change ℝ at t
    change _ ∨ ∃ x, _ ∧ (x+2)/4 = t
    rcases le_or_gt t (1/4) with k | k
    · exact Or.inl ⟨false, h.1, k⟩
    rcases le_or_gt (3/4) t with l | l
    · exact Or.inl ⟨true, l, h.2⟩
    exact Or.inr ⟨4*t-2, by rw [abs_lt]; constructor <;> linarith, by ring⟩
  obtain ⟨x, ⟨l, r⟩, rfl⟩ := spin_bij.surjOn h
  rcases r.eq_or_lt with rfl|r
  · exact Or.inl ⟨false, 0, by norm_num, spin01⟩
  rcases le_or_gt x (1/2) with k | k
  · exact Or.inl ⟨false, x, ⟨l.le, k⟩, rfl⟩
  exact Or.inr ⟨4*x-3,by rw [abs_lt]; constructor <;> linarith,
    congrArg spin (by ring)⟩

def slotCoords (j) (r : ℝ) (x : Solid) :=
  (slotParam j (axisCoord x), r • radial x)

lemma preservesOrientation_slotCoords (j) {r : ℝ} (p : 0 < r) :
    Manifold.Orientation.PreservesOrientation spaceOrientation (tubular j.dir)
      (slotCoords j r) := by
  have eq : slotCoords j r =
      Prod.map (slotParam j) id ∘ (axialCoordinates ∘ rescaling 0 1 r) := by
    funext x
    refine Prod.ext ?_ (rescaling_radial _).symm
    simp [axialCoordinates, rescaling, axisCoord, slotCoords]
  rw [eq]
  exact ((rescaling_pos one_pos p).comp axisCoordRadial_pos).comp
    ((slotParam_pos j).leftProd (Manifold.Orientation.PreservesOrientation.identity (Manifold.Collars.euclidean 2).orientation))

lemma injOn_slotCoords (j) {r : ℝ} (p : 0 < r) :
    InjOn (slotCoords j r) barrel := by
  intro x m y n h
  exact axisCoordRadial_injective (Prod.ext (slotParam_inj j m.1 n.1 (congrArg Prod.fst h))
    (smul_right_injective _ p.ne' (congrArg Prod.snd h)))

variable {w : BarrelFrame} {S : TubularCover w}

lemma slotCoords_mem_domain {i x} (m : x ∈ barrel) (r : ℝ) :
    slotCoords (S.shape i) r x ∈ S.domain i r :=
  ⟨(slotParam_inside _ m.1).1, x, m, rfl⟩

namespace Expansion
variable {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}
  (h : Expansion S c m g K r)

def inset (i : S.ι) : Inset where
  f := S.tubularChart i ∘ slotCoords (S.shape i) r
  pos x m := ((preservesOrientation_slotCoords _ h.pos).pointwise x).comp (h.tubularChartAt i _ (slotCoords_mem_domain m _)).pos
  inj := (h.inj i).comp (injOn_slotCoords _ h.pos) (fun _ m => slotCoords_mem_domain m _)

lemma inset_in (i) : (h.inset i).area ⊆ bore := by
  rintro _ ⟨x, m, rfl⟩
  exact (h.tubularChartAt i _ (slotCoords_mem_domain m _)).core.mpr (slotParam_inside _ m.1)

lemma inset_horizontalLane (i t k) :
    (h.inset i).f (horizontalLane t k) = S.lane r i k (slotParam (S.shape i) t) :=
  rfl

lemma inset_height (i x) :
    ((h.inset i).f x).2 = r * x.2 :=
  ((S.tubular i).height ..).trans (by simp [radial, zip2_fst])

lemma radial_rise (x t) : radial (translateHeight x t) = radial x + t • firstUnit := by
  simp [translateHeight, radial, firstUnit, ← map_smul, ← map_add]

lemma inset_vertical (i x) (m : x ∈ barrel) :
    derivAt ambientSpace ambientSpace (h.inset i).f x Diagram.vertical = r • Diagram.vertical := by
  refine vertical_d_translateHeight ((h.inset i).regular m).smoothAt
    (Eventually.of_forall fun t => ?_)
  change S.tubularChart i (slotParam (S.shape i) (axisCoord x), r • radial (translateHeight x t)) =
    _
  rw [radial_rise, smul_add, smul_smul, (S.tubular i).up]
  rfl

def slot (i : S.ι) :=
  c.nest (h.inset i) ((h.inset_in i).trans bore_subset)

lemma terminal : CompletePresentation m h.slot (parallelFrame m g K r) := by
  refine SeparatedCharts.completePresentation ⟨h.toRegularRadius, ?_, ?_⟩ (h.toFramedChart.hits ?_)
  · intro i j n
    apply disjoint_left.mpr
    rintro _ ⟨x, m, rfl⟩ ⟨y, k, e⟩
    have u := c.inj (bore_subset (h.inset_in i ⟨_, m, rfl⟩))
      (bore_subset (h.inset_in j ⟨_, k, rfl⟩)) e.symm
    exact n (h.separates (slotCoords_mem_domain m _) (slotCoords_mem_domain k _) u)
  · intro i
    constructor
    · rintro _ ⟨x, m, rfl⟩
      exact (h.tubularChartAt i _ (slotCoords_mem_domain m _)).inside
    · exact eventually_nhdsSet_iff_forall.mpr fun x m =>
        (h.tubularChartAt i _ (slotCoords_mem_domain m _)).reads.comp_tendsto
          (LocalDiffeoAt.continuous ((preservesOrientation_slotCoords _ h.pos).regular x))
  intro i
  have a := (slotParam_inside (S.shape i) (bore_subset bore_zero).1).1
  refine ⟨_, a, ?_⟩
  change c.f (S.core i _) = c.f (S.tubularChart i (slotParam _ _, r • radial 0))
  rw [radial_zero, smul_zero, (S.tubular i).at_zero a]

lemma mem_exterior_of_mem_parameterRegion {i t} (a : t ∈ parameterRegion (S.shape i) e) (k) :
    S.lane r i k t ∈ exterior h.inset := by
  apply exterior_iff.mpr
  rintro j ⟨x, m, p⟩
  have l : (t, r • offset k) ∈ S.domain i r :=
    ⟨parameterRegion_span _ _ a, normalDisk_offset ..⟩
  have b : slotCoords (S.shape j) r x ∈ S.domain j r :=
    slotCoords_mem_domain (bore_subset m) _
  obtain rfl := h.separates b l p
  have z := congrArg Prod.fst (h.inj _ b l p)
  change slotParam _ _ = t at z
  rw [← z] at a
  exact parameterRegion_past m.1 a

lemma exists_parameterRegion_of_mem_exterior {x} (n : x ∈ trimmedSupport (c.read (parallelFrame m g K r)))
    (s : x ∈ exterior h.inset) :
    ∃ i k e, ∃ t ∈ parameterRegion (S.shape i) e, S.lane r i k t = x := by
  obtain ⟨i, k, t, a, rfl⟩ := h.traces n
  rcases parameterRegion_split a with ⟨e,n⟩ | ⟨u,nu,rfl⟩
  · exact ⟨i, k, e, t, n, rfl⟩
  exact (exterior_iff.mp s i ⟨_, horizontalLane_bore.mpr nu, h.inset_horizontalLane i u k⟩).elim

end Expansion
end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

attribute [local instance] endpointsFin TubularCover.finite

variable {r : ℝ}

namespace Endpoints

abbrev Inlet (B : Endpoints) := {b : B.points // B.outgoing b = false}

def BoundaryOrder.boundaryColoring {B : Endpoints} (L : B.BoundaryOrder r) : Coloring B.Inlet where
  color := B.points → Bool
  west f := List.ofFn (fun j => f (L.indexEquiv false j).1.1)
  east f := List.ofFn (fun j => f (L.indexEquiv true j).1.1)
  mark i f := f i

end Endpoints

variable {w : BarrelFrame}

lemma shape_alt (j : CurveShape) : j = .edge ∨ j = .loop := by cases j <;> simp

namespace TubularCover

variable (S : TubularCover w)

abbrev ComponentLabel := S.endpoints.points ⊕ S.Loop

def label (i : S.ι) (e : Bool) : S.ComponentLabel :=
  if h : S.shape i = .edge then .inl (S.endpointEquiv (⟨i, h⟩, e))
  else .inr ⟨i, (shape_alt _).resolve_left h⟩

lemma label_edge (i : S.Edge) (e) :
    S.label i e = .inl (S.endpointEquiv (i, e)) :=
  dite_eq_left i.2

lemma label_loop (i : S.Loop) (e) : S.label i e = .inr i :=
  dite_eq_right (by rw [i.2]; decide)

lemma label_all (a : S.ComponentLabel) : ∃ i e, S.label i e = a := by
  rcases a with b | i
  · obtain ⟨⟨i, e⟩, rfl⟩ := S.endpointEquiv.surjective b
    exact ⟨_, _, S.label_edge i e⟩
  exact ⟨_, _, S.label_loop i false⟩

def endpointIndex (r : ℝ) : S.ComponentLabel → Fin 2 → Set Solid
| .inl b,k =>
  let u := S.endpointEquiv.symm b
  S.lane r u.1 k '' parameterRegion (S.shape u.1) u.2
| .inr i,k => S.lane r i k '' parameterRegion (S.shape i) false

lemma endpointIndex_label (i e k) :
    S.endpointIndex r (S.label i e) k = S.lane r i k '' parameterRegion (S.shape i) e := by
  rcases shape_alt (S.shape i) with h|h
  · rw [S.label_edge ⟨i, h⟩, endpointIndex, Equiv.symm_apply_apply]
  · have z (j : CurveShape) (hj : j = .loop) : parameterRegion j false = parameterRegion j e := by subst j; rfl
    rw [S.label_loop ⟨i, h⟩, endpointIndex, z _ h]

lemma label_consistent {i e d t}
    (m : t ∈ parameterRegion (S.shape i) e) (n : t ∈ parameterRegion (S.shape i) d) :
    S.label i e = S.label i d := by
  rcases shape_alt (S.shape i) with h|h
  · rw [parameterRegion_edge h m n]
  exact (S.label_loop ⟨i, h⟩ e).trans (S.label_loop ⟨i, h⟩ d).symm

lemma marks :
    ∃ u : S.ι ≃ (S.endpoints.Inlet ⊕ S.Loop),
      ∀ i, Sum.map Subtype.val id (u i) = S.label i false := by
  let A : S.endpoints.Inlet ⊕ S.Loop → S.ComponentLabel := Sum.map Subtype.val id
  have j : Injective A := by
    rintro (i|i) (k|k) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have p (i) : ∃ x, A x = S.label i false := by
    rcases shape_alt (S.shape i) with h|h
    · exact ⟨.inl ⟨_, S.stop_flag ⟨i, h⟩ false⟩, (S.label_edge _ _).symm⟩
    exact ⟨.inr ⟨i, h⟩, (S.label_loop _ _).symm⟩
  let decode : S.ComponentLabel → S.ι :=
    Sum.elim (fun b => (S.endpointEquiv.symm b).1.val) Subtype.val
  have d (i e) : decode (S.label i e) = i := by
    unfold label
    split <;> simp [decode]
  choose u hu using p
  refine ⟨Equiv.ofBijective u ⟨?_, ?_⟩, hu⟩
  · intro i k e
    rw [← d i false, ← d k false, ← hu, ← hu, e]
  rintro (⟨b,m⟩ | i)
  · obtain ⟨⟨i, e⟩, rfl⟩ := S.endpointEquiv.surjective b
    rw [S.stop_flag] at m
    subst e
    exact ⟨i, j ((hu i).trans (S.label_edge _ _))⟩
  exact ⟨i, j ((hu i).trans (S.label_loop _ _))⟩

end TubularCover

variable {S : TubularCover w} {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o}
  {m : ColoredLink M} {g : M.X → Skein.Euclidean 2} {K : Set M.X}

namespace Expansion
variable (ex : Expansion S c m g K r) {L : S.endpoints.BoundaryOrder r}

lemma connectedBands
    (H : StationCase L.port ex.inset (c.read (parallelFrame m g K r))) :
    ConnectedBands H S.label (S.endpointIndex r) := by
  constructor
  · intro a k
    obtain ⟨i, e, rfl⟩ := S.label_all a
    rw [S.endpointIndex_label]
    exact (parameterRegion_compact ..).image_of_continuousOn
      ((ex.lane_cont _ _).mono (parameterRegion_span ..))
  · intro a k
    obtain ⟨i, e, rfl⟩ := S.label_all a
    rw [S.endpointIndex_label]
    exact (parameterRegion_connected _ _).image _ ((ex.lane_cont _ _).mono
        (parameterRegion_span ..))
  · intro a k
    obtain ⟨i, e, rfl⟩ := S.label_all a
    rw [S.endpointIndex_label]
    rintro _ ⟨t, u, rfl⟩
    exact ⟨ex.lane_mem k (parameterRegion_span _ _ u), ex.mem_exterior_of_mem_parameterRegion u k⟩
  · intro x n
    obtain ⟨i, k, e, t, a, rfl⟩ := ex.exists_parameterRegion_of_mem_exterior n.1 n.2
    exact ⟨S.label i e, k, by rw [S.endpointIndex_label]; exact ⟨t, a, rfl⟩⟩
  · intro x a b k l
    obtain ⟨i, e, rfl⟩ := S.label_all a
    obtain ⟨j, d, rfl⟩ := S.label_all b
    rw [S.endpointIndex_label, S.endpointIndex_label]
    rintro ⟨t, n, rfl⟩ ⟨v, u, h⟩
    have ht : (t, r • offset k) ∈ S.domain i r := ⟨parameterRegion_span _ _ n, normalDisk_offset ..⟩
    have hv : (v, r • offset l) ∈ S.domain j r := ⟨parameterRegion_span _ _ u, normalDisk_offset ..⟩
    obtain rfl := ex.separates hv ht h
    obtain rfl : v = t := congrArg Prod.fst (ex.inj _ hv ht h)
    exact S.label_consistent n u
  · intro i e k
    rw [S.endpointIndex_label]
    exact ⟨_, slotParam_parameterRegion _ _, (ex.inset_horizontalLane i
          (PlanarTrace.sign e) k).symm⟩
  exact fun a => Or.inr (S.label_all a)

lemma compatible_slotEvaluation (pun : S.HasEndpointFormula r)
    (H : StationCase L.port ex.inset (c.read (parallelFrame m g K r))) :
    EquivalentMatching (slotEvaluation H) (markedMatching L.boundaryColoring) := by
  let b := addBubbles L.boundaryColoring S.Loop
  let paint : b.color ≃ (S.ComponentLabel → Bool) :=
    ⟨fun x => Sum.elim x.1 x.2, fun f => (f ∘ Sum.inl, f ∘ Sum.inr),
      fun _ => rfl, fun _ => funext (fun | .inl _ => rfl | .inr _ => rfl)⟩
  have mk (a : S.endpoints.Inlet ⊕ S.Loop) (x) :
      b.mark a x = paint x (Sum.map Subtype.val id a) := by cases a <;> rfl
  obtain ⟨marks, h⟩ := S.marks
  refine .trans (.same ((ex.connectedBands H).same b paint marks
    (fun i x => (mk _ _).trans (congrArg _ (h i)))
    (fun s j => .inl (L.indexEquiv s j).1.1) ?_
    (fun _ => rfl) (fun _ => rfl))) (EquivalentMatching.addBubbles ..).symm
  intro s j
  refine ⟨(L.indexEquiv s j).2, ?_⟩
  obtain ⟨⟨i, e⟩, h⟩ := S.endpointEquiv.surjective (L.indexEquiv s j).1.1
  rw [← h, ← S.label_edge, S.endpointIndex_label]
  exact ⟨_, endpointParam_parameterRegion i.2 e, L.endpoint_formula pun s j i e h.symm⟩

lemma inset_clear (i) : (ex.inset i).Planar := by
  intro x m h
  exact ⟨(ex.inset_height i x).trans (by rw [h, mul_zero]),
    r, ex.pos, ex.inset_vertical i x m⟩

include ex in
lemma evaluates [T2Space M.X] (pun : S.HasEndpointFormula r)
    (hem : c.boundaryGerm L.port (parallelFrame m g K r)) :
    Presentation m (singleSlot (parallelFrame m g K r) c L.port (markedMatching L.boundaryColoring))
      0 := by
  have H : StationCase L.port ex.inset (c.read (parallelFrame m g K r)) :=
    case_group ex.terminal.tidy ex.terminal.realizesFrame hem ex.inset_in (fun _ => .rfl)
  have a : H.Planar :=
    ⟨ex.inset_clear, fun x m => ex.flat x m.1.1 m.1.2⟩
  have d : H.Vertical :=
    fun x m => ex.verticalFraming x m.1.1 m.1.2
  refine (Presentation.ofCompletePresentation ex.terminal).regrade_of_equiv ?_
  exact ChangePresentation.replacement H (fun _ _ _ => rfl)
    (.planar a d) (ex.compatible_slotEvaluation pun H)

end Expansion

variable [T2Space M.X]

lemma FramedChart.evaluates (h : FramedChart S c m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : S.endpoints.BoundaryOrder r,
      Presentation m (singleSlot (parallelFrame m g K r) c L.port
          (markedMatching L.boundaryColoring)) 0 := by
  filter_upwards [h.boundaryOrder_boundaryMatching, h.expand, S.hasEndpointFormula]
    with r hem ex pun L using ex.evaluates pun (hem L)

variable {n : ColoredLink M} {g' : M.X → Skein.Euclidean 2} {L : Set M.X}

lemma LocalReplacement.planar {w' : BarrelFrame} {T : TubularCover w'}
    (p : LocalReplacement c m n g g' K L)
    (e : S.endpoints = T.endpoints)
    (h : FramedChart S c m g K)
    (k : FramedChart T c n g' L) : RelatedWrithe o m n := by
  have h' := h.evaluates
  have k' := k.evaluates
  rw [e] at h'
  obtain ⟨r, ⟨lip⟩, l, a, u⟩ :=
    ((T.endpoints.small_boundaryOrder).and (h'.and (k'.and p.agree))).exists
  have d := GradedRelation.meet (l lip) (a lip) (mirror_singleSlot u (.refl _))
  exact ⟨0, WritheRelation.replaceInChart c p.out h.evaluation_zero k.evaluation_zero, d⟩

variable [SecondCountableTopology M.X]

theorem planar {p : CubeEmbedding o} {l r : Set ℝ} (z : LocalSwitch p m n)
    (lf : l.Finite) (rf : r.Finite) (lb : l ⊆ sides.op) (rb : r ⊆ sides.op)
    (h : PlanarRedSupport p m l r) (k : PlanarRedSupport p n l r)
    (b : m.blue = 0) (a : CoversRed p m) (d : CoversRed p n) :
    EquivalentFrame o m n := by
  obtain ⟨S⟩ := redFrame_tubularCover h lf rf lb rb
  obtain ⟨T⟩ := redFrame_tubularCover k lf rf lb rb
  have e := catch_red z (redFrame_catch h) (redFrame_catch k)
  obtain ⟨m', n', _, _, _, _, patch, r₁, r₂, h₁, h₂⟩ :=
    planar_localReplacement S T e b (z.blue_eq.symm.trans b) (redFrame_meetsChart h a) (redFrame_meetsChart k d)
  exact .retouch z.blue_eq (h₁.red.trans h₂.red.symm)
    (by rw [b, h₁.red]; exact orientation_id _) r₁ r₂
    (.relatedWrithe (patch.planar (endpoints_match S T (congr_read e)) h₁ h₂))

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
