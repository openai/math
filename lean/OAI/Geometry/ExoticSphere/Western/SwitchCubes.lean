import OAI.Geometry.ExoticSphere.Western.PageBounds
import OAI.Geometry.ExoticSphere.Western.UpperSwitch
import OAI.Geometry.Skein.ResolutionCube

/-!
Two cubes of skein resolutions compare the two-intersection links through a common braid.
-/

/-! ## Algebra of the pass knot -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.ThroughLinks

open _root_.OAI.Geometry.ExoticSphere.Western.ThroughLinks.Cap Cap.PageBounds Decomposition Skein.EnhancedSewing AnnularWords Pages
open Western.Cap (perfectCategory center)
open Skein.ResolutionCube

variable {h : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2}

abbrev evaluations (b : WritheResolutions h R) (p : Picture W) :
    GradedFamily (perfectCategory h R W) :=
  WritheClosure ((b W).realizations p)

abbrev SwitchPair := Fin 2 → Fin 3

def exits (cap thru : Fin 3) : Fin 3 → SwitchPair :=
  ![![cap, thru], ![thru, cap], ![cap, cap]]

private lemma pos_leaf (p : SwitchPair) (h : ∀ i, p i ≠ 1) (other : ∃ i, p i = 2) :
    ∃ j, p = exits 2 0 j := by
  revert p; decide

private lemma neg_leaf (p : SwitchPair) (h : ∀ i, p i ≠ 1) (other : ∃ i, p i = 0) :
    ∃ j, p = exits 0 2 j := by
  revert p; decide

variable {C : Cap.PageBounds W s} {b : WritheResolutions h R} {i : s.Label}

structure NormalizedThroughLoop (C : Cap.PageBounds W s) (b : WritheResolutions h R) (i : s.Label)
    (L : GradedFamily (perfectCategory h R W)) :
    Prop where
  writhe_eq_zero : (b W).writhe (C.loop i).tangle = 0
  evaluation_eq : L = evaluations b (C.loop i).tangle

structure SwitchCubes (C : Cap.PageBounds W s) (b : WritheResolutions h R) (i : s.Label) where
  pos : SwitchPair → GradedFamily (perfectCategory h R W)
  neg : SwitchPair → GradedFamily (perfectCategory h R W)
  low : Fin 3 → Picture W
  high : Fin 3 → Picture W
  pos_cube : Cube pos
  neg_cube : Cube neg
  braid : pos 1 = neg 1
  pos_through : NormalizedThroughLoop C b i (pos 0)
  neg_through : NormalizedThroughLoop C b i (neg 2)
  pos_exits j : pos (exits 2 0 j) = evaluations b (low j)
  neg_exits j : neg (exits 0 2 j) = evaluations b (high j)

theorem NormalizedThroughLoop.mem_evaluation {L} (e : NormalizedThroughLoop C b i L) (n : ℤ) :
    L (2*n) (center n (C.page i)) := by
  rw [e.evaluation_eq]
  have u := writheClosure_tangle (b W) (C.loop i)
  rw [e.writhe_eq_zero, neg_zero] at u
  exact u.shift ((WritheCorrection.perfectHull h R W).perfect.shift.some.iso (writheShift n) _)

lemma NormalizedThroughLoop.pull {L} (e : NormalizedThroughLoop C b i L) {n : ℤ} {x}
    (u : L (2*n) x) :
    ∃ y, Cap.SupportDominated y (C.page i) ∧ (perfectCategory h R W).Isomorphic x (center n y) := by
  rw [e.evaluation_eq] at u
  let v := (WritheCorrection.perfectHull h R W).perfect.shift.some
  have t :
      WritheClosure ((b W).realizations (C.loop i).tangle) (-((b W).writhe (C.loop i).tangle))
        (center (-n) x) :=
    WritheClosure.shift u (v.iso (writheShift (-n)) x) (by rw [e.writhe_eq_zero]; omega)

  obtain ⟨d, w, k⟩ := iso_tangle (b W) C.noHalves (C.loop i) t
  refine ⟨center (-n) x, ?_, ?_⟩
  · intro p hp
    rw [← hp.isomorphic k]
    exact (hp.phase _ _ w).subset
  · have g := (v.iso (writheShift (-n)) x).trans (v.iso (writheShift n) _)
    rw [writheShift_neg, add_neg_cancel] at g
    exact ⟨g.iso⟩

lemma resolutionSet_eval (b : WritheResolutions h R) (l : Fin 3 → Picture W) (j : Fin 3) (k : ℤ) :
    evaluations b (l j) k ⊆ (GeneratedTriple b l : Set (perfectCategory h R W)) := by
  intro x h
  obtain ⟨a, m, n, _, ⟨c⟩⟩ := WritheClosure.elim h
  exact .cell a.obj (writheShift n) ⟨⟨j, a.writhe, m⟩, add_neg_cancel _⟩ x c

theorem SwitchCubes.switch_bound (t : SwitchCubes C b i) :
    C.ComparisonOfTriples i i 1 1 (GeneratedTriple b t.low) (GeneratedTriple b t.high) := by
  have d := (WritheCorrection.perfectHull h R W).perfect
  have add (l : Fin 3 → Picture W) : ExtensionClosed (GeneratedTriple b l) :=
    fun u => .ext u

  have p := t.pos_cube.coneIn (k := 0) d (add t.low) (by
    intro p f w
    obtain ⟨j, rfl⟩ := pos_leaf p f w
    rw [shiftedFiber, t.pos_exits]
    exact resolutionSet_eval b t.low j _)
  have q := t.neg_cube.fiberIn (k := 0) d (add t.high) (by
    intro p f w
    obtain ⟨j, rfl⟩ := neg_leaf p f w
    rw [shiftedFiber, t.neg_exits]
    exact resolutionSet_eval b t.high j _)
  obtain ⟨m, hm, x, hx, s⟩ := p.forward (by
    rw [show (0 : ℤ) + Fintype.card (Fin 2) = 2 * 1 by simp]
    exact t.pos_through.mem_evaluation 1)
  rw [t.braid] at hm
  obtain ⟨z, hz, y, hy, r⟩ := q.forward hm
  rw [show (0 : ℤ) - Fintype.card (Fin 2) = 2 * (-1) by simp] at hz
  obtain ⟨u, w, k⟩ := t.neg_through.pull hz
  exact ⟨C.page i, m, x, u, m, y, s, r.isomorphic (.refl ..) (.refl ..) k, fun _ _ => subset_rfl,
    fun _ _ => subset_rfl, w, hx, hy⟩

def SwitchCubes.twoIntersectionSystem (t : SwitchCubes C b i) : C.BaseComparison b i :=
  ⟨t.low, t.high, t.switch_bound⟩

end Western.ThroughLinks

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Western.ThroughLinks.Cap Cap.PageBounds Decomposition Skein.EnhancedSewing AnnularWords Pages Skein.ResolutionCube
open Western.Cap (perfectCategory center)
open Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Diagram

structure LinkEvaluation {h : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
    (W : Manifold.Collars.CollaredPiece 2) (b : WritheResolutions h R) where
  evaluate : Skein.FramedCurve.Ribbon W.inside.toOpenManifold → GradedFamily (perfectCategory h R W)
  linkRepresentative : ∀ L, ∃ p, evaluate L = evaluations b p ∧ L.CompatibleFrame p.w
  move : ∀ {L L'}, L.Isotopic L' → evaluate L = evaluate L'
  cross : ∀ L : Fin 3 → Skein.FramedCurve.Ribbon W.inside.toOpenManifold,
    RealizesTriple W.inside.orientation (fun i => (L i).s) (fun i => (L i).v) →
      CrossingTriangle (evaluate (L 0)) (evaluate (L 1)) (evaluate (L 2))

variable {h : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
  {W : Manifold.Collars.CollaredPiece 2}
  {b : WritheResolutions h R}

def NonnegativeOn (r : LinkEvaluation W b) (C : Cap.PageBounds W s)
    (P : Skein.FramedCurve.Ribbon W.inside.toOpenManifold → Prop) :=
  ∀ L, P L → ∀ k x, r.evaluate L k x → C.GeneratedAbove b 0 x

def SecondaryCrossing (c : Bool) (s : Set NodeCoordinates) :=
  SeparatedHighStrands c s ∧ ∃ t : Fin 3 → Set NodeCoordinates, t 1 = s ∧
    ThroughLinks.SkeinTriple (upperFraming c) t ∧ HighResolutionView c (t 0) ∧
      HighResolutionView c (t 2)

structure SwitchDiagrams (c : Bool) where
  pos : SwitchPair → Set NodeCoordinates
  neg : SwitchPair → Set NodeCoordinates
  pos_through : pos 0 = verticalStrands c
  neg_through : neg 2 = verticalStrands c
  pos_stroke : ∀ p j, ThroughLinks.SkeinTriple (collarFraming c) (pos ∘ update p j)
  neg_stroke : ∀ p j, ThroughLinks.SkeinTriple (collarFraming c) (neg ∘ update p j)
  braid : ∃ r : Shear, r.map 1 '' pos 1 = neg 1
  lowResolution : ∀ j, LowResolutionView c (pos (exits 2 0 j))
  initialSwitch : InitialSwitchView c (neg (exits 0 2 0))
  highResolution : ∀ j, j ≠ 0 → SecondaryCrossing c (neg (exits 0 2 j))

variable {C : Cap.PageBounds W s} {c : Bool} {r : LinkEvaluation W b}
  {g : ThroughLink c W.inside}

lemma bound_of_evaluation {p : Picture W}
    (h : ∀ k x, evaluations b p k x → C.GeneratedAbove b 0 x) : C.DegreeBound b p := by
  rintro x ⟨w, m⟩
  exact h (-w) x (WritheClosure.self m)

lemma nonnegativeBound_highResolution (H : NonnegativeOn r C g.HighResolution) {t}
    (e : SecondaryCrossing c t)
    (d : g.Admissible (collarFraming c) t) (k x) (hx : r.evaluate d.framedLink k x) :
    C.GeneratedAbove b 0 x := by
  obtain ⟨h, a, rfl, f, v₀, v₂⟩ := e
  obtain ⟨d', m⟩ := g.lift_frame h d
  have ds := g.admissible f d'
  have K := r.cross _ (ThroughLink.Admissible.stroke f ds)
  rw [r.move m] at hx
  obtain ⟨y, z, hy, hz, p⟩ := (K k).middle hx
  exact .ext p (H _ (v₀.highResolution (ds 0)) _ _ hy) (H _ (v₂.highResolution (ds 2)) _ _ hz)

lemma evaluation_cube (r : LinkEvaluation W b) {f : SwitchPair → Set NodeCoordinates}
    (stroke : ∀ p j, ThroughLinks.SkeinTriple (collarFraming c) (f ∘ update p j))
    (d : ∀ p, g.Admissible (collarFraming c) (f p)) :
    Cube (fun p => r.evaluate (d p).framedLink) := by
  intro p j
  exact r.cross _ (ThroughLink.Admissible.stroke (stroke p j) (fun i => d (update p j i)))

def LinkEvaluation.representative (r : LinkEvaluation W b) (L : Skein.FramedCurve.Ribbon W.inside.toOpenManifold) :
    Picture W :=
  (r.linkRepresentative L).choose

lemma LinkEvaluation.evaluate_representative (r : LinkEvaluation W b)
    (L : Skein.FramedCurve.Ribbon W.inside.toOpenManifold) :
    r.evaluate L = evaluations b (r.representative L) :=
  (r.linkRepresentative L).choose_spec.1

lemma bound_snapshot {L : Skein.FramedCurve.Ribbon W.inside.toOpenManifold}
    (h : ∀ k x, r.evaluate L k x → C.GeneratedAbove b 0 x) : C.DegreeBound b (r.representative L) :=
  bound_of_evaluation ((r.evaluate_representative L) ▸ h)

namespace SwitchDiagrams
variable (f : SwitchDiagrams c)

lemma positive_admissible {M : Manifold.Collars.OrientedManifold 3} (g : ThroughLink c M)
    (p : SwitchPair) :
    g.Admissible (collarFraming c) (f.pos p) :=
  g.admissible_cube f.pos_stroke (base := 0) (f.pos_through.symm ▸ g.admissible_verticalStrands) p

lemma negative_admissible {M : Manifold.Collars.OrientedManifold 3} (g : ThroughLink c M)
    (p : SwitchPair) :
    g.Admissible (collarFraming c) (f.neg p) :=
  g.admissible_cube f.neg_stroke (base := 2) (f.neg_through.symm ▸ g.admissible_verticalStrands) p

def switchCubes {i : s.Label} (h : NormalizedThroughLoop C b i (r.evaluate g.link)) :
    SwitchCubes C b i where
  pos p := r.evaluate (f.positive_admissible g p).framedLink
  neg p := r.evaluate (f.negative_admissible g p).framedLink
  low j := r.representative (f.positive_admissible g (exits 2 0 j)).framedLink
  high j := r.representative (f.negative_admissible g (exits 0 2 j)).framedLink
  pos_cube := evaluation_cube r f.pos_stroke (f.positive_admissible g)
  neg_cube := evaluation_cube r f.neg_stroke (f.negative_admissible g)
  braid := by
    obtain ⟨shear, eq⟩ := f.braid
    exact r.move (shear.move g eq _ _)
  pos_through := ((f.positive_admissible g 0).framedLink_verticalStrands f.pos_through).symm ▸ h
  neg_through := ((f.negative_admissible g 2).framedLink_verticalStrands f.neg_through).symm ▸ h
  pos_exits _ := r.evaluate_representative _
  neg_exits _ := r.evaluate_representative _

end SwitchDiagrams

structure ThroughLinkModels (r : LinkEvaluation W b) (C : Cap.PageBounds W s) (c : Bool) where
  model (i : s.Label) : C.num i = 1 → ThroughLink c W.inside
  data : ∀ i e, NormalizedThroughLoop C b i (r.evaluate (model i e).link)

namespace ThroughLinkModels
variable (q : ThroughLinkModels r C c) (f : SwitchDiagrams c)

def twoIntersectionSystems : C.BaseComparisons b :=
  fun i e => (f.switchCubes (r := r) (g := q.model i e) (q.data i e)).twoIntersectionSystem

lemma lowSwitch (H : ∀ i e, NonnegativeOn r C (q.model i e).LowResolution) :
    (q.twoIntersectionSystems f).lowerBound :=
  fun i e j => bound_snapshot (r := r)
    (H i e _ ((f.lowResolution j).lowResolution (f.positive_admissible (q.model i e) _)))

lemma initialSwitch (H : ∀ i e, NonnegativeOn r C (q.model i e).InitialSwitch) :
    (q.twoIntersectionSystems f).headBound :=
  fun i e => bound_snapshot (r := r)
    (H i e _ (f.initialSwitch.initialSwitch (f.negative_admissible (q.model i e) _)))

lemma highResolution (H : ∀ i e, NonnegativeOn r C (q.model i e).HighResolution) :
    (q.twoIntersectionSystems f).tailBound :=
  fun i e j n => bound_snapshot (r := r)
    (nonnegativeBound_highResolution (H i e) (f.highResolution j n)
        (f.negative_admissible (q.model i e) _))

end ThroughLinkModels

end Western.ThroughLinks

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Decomposition Skein.FramedCurve
open Manifold.Surface (smoothCircle)

variable (c : Bool)

structure AngularCutoff where
  cutoff : Circle → ℝ
  smooth : ∀ y, SmoothAt smoothCircle R cutoff y
  plus (j) : ∀ u ∈ seg, 0.6 ≤ progress j u → cutoff (spin (lineY c j u)) = 1
  minus (j) : ∀ u ∈ seg, progress j u ≤ 0.4 → cutoff (spin (lineY c j u)) = -1

def plusArc := spin '' Icc (0.6 * endpoint c) (endpoint c + 0.4*(1-endpoint c))

def minusArc := spin '' Icc (-0.4*(1-endpoint c)) (0.4 * endpoint c)

lemma plusArc_closed : IsClosed (plusArc c) :=
  (isCompact_Icc.image Manifold.PlanarIsotopy.spin_continuous).isClosed

lemma minusArc_closed : IsClosed (minusArc c) :=
  (isCompact_Icc.image Manifold.PlanarIsotopy.spin_continuous).isClosed

lemma arcs_disjoint : Disjoint (minusArc c) (plusArc c) := by
  obtain ⟨l, r⟩ := endpoint_mem c
  rw [disjoint_left]
  rintro _ ⟨x, ⟨x₁, x₂⟩, rfl⟩ ⟨y, ⟨y₁, y₂⟩, k⟩
  exact Manifold.PlanarIsotopy.spin_ne (by linarith) (by linarith) k.symm

lemma plus_mem {j u} (hu : u ∈ seg) (h : 0.6 ≤ progress j u) :
    spin (lineY c j u) ∈ plusArc c := by
  obtain ⟨l, r⟩ := endpoint_mem c
  obtain ⟨lo, hi⟩ := hu
  apply mem_image_of_mem
  unfold progress at h
  unfold lineY startY stepY
  by_cases k : j = 0 <;> simp only [k, ite_true, ite_false] at h ⊢ <;>
    constructor <;> nlinarith

lemma minus_mem {j u} (hu : u ∈ seg) (h : progress j u ≤ 0.4) :
    spin (lineY c j u) ∈ minusArc c := by
  obtain ⟨l, r⟩ := endpoint_mem c
  obtain ⟨lo, hi⟩ := hu
  unfold progress at h
  unfold lineY startY stepY
  by_cases k : j = 0
  · rw [ite_eq_left k] at h
    rw [ite_eq_left k, ite_eq_left k]
    apply mem_image_of_mem
    constructor <;> nlinarith
  · rw [ite_eq_right k] at h
    rw [ite_eq_right k, ite_eq_right k]
    let y := endpoint c + (1-endpoint c)*u
    refine ⟨y-1, ⟨?_, ?_⟩, ?_⟩
    · dsimp [y]; nlinarith
    · dsimp [y]; nlinarith
    · simpa using (spin_period (y-1)).symm

lemma angularCutoff_exists : Nonempty (AngularCutoff c) := by
  let : SecondCountableTopology smoothCircle.X := inferInstanceAs (SecondCountableTopology Circle)
  obtain ⟨f, s, _, m, p⟩ :=
    bump smoothCircle (minusArc_closed c) (plusArc_closed c) (arcs_disjoint c)
  refine ⟨⟨fun y => 2*f y - 1,
    fun y => ((smoothAt_const (B := R) (2 : ℝ)).mul (s y)).sub (smoothAt_const (B := R) (1 : ℝ)), ?_, ?_⟩⟩
  · intro j u hu h
    have k : f (spin (lineY c j u)) = 1 :=
      subset_of_mem_nhdsSet p (plus_mem c hu h)
    rw [k]
    norm_num
  · intro j u hu h
    have k : f (spin (lineY c j u)) = 0 :=
      subset_of_mem_nhdsSet m (minus_mem c hu h)
    rw [k]
    norm_num

def localParameter (j : Fin 2) (s : ℝ) := smoothStep (s-layerHeight j)

def cutoffAt (j : Fin 2) (s : ℝ) := cutoff (progress j (localParameter j s))

def shearCutoff (s : ℝ) := cutoffAt 0 s * cutoffAt 1 s

lemma localParameter_seg (j s) : localParameter j s ∈ seg := smoothStep_seg _

lemma cutoffAt_smooth (j) : ContDiff ℝ ∞ (cutoffAt j) :=
  cutoff_smooth.comp ((progress_smooth j).comp (smoothStep_smooth.comp (by fun_prop)))

lemma shearCutoff_smooth : ContDiff ℝ ∞ shearCutoff := (cutoffAt_smooth _).mul (cutoffAt_smooth _)

variable {c} {s : ℝ}

lemma shearCutoff_lower (h : s ≤ 0) : shearCutoff s = cutoffAt 0 s := by
  have k : cutoffAt 1 s = 1 := by
    change cutoff (1 - smoothStep (s - 1/2)) = _
    rw [smoothStep_left (by unfold stepRadius; linarith), sub_zero, cutoff_one]
  rw [shearCutoff, k, mul_one]

lemma shearCutoff_upper (h : 0 < s) : shearCutoff s = cutoffAt 1 s := by
  have k : cutoffAt 0 s = 1 := by
    change cutoff (smoothStep (s - -1/2)) = _
    rw [smoothStep_right (by unfold stepRadius; linarith), cutoff_one]
  rw [shearCutoff, k, one_mul]

lemma shearCutoff_zero (h : 0.8 ≤ |s|) : shearCutoff s = 0 := by
  rcases le_abs.mp h with r|l
  · rw [shearCutoff_upper (by linarith)]
    change cutoff (1 - smoothStep (s - 1/2)) = _
    rw [smoothStep_right (by unfold stepRadius; linarith), sub_self, cutoff_zero]
  · rw [shearCutoff_lower (by linarith)]
    change cutoff (smoothStep (s - -1/2)) = _
    rw [smoothStep_left (by unfold stepRadius; linarith), cutoff_zero]

namespace AngularCutoff
variable (m : AngularCutoff c)

def shear : Shear where
  amount p := shearCutoff p.2 * m.cutoff p.1
  smooth _ := ((smoothAt_of_smooth shearCutoff_smooth _).comp smoothAt_snd).mul ((m.smooth _).comp smoothAt_fst)
  zero _ h := by rw [shearCutoff_zero h,zero_mul]

def shift (s : ℝ) (p : Torus) : Torus :=
  (p.1 * spin (shearCutoff s * m.cutoff p.2), p.2)

lemma shear_f (p s) :
    m.shear.map 1 (p, s) = (m.shift s p, s) := by
  simp [Shear.map, shear, AngularCutoff.shift]

variable {j : Fin 2} {u : ℝ}

lemma shift_plus (hu : u ∈ seg) (hs : shearCutoff s = CrossingChart.cutoff (progress j u)) :
    m.shift s (chord c true j u (heightOffset (progress j u))) =
      chord c false j u (-heightOffset (progress j u)) := by
  have h : shearCutoff s * m.cutoff (spin (lineY c j u)) = CrossingChart.cutoff (progress j u) := by
    rw [hs]
    rcases le_total 0.6 (progress j u) with h|h
    · rw [m.plus j u hu h, mul_one]
    · rw [cutoff_lo h, zero_mul]
  apply Prod.ext
  · change spin (0 + _) * spin (shearCutoff s * m.cutoff (spin (lineY c j u))) =
      spin (progress j u + _)
    rw [h, ← Manifold.PlanarIsotopy.spin_add]
    congr 1
    unfold heightOffset
    ring
  · rfl

lemma shift_minus (hu : u ∈ seg) (hs : shearCutoff s = CrossingChart.cutoff (progress j u)) :
    m.shift s (chord c true j (1-u) (-heightOffset (progress j u))) =
      chord c false j (1-u) (heightOffset (progress j u)) := by
  have h : shearCutoff s * m.cutoff (spin (lineY c j (1-u))) = -CrossingChart.cutoff (progress j u) := by
    rw [hs]
    rcases le_total 0.6 (progress j u) with h|h
    · rw [m.minus j _ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
        (by rw [progress_flip]; linarith)]
      ring
    · rw [cutoff_lo h, zero_mul, neg_zero]
  apply Prod.ext
  · change spin (0 + -heightOffset (progress j u)) * spin (shearCutoff s *
        m.cutoff (spin (lineY c j (1-u)))) =
      spin (progress j (1-u) + heightOffset (progress j u))
    rw [h, ← Manifold.PlanarIsotopy.spin_add, progress_flip]
    refine (spin_period _).symm.trans ?_
    congr 1
    unfold heightOffset
    ring
  · rfl

lemma shift_singleSwitch (hs : shearCutoff s = cutoffAt j s) :
    m.shift s '' (singleSwitch c true j).heightSlices 1 s = (singleSwitch c false j).heightSlices 1
      s := by
  rw [Crossing.heightSlices_cross, Crossing.heightSlices_cross, image_pair]
  exact congrArg₂ (fun x y => ({x, y} : Set Torus))
    (m.shift_plus (localParameter_seg j s) hs) (m.shift_minus (localParameter_seg j s) hs)

lemma shift_braid (s) :
    m.shift s '' pairedSwitches c true 1 s = pairedSwitches c false 1 s := by
  unfold pairedSwitches spliceAt
  split
  next hs => exact m.shift_singleSwitch (shearCutoff_lower hs)
  next hs => exact m.shift_singleSwitch (shearCutoff_upper (not_le.mp hs))

lemma braid :
    m.shear.map 1 '' trace (pairedSwitches c true 1) = trace (pairedSwitches c false 1) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨p, s⟩, k, rfl⟩
    rw [m.shear_f]
    change m.shift s p ∈ pairedSwitches c false 1 s
    rw [← m.shift_braid]
    exact mem_image_of_mem _ k
  · rintro ⟨p, s⟩ k
    change p ∈ pairedSwitches c false 1 s at k
    rw [← m.shift_braid] at k
    obtain ⟨q, hq, rfl⟩ := k
    exact ⟨(q, s), hq, m.shear_f ..⟩

end AngularCutoff

variable (c)
open UpperSwitch

lemma upper_secondaryCrossing {a : SwitchPair} (l : a 0 ≠ 1) (u : a 1 = 0) :
    SecondaryCrossing c (trace (pairedSwitches c false a)) := by
  obtain ⟨T, p, d, H⟩ := upper_projection c false l u
  rw [H, ← upperSlices_crossing]
  exact ⟨upperSwitch_flat d, _, rfl, upperSwitch_stroke d, highResolution_single d,
      highResolution_switch d⟩

def switchDiagrams : SwitchDiagrams c where
  pos a := trace (pairedSwitches c true a)
  neg a := trace (pairedSwitches c false a)
  pos_through := pairedSwitches_through c true (fun _ => rfl)
  neg_through := pairedSwitches_through c false (fun _ => rfl)
  pos_stroke := pairedSwitches_stroke c true
  neg_stroke := pairedSwitches_stroke c false
  braid := by
    obtain ⟨m⟩ := angularCutoff_exists c
    exact ⟨m.shear, m.braid⟩
  lowResolution j := by
    fin_cases j
    · exact lower_lowResolution c rfl rfl
    · exact upper_lowResolution c (by decide) rfl
    · exact upper_lowResolution c (by decide) rfl
  initialSwitch := lower_initialSwitch c rfl rfl
  highResolution j n := by
    fin_cases j
    · exact (n rfl).elim
    · exact upper_secondaryCrossing c (by decide) rfl
    · exact upper_secondaryCrossing c (by decide) rfl

end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
