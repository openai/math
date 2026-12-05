module

public import OAI.DifferentialTopology.Handles.ResolveDisks

/-! Computing meridian transport on a transverse square with a single puncture. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def centeredSquare := rectangle halfInterval halfInterval
lemma parameterSquare_eq : centeredSquare = closedBall (0 : coordinatePlane) (1/2) := by
 simpa only[Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, centeredInterval, centeredSquare, halfInterval] using
     rectangle_round (show (0 : ℝ)<1/2 by norm_num) 0
lemma compact_square : IsCompact centeredSquare := parameterSquare_eq ▸ isCompact_closedBall ..
lemma zero_mem_square : (0 : coordinatePlane) ∈ centeredSquare :=
    parameterSquare_eq ▸ mem_closedBall_self (by norm_num)
lemma square_crossing : PuncturedRectangle (punctureOrigin centeredSquare)
    {0} halfInterval halfInterval :=
   ⟨by norm_num [halfInterval, openRectangle, Interval.interior], fun _ i => ⟨i.1, by simpa using i.2⟩⟩

structure TransverseSquare (W : Set complexTwoSpace) (x : complexTwoSpace)
    (f : coordinatePlane → complexTwoSpace) : Prop where
 continuousOn : ContinuousOn f centeredSquare
 center_eq : f 0 = x
 avoids : MapsTo f (punctureOrigin centeredSquare) Wᶜ
 smoothAt : SmoothAt f 0
 transverse :∃ μ, DefiningSubmersion Wᶜ μ x ∧ LocalDiffeoAt (μ ∘ f) 0

variable {W B A K : Set complexTwoSpace} {x : complexTwoSpace} {f : coordinatePlane → complexTwoSpace}

namespace TransverseSquare
lemma mem_support (p : TransverseSquare W x f) : x ∈ W := by
 obtain ⟨_, d, _⟩ := p.transverse; exact not_not.mp d.notMem
lemma edge (p : TransverseSquare W x f) : (f '' centeredSquare) ∩ W ⊆ {x} := by
 rintro _ ⟨⟨z, w, rfl⟩, h⟩
 rw[show z = 0 from not_not.mp fun v => p.avoids ⟨w, v⟩ h, p.center_eq]
 exact rfl

def KillsMeridianAt (U : Set complexTwoSpace) (f : coordinatePlane → complexTwoSpace) : Prop :=
  ∀ {G : Type}[Group G] {H : (timeParameter → complexTwoSpace) → G},
  IsPathTransport U H → boundaryTransport (fun p => H (f ∘ p)) halfInterval halfInterval = 1

lemma trivialMeridian
  (p : TransverseSquare W x f)
  (a : A ∈ 𝓝 x) (m : MapsTo f centeredSquare A)
  (s : RegularSheetPoint W x)
  (t : KillsMeridianAt (A\W) f) :
  HasTrivialMeridian A W x := by
 obtain rfl := p.center_eq
 obtain ⟨u, y, z⟩ := p.transverse
 have d : DefiningSubmersion (A\W) u (f 0) := ⟨y.smoothAt, y.surjectiveDifferential, y.zero, by
    filter_upwards [a, y.exterior_iff] with w g d
    exact (not_congr (and_iff_right g)).trans d⟩
 obtain ⟨k, _, _, _, j, v⟩ := d.exists_patchInverse (localDim_complexTwoSpace _)

 refine ⟨s, m zero_mem_square, fun h => v.locallyTrivialHolonomy h j d.notMem p.smoothAt z (Eventually.frequently ?_)⟩
 rename_i G _ H
 let l := h.pullback (p.continuousOn.mono (show punctureOrigin centeredSquare ⊆ _ from sdiff_subset))
     (fun _ i => ⟨m i.1, p.avoids i⟩)
 have g := t h
 filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0 : ℝ)<1/2 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with r (b : 0<r) w
 obtain ⟨_, _, q⟩ := contour_transportValue l square_crossing r b ((closedBall_subset_closedBall w).trans (le_of_eq parameterSquare_eq.symm))
 rw[q] at g
 exact MulEquiv.injective _ (g.trans (map_one _).symm)

lemma meridianSupport {V : Set complexTwoSpace}
   (p : TransverseSquare W x f)
   (s : RegularSheetPoint W x)
   (o : IsOpen V) (i : IsOpen (V\W))
   (m : MapsTo f centeredSquare K)
   (c : IsCompact K)
   (b : HasInessentialNeighborhood V K)
   (y : K ∩ W ⊆ f '' centeredSquare)
   (h : KillsMeridianAt (K\W) f) :
    MeridianSupport V W x K := by
 refine ⟨s, p.center_eq ▸ m zero_mem_square, c, b, fun _ t => p.edge ⟨y t, t.2⟩,
    KillsLocalMeridian.of_inter ?_ b.subset_ambient o⟩
 intro T u k v
 apply (p.trivialMeridian (u.mem_nhds <|k (p.center_eq ▸ m zero_mem_square))
    (m.mono_right k) s ?_).exists_inessential_neighborhood u (small_proper i u v)
 exact fun d => h (d.restrict (sdiff_subset_sdiff_left k))

lemma finiteDisjointSupports_trivialTransport
   {K : Set complexTwoSpace}
   (p : TransverseSquare W x f)
   (m : MapsTo f centeredSquare K)
   (h : TrivialForAllTransports (K\W) (f ∘ rectangleLoop halfInterval halfInterval)) :
   KillsMeridianAt (K\W) f := fun {_} {_} {_} g =>
    (rectangleLoop_val (g.pullback (p.continuousOn.mono sdiff_subset)
       (show MapsTo f (punctureOrigin centeredSquare) _ from fun _ t => ⟨m t.1, p.avoids t⟩)) square_crossing.admissibleBoundary).symm.trans
      (h _ g)

lemma exists_complement_chart
   {μ : complexTwoSpace → coordinatePlane} (w : SmoothAt f 0)
   (s : SmoothAt μ (f 0))
   (z : μ (f 0) = 0)
   (p:∀ᶠy in 𝓝 (f 0), y∈W ↔ μ y=0)
   (t : LocalDiffeoAt (μ ∘ f) 0) :
   ∃ μ, DefiningSubmersion Wᶜ μ (f 0) ∧ LocalDiffeoAt (μ ∘ f) 0 := by
 refine ⟨μ, ⟨s,?_, z, p.mono fun _ e => not_not.trans e⟩, t⟩
 intro y m
 obtain ⟨u, v⟩ := t.surjectiveDifferential y m
 rw [differential_apply_comp w s] at v
 exact ⟨_, v⟩

lemma exists_composition_chart {X : Type}[TopologicalSpace X][SmoothRetract X]
   {χ : X → complexTwoSpace}
   {μ : X → coordinatePlane} {e : coordinatePlane → X}
   (c : LocalDiffeoAt χ (e 0))
   (v:∀ᶠy in 𝓝 (e 0),χ y∈W ↔ μ y=0)
   (w : SmoothAt e 0)
   (s : SmoothAt μ (e 0))
   (z : μ (e 0) = 0)
   (q : LocalDiffeoAt (μ ∘ e) 0) :
   ∃ n, DefiningSubmersion Wᶜ n (χ (e 0)) ∧ LocalDiffeoAt (n ∘ (χ ∘ e)) 0 := by
 obtain ⟨h, u⟩ := c.inverseGerms
 apply exists_complement_chart (μ := μ ∘ h) (w.thenComp c.smoothAt) (u.inverseSmoothAt.thenComp (u.leftInverse_apply.symm ▸ s))
    (show μ (h (χ (e 0))) = 0 by rw[u.leftInverse_apply, z])
 · filter_upwards[u.rightInverseNear, u.inverseSmoothAt.continuousAt.eventually
       (show ∀ᶠy in 𝓝 (h (χ (e 0))), _ from u.leftInverse_apply.symm ▸ v)] with _ e b
   exact Iff.trans (iff_of_eq <| congr_arg (· ∈ W) e.symm) b
 exact q.congrNear ((w.continuousAt.eventually u.leftInverseNear).mono (fun _ i => congr_arg μ i))

end TransverseSquare
def shiftedCircleParam (s : ℝ) := circleParam (1/2+s)
@[simp] lemma windingAt_upper : shiftedCircleParam halfInterval.upperEndpoint = 1 := by norm_num [shiftedCircleParam, halfInterval]
@[simp] lemma windingAt_lower : shiftedCircleParam halfInterval.lowerEndpoint = 1 := by norm_num [shiftedCircleParam, halfInterval]
@[simp] lemma windingAt_path (t) : shiftedCircleParam (halfInterval.parametrize t) = parametrizeCircle t := by
   rw[shiftedCircleParam, show 1/2+halfInterval.parametrize t = t.val from by unfold halfInterval Interval.parametrize; ring]
   rfl

namespace TransverseSquare
/-- A cylinder written on the square. -/
lemma finiteDisjointSupports_cylinder {c : unitCircle → ℝ → complexTwoSpace}
   (e :∀ z, f z = c (shiftedCircleParam z.1) z.2)
   (l : TrivialBoundaryTransport A (fun v => c v halfInterval.lowerEndpoint))
   (r : TrivialBoundaryTransport A (fun v => c v halfInterval.upperEndpoint)) :
   KillsMeridianAt A f := by
 intro _ _ _ h
 have x := l.trivialTransport _ h
 have y := r.trivialTransport _ h
 simp only [circlePath, comp_def] at x y
 simp [boundaryTransport, comp_def, e, horizontalPath, verticalPath, x, y]

lemma period_one {c : twoTorus → complexTwoSpace}
   (e :∀ z, f z = c (shiftedCircleParam z.1, shiftedCircleParam z.2))
   {G : Type}[Group G] {H : (timeParameter → complexTwoSpace) → G}
   (h : Commute (H (circlePath (fun z => c (z, 1)))) (H (circlePath (fun z => c (1, z))))) :
   boundaryTransport (fun p => H (f ∘ p)) halfInterval halfInterval = 1 := by
 have d := h.eq
 simp only [circlePath, comp_def] at d
 simp [boundaryTransport, comp_def, e, horizontalPath, verticalPath]
 rw [d]; group

end TransverseSquare

end DifferentialTopology.Handles

end

end

end OAI
