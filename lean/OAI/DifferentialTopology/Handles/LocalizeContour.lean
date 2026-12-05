module

public import OAI.DifferentialTopology.Handles.ThinSets
public import OAI.DifferentialTopology.Handles.FreeLoops

/-! Conjugated transport around a rectangle is controlled by the meridians of its punctures. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

def rectangleBoundary (x y : Interval) := rectangle x y\openRectangle x y

lemma admissibleBoundary_rectangleBoundary (x y : Interval) : AdmissibleBoundary
    (rectangleBoundary x y) x y := by
 exact ⟨⟨by unfold horizontalPath; fun_prop,
           fun _ => ⟨⟨x.closed_parametrize _, y.left_mem⟩, fun p => lt_irrefl _ p.2.1⟩⟩,
        ⟨by unfold verticalPath; fun_prop,
           fun _ => ⟨⟨x.right_mem, y.closed_parametrize _⟩, fun p => lt_irrefl _ p.1.2⟩⟩,
        ⟨by unfold horizontalPath; fun_prop,
           fun _ => ⟨⟨x.closed_parametrize _, y.right_mem⟩, fun p => lt_irrefl _ p.2.2⟩⟩,
        ⟨by unfold verticalPath; fun_prop,
           fun _ => ⟨⟨x.left_mem, y.closed_parametrize _⟩, fun p => lt_irrefl _ p.1.1⟩⟩⟩
lemma rectangleLoop_rectangleBoundary (x y : Interval) : ContinuousInto (rectangleLoop x y)
    (rectangleBoundary x y) := by
 exact (admissibleBoundary_rectangleBoundary x y).compactOpenNhds

lemma rectangle_compact (x y : Interval) : IsCompact (rectangle x y) :=
    isCompact_Icc.prod isCompact_Icc
lemma rectangleBoundary_compact (x y : Interval) : IsCompact (rectangleBoundary x y) :=
 (rectangle_compact _ _).diff (isOpen_Ioo.prod isOpen_Ioo)

variable {f : coordinatePlane → X} {x y : Interval} {b : X}

omit [SmoothRetract X] in
/-- Subdivision of a rectangle with transport from an exterior basepoint. -/
lemma rectangle_holonomy_mem
 {K : Finset coordinatePlane} {D : Finset coordinatePlane → Set G}
 (h : IsPathTransport U H) (c : ContinuousOn f (rectangle x y)) (p : PuncturedRectangle (f ⁻¹' U) K x y)
 (t : DisjointProductRule K D)
 (a:∀z∈K,∀ᶠr in 𝓝[>]0,∀g∈transportValues U H b (f (localSquareLoop z r 0)), (g ◩ H (f∘localSquareLoop z r))∈D {z}) :
 ∀ g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f ∘ rectangleLoop x y)) ∈ D K := by
  intro g i
  let S := rectangle x y \ ↑K
  have q : PuncturedRectangle S K x y := ⟨p.puncturesInterior, Subset.rfl⟩
  have c': ContinuousOn f S := c.mono sdiff_subset
  have v : MapsTo f S U := p.complementSubset
  let h' := h.pullback c' v
  rw[show H (f ∘ rectangleLoop x y) = boundaryTransport (fun p => H (f ∘ p)) x y from rectangleLoop_val h' q.admissibleBoundary]
  let B : Finset coordinatePlane → Set G := fun I => {r|g ◩ r ∈ D I}
  have d : DisjointProductRule K B := ⟨show (g ◩ 1) ∈ D ∅ from by simpa using t.one,
     fun {l m e f} u v d r s => show (g ◩ (e*f)) ∈ D (l ∪ m) by rw [map_mul]; exact t.mul u v d r s⟩
  have w := rectangle_holonomy_small (b := lowerLeft x y) h' d (fun z m =>
          (a z m).mono fun r j n k => show (g ◩ n ◩ H (f ∘ localSquareLoop z r)) ∈ D {z} from
           conj_mul g n _ ▸ j _ (h.chain i (transportValues_place c' v k))) q 1 (h'.one_mem q.admissibleBoundary.base)
  rw[conj_one_left] at w; exact w

variable {D : Set G}
/-- Smaller theorems often ensure fullness (D={1}) or centrality. -/
structure ConjugationClosedSubmonoid (D : Set G) : Prop where
 one_mem : 1 ∈ D
 mul_mem : ∀ {g h}, g ∈ D → h ∈ D → g*h ∈ D

def AllowedMeridians (R U : Set X) (D : Set G) (H : (timeParameter → X) → G) (b : X) : Prop :=
 ∀ {f : coordinatePlane → X} {z}, f z ∈ R → TransversePuncture U f z →
      ∀ᶠr in 𝓝[>]0, ∀g∈transportValues U H b (f (localSquareLoop z r 0)),(g ◩ H (f∘localSquareLoop z r))∈D

variable {R V : Set X}

lemma rectangle_holonomy_mem_of_transverse
 (h : IsPathTransport U H) (c : ContinuousOn f (rectangle x y))
 (k : MapsTo f (rectangleBoundary x y) U) (o : IsOpen U)
 (v :∀ z ∈ rectangle x y, f z ∉ U → f z ∈ R ∧ TransversePuncture U f z)
 (d : ConjugationClosedSubmonoid D) (l : AllowedMeridians R U D H b) :
 ∀ g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f ∘ rectangleLoop x y)) ∈ D := by
 let i := finite_punctures (rectangle_compact x y) o c (fun z a m => (v z a m).2)
 have e (z : coordinatePlane) : z ∈ i.toFinset ↔ z ∈ rectangle x y ∧ f z ∉ U := i.mem_toFinset
 have p : PuncturedRectangle (f ⁻¹' U) i.toFinset x y :=
   ⟨fun z m => not_not.mp (fun j => ((e z).mp m).2 (k ⟨((e z).mp m).1, j⟩)),
    fun z s => not_not.mp (fun j => s.2 ((e z).mpr ⟨s.1, j⟩))⟩
 exact rectangle_holonomy_mem (D := fun _ => D) h c p ⟨d.one_mem, fun _ _ _ => d.mul_mem⟩ (fun z a =>
    let q := v z ((e z).mp a).1 ((e z).mp a).2
    l q.1 q.2)

lemma rectangle_holonomy_mem_of_thinDifference
 (h : IsPathTransport U H) (a : ThinDifference U V R)
 (c : ContinuousOn f (rectangle x y)) (v : MapsTo f (rectangle x y) V)
 (k : MapsTo f (rectangleBoundary x y) U)
 (d : ConjugationClosedSubmonoid D) (l : AllowedMeridians (R ∩ V) U D H b) :
 ∀ g ∈ transportValues U H b (f (lowerLeft x y)), (g ◩ H (f ∘ rectangleLoop x y)) ∈ D := by
   let F : rectangleBoundary x y ⊆ rectangle x y := sdiff_subset
   obtain ⟨r, ⟨s, t, j⟩, e⟩ := ((a.pierce (rectangle_compact x y) v c).and_eventually
        ((compactOpenNhds_rel (rectangleBoundary_compact x y) (c.mono F) a.innerOpen k).filter_mono
            (compactOpenNhds_mono F (fun _ _ => rfl)))).exists
   have i : ContinuousOn r (rectangle x y) := fun z w => (s z w).continuousAt.continuousWithinAt
   have o := e (i.mono F) ∅ (by simp)
   obtain ⟨n, u, y⟩ := Quiver.conjugate_of_homotopy h o (rectangleLoop_rectangleBoundary x y) (by simp)
   intro g m
   rw[y,←conj_mul]
   rw [rectangleLoop_zero] at u
   refine rectangle_holonomy_mem_of_transverse h i o.swap.maps a.innerOpen (R := R ∩ V)
    (fun z q h => ⟨⟨(j _ q h).1, t q⟩, (j _ q h).2⟩) d l _ (h.chain m u)

def unitParameterInterval : Interval := ⟨0, 1, zero_lt_one⟩
def clampT := (projIcc (0 : ℝ) 1 zero_le_one)

lemma clampUnit_walk (t : timeParameter) : clampT
    (unitParameterInterval.parametrize t) = t := by simp[Interval.parametrize, unitParameterInterval, clampT]
variable {p : timeParameter → X}

/--
Local meridian constraints at regular points give constraints on loops contractible in the
ambient domain.
-/
theorem loop_value_generated_by_meridians
 (h : IsPathTransport U H) (a : ThinDifference U V R)
 (d : ConjugationClosedSubmonoid D) (l : AllowedMeridians (R ∩ V) U D H b)
 (s : ContinuousInto p U) (m : p 0 = b) (n : p 1 = b)
 (e : TrivialForAllTransports V p) : H p ∈ D := by
  have z : b ∈ U := m ▸ s.mapsInto 0
  have r := s.mono a.subset
  let W := fun _ : timeParameter => b
  have c : TransportEquivalent V p W := fun _ t => (e _ t).trans (t.const _ (a.subset z)).symm
  obtain ⟨g, t⟩ := c.exists_relative_homotopy r (.const (a.subset z)) m n
  let f := fun w : coordinatePlane => g (clampT w.2, clampT w.1)
  have cf : Continuous f := t.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (continuous_projIcc.comp continuous_fst))
  have p0 : clampT 0 = 0 := by simp[clampT]
  have p1 : clampT 1 = 1 := by simp[clampT]

  have a1 : f ∘ horizontalPath unitParameterInterval 0 = p := by funext; simp[horizontalPath, f, p0, clampUnit_walk, t.left]
  have a2 : f ∘ verticalPath unitParameterInterval 1 = W := by funext; simp[verticalPath, f, p1, t.endFixed, W, n]
  have a3 : f ∘ horizontalPath unitParameterInterval 1 = W := by funext; simp[horizontalPath, f, p1, t.right, W]
  have a4 : f ∘ verticalPath unitParameterInterval 0 = W := by funext; simp[verticalPath, f, p0, t.startFixed, W, m]
  have a5 : f (lowerLeft unitParameterInterval unitParameterInterval) = b := by simp[f, lowerLeft, unitParameterInterval, p0, t.startFixed, m]
  have j : MapsTo f (rectangleBoundary unitParameterInterval unitParameterInterval) U := by
     intro u w
     rcases eq_or_lt_of_le w.1.1.1 with i|i
     · unfold f; erw[←i, p0, t.startFixed, m]; exact z
     rcases eq_or_lt_of_le w.1.1.2 with h₁|h₁
     · unfold f; erw[h₁, p1, t.endFixed, n]; exact z
     rcases eq_or_lt_of_le w.1.2.1 with h₂|h₂
     · unfold f; erw[←h₂, p0, t.left]; exact s.mapsInto _
     rcases eq_or_lt_of_le w.1.2.2 with h₃|h₃
     · unfold f; erw[h₃, p1, t.right]; exact z
     exact (w.2 ⟨⟨i, h₁⟩, ⟨h₂, h₃⟩⟩).elim
  have i := rectangle_holonomy_mem_of_thinDifference h a cf.continuousOn (fun _ _ => t.mapsInto _) j d l 1 (a5.symm ▸ h.one_mem z)
  have h0 := h.pullback cf.continuousOn j
  have q := rectangleLoop_val h0 (admissibleBoundary_rectangleBoundary unitParameterInterval unitParameterInterval)
  unfold boundaryTransport at q
  rw [conj_one_left, q] at i
  dsimp only at i
  erw [a1, a2, a3, a4, h.const _ z] at i
  simpa using i

end DifferentialTopology.Handles

end

end

end OAI
