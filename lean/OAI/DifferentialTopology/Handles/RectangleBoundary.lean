module

public import OAI.DifferentialTopology.Handles.FiniteIncidence

namespace OAI

@[expose] public section

/-! Paths and transport around the boundary of a rectangle. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

section
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y]

omit [TopologicalSpace X][TopologicalSpace Y] in
lemma concat_preserves_relation {p a : timeParameter → X} {q b : timeParameter → Y} {P : X → Y → Prop}
  (j :∀ z, P (p z) (q z)) (k :∀ z, P (a z) (b z)) :
  ∀ z, P ((p |>+ a) z) ((q |>+ b) z) := by
 intro z; unfold concatPath; split
 · exact j _
 exact k _

end

def rectangleLoop (x y : Interval) :=
 horizontalPath x y.lowerEndpoint |>+ verticalPath y x.upperEndpoint |>+
     (horizontalPath x y.upperEndpoint ∘ unitInterval.symm) |>+ (verticalPath y x.lowerEndpoint ∘ unitInterval.symm)

variable {x y p q : Interval}
variable {U : Set coordinatePlane} {G : Type} [Group G] {H : (timeParameter → coordinatePlane) → G}

@[simp] lemma rectangleLoop_zero (x y : Interval) : rectangleLoop x y 0 = lowerLeft x y := by simp[rectangleLoop, horizontalPath, lowerLeft]
@[simp] lemma rectangleLoop_one (x y : Interval) : rectangleLoop x y 1 = lowerLeft x y := by simp[rectangleLoop, verticalPath, lowerLeft]

lemma AdmissibleBoundary.compactOpenNhds (a : AdmissibleBoundary U x y) :
     ContinuousInto (rectangleLoop x y) U := by
 exact a.bottom.link (a.right.link ((a.top.precomp unitInterval.continuous_symm).link
      (a.left.precomp unitInterval.continuous_symm) (by simp[horizontalPath, verticalPath]))
      (by simp[horizontalPath, verticalPath])) (by simp[horizontalPath, verticalPath])

lemma rectangleLoop_val (h : IsPathTransport U H) (a : AdmissibleBoundary U x y) :
     H (rectangleLoop x y) = boundaryTransport H x y := by
 let j := (a.top.precomp unitInterval.continuous_symm).link
          (a.left.precomp unitInterval.continuous_symm) (by simp[horizontalPath, verticalPath])
 let m := a.right.link j (by simp[horizontalPath, verticalPath])
 rw [rectangleLoop, h.map_concat a.bottom m (by simp[horizontalPath, verticalPath]), h.map_concat a.right j (by simp[horizontalPath, verticalPath]),
     h.map_concat (a.top.precomp unitInterval.continuous_symm)
       (a.left.precomp unitInterval.continuous_symm) (by simp[horizontalPath, verticalPath]),
     h.map_reverse a.top, h.map_reverse a.left]
 simp [boundaryTransport, mul_assoc]

lemma rectangle_convex (x y : Interval) : Convex ℝ (rectangle x y) :=
    (convex_Icc ..).prod (convex_Icc ..)

lemma rectangleLoop_rectangle (x y : Interval) : ContinuousInto (rectangleLoop x y) (rectangle x y) :=
  (show PuncturedRectangle (rectangle x y) ∅ x y from ⟨by simp, sdiff_subset⟩).admissibleBoundary.compactOpenNhds

variable {z : coordinatePlane}

lemma rectangleLoop_avoids (m : z ∈ openRectangle x y) (n : z ∈ openRectangle p q)
    (s : timeParameter) :
    ∀ t, (1-s.val) • rectangleLoop x y t+s.val • rectangleLoop p q t ≠ z := by
 have w : s.val ∈ Icc (0 : ℝ) 1 := s.prop
 have h := sub_nonneg.2 w.2
 have u := w.1
 let P := fun a b => (1-s.val) • (a : coordinatePlane)+s.val • (b : coordinatePlane) ≠ z
 refine concat_preserves_relation (P := P) ?_ (concat_preserves_relation (P := P) ?_ (concat_preserves_relation (P := P) ?_ ?_))
 · have T := convex_Iio (𝕜 := ℝ) z.2 m.2.1 n.2.1 h u (by ring)
   exact fun _ e => ne_of_lt T (congr_arg Prod.snd e)
 · have T := convex_Ioi (𝕜 := ℝ) z.1 m.1.2 n.1.2 h u (by ring)
   exact fun _ e => T.ne' (congr_arg Prod.fst e)
 · have T := convex_Ioi (𝕜 := ℝ) z.2 m.2.2 n.2.2 h u (by ring)
   exact fun _ e => T.ne' (congr_arg Prod.snd e)
 · have T := convex_Iio (𝕜 := ℝ) z.1 m.1.1 n.1.1 h u (by ring)
   exact fun _ e => ne_of_lt T (congr_arg Prod.fst e)

variable {T : Type} [TopologicalSpace T] {J : (timeParameter → T) → G} {V : Set T}

lemma IsPathTransport.conjugate_of_homotopy {f : timeParameter×timeParameter → T}
    (k : IsPathTransport V J)
   (a : ContinuousInto f V) (e :∀ t, f (0, t) = f (1, t)) :
   ∃ g ∈ transportValues V J (f (0, 0)) (f (0, 1)),
      J (fun t => f (t, 0)) = g ◩ J (fun t => f (t, 1)) := by
  let p : ContinuousInto (fun t => f (0, t)) V := a.precomp (show Continuous (fun t => (0, t)) by fun_prop)
  have m := k.squareLaw a
  rw[←funext e] at m
  exact ⟨_, p.leads, by rw[MulAut.conj_apply,←m, mul_inv_cancel_right]⟩

lemma PuncturedRectangle.minor (h : IsPathTransport U H)
   (a : PuncturedRectangle U {z} x y)
   (b : z ∈ openRectangle p q)
   (d : rectangle p q ⊆ rectangle x y) :
   ∃ g ∈ transportValues U H (lowerLeft x y) (lowerLeft p q), boundaryTransport H x y = g ◩ boundaryTransport H p q := by
 let f : timeParameter×timeParameter → coordinatePlane := fun u => (1-u.2.val) • rectangleLoop x y u.1+u.2.val • rectangleLoop p q u.1
 have m := a.puncturesInterior (Finset.mem_singleton_self _)
 have l := rectangleLoop_rectangle x y
 have r := (rectangleLoop_rectangle p q).mono d
 have u : ContinuousInto f U := by
  constructor
  · have := l.continuous
    have c := r.continuous
    unfold f; fun_prop
  rintro ⟨t, s⟩
  exact a.complementSubset ⟨rectangle_convex _ _ (l.mapsInto t) (r.mapsInto t) (sub_nonneg.mpr s.prop.2)
    s.prop.1 (by ring), by simpa [f] using rectangleLoop_avoids m b s t⟩
 have v : PuncturedRectangle U {z} p q := ⟨by simpa, fun _ k => a.complementSubset ⟨d k.1, k.2⟩⟩
 rw [←rectangleLoop_val h a.admissibleBoundary,←rectangleLoop_val h v.admissibleBoundary]
 simpa only [f, show (0 : timeParameter).val = (0 : ℝ) from rfl, show (1 : timeParameter).val = (1 : ℝ) from rfl, sub_zero, rectangleLoop_zero,
       sub_self, zero_smul, one_smul, add_zero, zero_add] using
       h.conjugate_of_homotopy u (by simp [f])

def symmetricInterval : Interval := ⟨-1, 1, by norm_num⟩
def centeredInterval (x r : ℝ) (v : 0<r) : Interval := ⟨x-r, x+r, by linarith⟩

lemma round_closed {r : ℝ} (v : 0<r) (x : ℝ) : (centeredInterval x r v).closed = closedBall x r := by
 ext y; simp only [centeredInterval, Interval.closed, mem_Icc, mem_closedBall, Real.dist_eq, abs_le]; constructor
 all_goals intro _; constructor <;> linarith

lemma round_interior {r : ℝ} (v : 0<r) (x : ℝ) : (centeredInterval x r v).interior = ball x r := by
 ext y; simp [centeredInterval, Interval.interior, mem_ball, Real.dist_eq, abs_lt]; constructor
 all_goals intro _; constructor <;> linarith
lemma rectangle_round {r : ℝ} (v : 0<r) (z : coordinatePlane) :
    rectangle (centeredInterval z.1 r v) (centeredInterval z.2 r v) = closedBall z r := by
 ext y; simp only [rectangle, round_closed, mem_closedBall, Prod.dist_eq, max_le_iff]; rfl

def unitSquareLoop := rectangleLoop symmetricInterval symmetricInterval

lemma comp_concat {X Y : Type} (f : X → Y) (p q : timeParameter → X) :
 f ∘ (p|>+q) = (f ∘ p)|>+(f ∘ q) := by
 ext; rw[comp_apply]; unfold concatPath; split <;> rfl

def rescaleSquare (z : coordinatePlane) (r : ℝ) := fun y : coordinatePlane => z+r • y

lemma rectangleLoop_rescaleSquare (z : coordinatePlane) {r : ℝ} (d : 0<r) :
    rescaleSquare z r ∘ unitSquareLoop = rectangleLoop (centeredInterval z.1 r d) (centeredInterval z.2 r d) := by
 unfold unitSquareLoop rectangleLoop
 rw [comp_concat, comp_concat, comp_concat]
 congr 1
 on_goal 2 => congr 1
 on_goal 3 => congr 1
 all_goals
   ext
   all_goals simp [rescaleSquare, comp_apply, horizontalPath, verticalPath, centeredInterval, symmetricInterval, Interval.parametrize]
   all_goals ring

lemma contour_transportValue (h : IsPathTransport U H)
   (a : PuncturedRectangle U {z} x y)
   (r : ℝ) (v : 0<r) (w : closedBall z r ⊆ rectangle x y) :
   ∃ g ∈ transportValues U H (lowerLeft x y) (rescaleSquare z r (unitSquareLoop 0)),
       boundaryTransport H x y = g ◩ H (rescaleSquare z r ∘ unitSquareLoop) := by
 let p := centeredInterval z.1 r v
 let q := centeredInterval z.2 r v
 have d : rectangle p q ⊆ rectangle x y := by rwa[rectangle_round]
 have b : z ∈ openRectangle p q := ⟨by rw[round_interior]; exact mem_ball_self v,
                         by rw[round_interior]; exact mem_ball_self v⟩
 have u : PuncturedRectangle U {z} p q := ⟨by simpa, fun _ t => a.complementSubset ⟨d t.1, t.2⟩⟩
 rw [show rescaleSquare z r (unitSquareLoop 0) = (rescaleSquare z r ∘ unitSquareLoop) 0 from rfl,
     rectangleLoop_rescaleSquare _ v, rectangleLoop_zero, rectangleLoop_val h u.admissibleBoundary]
 exact a.minor h b d

variable {K : Finset coordinatePlane} {D : Finset coordinatePlane → Set G}

lemma rectangle_holonomy_small {b : coordinatePlane}
    (h : IsPathTransport U H) (t : DisjointProductRule K D)
    (a:∀ z∈K,∀ᶠ r:ℝ in 𝓝[>] 0,
         ∀ g ∈ transportValues U H b (rescaleSquare z r (unitSquareLoop 0)),
             (g ◩ H (rescaleSquare z r ∘ unitSquareLoop)) ∈ D {z})
    (v : PuncturedRectangle U K x y) :
    ∀ g ∈ transportValues U H b (lowerLeft x y), (g ◩ boundaryTransport H x y) ∈ D K := by
 refine rectangle_holonomy_mem_of_subdivision h t ?_ v
 intro z i p q j g l
 have u := j.puncturesInterior (Finset.mem_singleton_self z)
 have m : rectangle p q ∈ 𝓝 z := prod_mem_nhds_iff.mpr
   ⟨Icc_mem_nhds u.1.1 u.1.2, Icc_mem_nhds u.2.1 u.2.2⟩
 obtain ⟨w, f, k⟩ := nhds_basis_closedBall.mem_iff.mp m
 obtain ⟨r, a1, a2, a3⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
    ((eventually_le_nhds f).filter_mono nhdsWithin_le_nhds |>.and (a z i))).exists
 obtain ⟨y, t, d⟩ := contour_transportValue h j r a1
    ((closedBall_subset_closedBall a2).trans k)
 rw[d,←conj_mul]; exact a3 _ (h.chain l t)

end DifferentialTopology.Handles

end

end

end OAI
