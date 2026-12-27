module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SectorMeasure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates

/-! # Zooming into physical plates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge

open MeasureTheory Filter

/-- Extend frequencies by zero outside a finite face. -/
def fill (s : Finset ℝ) : (s → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f i := if h : i ∈ s then f ⟨i,h⟩ else 0
  map_add' := by intros; ext i; simp [Pi.add_apply]; split <;> simp
  map_smul' := by intros; ext i; simp [Pi.smul_apply]

variable {s : Finset ℝ} {U : Set (ℝ → ℝ)}

lemma fill_mem (x : s → ℝ) {i} (hi : i ∈ s) :
    fill s x i = x ⟨i,hi⟩ :=
  _root_.dite_eq_left hi

lemma measurable_fill : Measurable (fill s) := by
  apply _root_.Measurable.of_eval
  intro i
  change Measurable fun x : s → ℝ => if h : i ∈ s then x ⟨i,h⟩ else 0
  by_cases h : i ∈ s <;> simp [h, measurable_pi_apply]

abbrev locus (s : Finset ℝ) (U : Set (ℝ → ℝ)) :=
  fill s ⁻¹' U

lemma measurable_locus (h : MeasurableSet U) : MeasurableSet (locus s U) :=
  h.preimage measurable_fill

variable {A B : Plate}

lemma locus_plate (A : Plate) :
    locus A.face A.set = Set.univ.pi (fun i : A.face => (A.slab i).set) := by
  ext x
  constructor
  · intro h i _
    simpa only [fill_mem x i.property] using h i i.property
  · intro h i hi
    rw [fill_mem x hi]
    exact h ⟨i,hi⟩ trivial

lemma measurable_plate (A : Plate) : MeasurableSet A.set := by
  change MeasurableSet ((A.face : Set ℝ).pi (fun i => (A.slab i).set))
  exact MeasurableSet.pi A.face.countable_toSet (fun _ _ => measurableSet_Ico)

lemma convex_plate (A : Plate) : Convex ℝ A.set := by
  change Convex ℝ ((A.face : Set ℝ).pi (fun i => (A.slab i).set))
  exact convex_pi (fun _ _ => convex_Ico _ _)

/-- An activated test point. -/
structure Zoom (A : Plate) where
  B : Plate
  le : A ≤ B
  x : ℝ → ℝ
  mem : x ∈ B.set

/-- Test on sufficiently fine plates at almost every point.
Quantify also after activating more coordinates. -/
def zoom (A : Plate) : Filter (Zoom A) where
  sets := {U | ∀ s : Finset ℝ, A.face ⊆ s → ∀ᵐ x ∂volume,
    ∃ d > 0, ∀ B (h : A ≤ B), B.face = s → B.Small d →
      ∀ m, (⟨B,h,fill s x,m⟩ : Zoom A) ∈ U}
  univ_sets _ _ := .of_forall fun _ => ⟨1, one_pos, by intros; trivial⟩
  sets_of_superset h k s hs := by
    filter_upwards [h s hs] with _ ⟨d,p,u⟩
    exact ⟨d,p,fun _ i e l m => k (u _ i e l m)⟩
  inter_sets h k s hs := by
    filter_upwards [h s hs,k s hs] with _ ⟨d,p,u⟩ ⟨c,q,v⟩
    exact ⟨min d c,lt_min p q,fun _ i e l m =>
      ⟨u _ i e (fun _ t => le_min_iff.mp (l _ t) |>.1) m,
       v _ i e (fun _ t => le_min_iff.mp (l _ t) |>.2) m⟩⟩

def Zoom.before (z : Zoom B) (ab : A ≤ B) : Zoom A :=
  ⟨z.B,ab.trans z.le,z.x,z.mem⟩

lemma zoom_before (ab : A ≤ B) : Tendsto (fun z => Zoom.before z ab) (zoom B) (zoom A) := by
  intro U h s hs
  filter_upwards [h s (ab.1.trans hs)] with _ ⟨d,p,u⟩
  exact ⟨d,p,fun _ i => u _ (ab.trans i)⟩

lemma zoom_box (h : B.face ⊆ A.face) :
    ∀ᶠ z in zoom A, ∀ y ∈ z.B.set, y ∈ B.set ↔ z.x ∈ B.set := by
  intro s hs
  filter_upwards [ae_off_boundary (((convex_plate B).linear_preimage (fill s)).addHaar_frontier volume)]
    with x hx
  obtain ⟨d,p,u⟩ := Metric.mem_nhds_iff.mp hx
  refine ⟨d/2, half_pos p, ?_⟩
  rintro T _ rfl l m y hy
  let w (i : T.face) := y i
  have e : dist w x ≤ d/2 := by
    refine (dist_pi_le_iff (half_pos p).le).mpr fun i => ?_
    rw [Real.dist_eq, abs_sub_le_iff, ← fill_mem x i.property]
    have k := l _ i.property
    have a := m _ i.property
    have b := hy _ i.property
    exact ⟨(sub_le_sub b.2.le a.1).trans k, (sub_le_sub a.2.le b.1).trans k⟩
  refine Iff.trans ?_ (u (Metric.mem_ball.mpr (e.trans_lt (half_lt_self p))))
  change y ∈ B.set ↔ fill _ w ∈ B.set
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [fill_mem _ (hs (h hi))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge
