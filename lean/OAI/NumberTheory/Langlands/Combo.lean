module

public import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.PagesOverlap
import OAI.NumberTheory.Langlands.PagesChain
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Combining book points on a common page

The operations `BookPoint.add`, `BookPoint.sum`, `Reading.combo` are well-defined on input
tuples that admit a common page, and unspecified otherwise. We provide metric estimates
for using these operations within `Book`s.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω Ω' ι κ : Type}

/-- Addition (requires a common page). -/
def BookPoint.add (z w : BookPoint Ω) : BookPoint Ω :=
  Classical.epsilon (fun u => ∀ t, u.cut t = (⨆ s, z.cut s ⊓ w.cut (t-s)))

theorem Page.part_iUnion {α : Sort*} (p : Page Ω ι) (s : α → Set ι) :
    p.part (⋃ i, s i) = ⨆ i, p.part (s i) := by
  ext
  simp
  grind

theorem Page.add_point [Fintype ι] (p : Page Ω ι) (x y) :
    (p.point x).add (p.point y) = p.point (x + y) := by
  have h (t) : (p.point (x + y)).cut t = (⨆ s, (p.point x).cut s ⊓ (p.point y).cut (t-s)) := by
    simp only [Page.cut_point, ← Page.part_inter, ← Page.part_iUnion]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Pi.add_apply]
    exact ⟨fun h => ⟨x i, le_rfl, by linarith⟩, by rintro ⟨s, hx, hy⟩; linarith⟩
  apply BookPoint.ext
  funext t
  rw [h, BookPoint.add]
  exact Classical.epsilon_spec (p := fun u : BookPoint Ω => ∀ t,
    u.cut t = (⨆ s, (p.point x).cut s ⊓ (p.point y).cut (t-s))) ⟨_, h⟩ t

variable {α : Type*}

/-- Sum (requires a common page). -/
def BookPoint.sum (s : Finset α) (z : α → BookPoint Ω) : BookPoint Ω :=
  Classical.epsilon (fun u => ∀ (ι : Type) [Fintype ι] (p : Page Ω ι) (x : α → ι → ℝ),
    (∀ i ∈ s, z i = p.point (x i)) → u = p.point (∑ i ∈ s, x i))

theorem BookPoint.sum_eq (s : Finset α) (z : α → BookPoint Ω) :
    ∀ (ι : Type) [Fintype ι] (p : Page Ω ι) (x : α → ι → ℝ),
    (∀ i ∈ s, z i = p.point (x i)) → sum s z = p.point (∑ i ∈ s, x i) := by
  classical
  unfold sum
  refine Classical.epsilon_spec (p := fun u =>
    ∀ (ι : Type) [Fintype ι] (p : Page Ω ι) (x : α → ι → ℝ),
      (∀ i ∈ s, z i = p.point (x i)) → u = p.point (∑ i ∈ s, x i)) ?_
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(z i).add u, ?_⟩
    intro ι _ p x h
    rw [Finset.forall_mem_insert] at h
    rw [h.1, hu ι p x h.2, Page.add_point, Finset.sum_insert hi]

theorem Page.sum_point [Fintype ι] (p : Page Ω ι) (s : Finset α) (x : α → ι → ℝ) :
    BookPoint.sum s (fun i => p.point (x i)) = p.point (∑ i ∈ s, x i) :=
  BookPoint.sum_eq _ _ _ _ _ (by intros; rfl)

def BookPoint.Common (z : α → BookPoint Ω) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (x : α → ι → ℝ), z = fun i => p.point (x i)

theorem BookPoint.Common.scale {z : α → BookPoint Ω} (h : Common z)
    {w : α → ℝ} (hw : 0 ≤ w) :
    Common (fun i => (z i).scale (w i)) := by
  obtain ⟨ι, inst, p, x, rfl⟩ := h
  exact ⟨ι, inst, p, fun i => w i • x i, funext fun i => (p.point_smul _ (hw i)).symm⟩

namespace Reading

def Common (r : α → Reading Ω) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : Page Ω ι) (s : α → Set ι), r = fun i => p.read (s i)

variable [Finite Ω]

theorem Common.point {r : α → Reading Ω} (h : Common r) :
    BookPoint.Common (fun i => (r i).point) := by
  obtain ⟨ι, inst, p, s, rfl⟩ := h
  exact ⟨ι, inst, p, fun i => (s i).indicator 1, funext fun i => (p.point_indicator _).symm⟩

theorem common_of_chain [Nonempty Ω] [Finite α] (r : α → Reading Ω)
    (h : ∀ i j, r i ≤ r j ∨ r j ≤ r i) : Common r := by
  classical
  let S := insert ⊤ (Set.range r)
  have hc : IsChain (· ≤ ·) S := by
    rintro _ (rfl|⟨i, rfl⟩) _ (rfl|⟨j, rfl⟩) _
    · exact .inl le_rfl
    · exact .inr le_top
    · exact .inl le_top
    · exact h ..
  let := hc.lt_of_le.linearOrder
  let := ((Set.finite_range r).insert ⊤).fintype
  let r' := fun x : S => x.val
  have hm : Monotone r' := fun _ _ h => h
  have ht : (⨆ i, (r' i).part) = ⊤ :=
    top_unique (le_iSup_of_le (⟨⊤, .inl rfl⟩ : S) le_rfl)
  exact ⟨S, inferInstance, chainPage r' hm ht,
    fun i => Set.Iic (⟨r i, .inr ⟨i, rfl⟩⟩ : S),
    funext fun i => (read_Iic_chainPage r' hm ht ⟨r i, .inr ⟨i, rfl⟩⟩).symm⟩

/-- Nonnegative linear combination and constant shift (requires a common page). -/
def combo [Fintype α] (r : α → Reading Ω) (w : α → ℝ) (a : ℝ) : BookPoint Ω :=
  (BookPoint.sum Finset.univ (fun i => (r i).point.scale (w i))).shift a

end Reading

theorem Page.combo_read [Finite Ω] [Fintype α] [Fintype ι] (p : Page Ω ι)
    (s : α → Set ι) {w : α → ℝ} (hw : 0 ≤ w) (a : ℝ) :
    Reading.combo (fun i => p.read (s i)) w a =
      p.point ((∑ i, w i • (s i).indicator 1) + fun _ => a) := by
  rw [Reading.combo, BookPoint.sum_eq _ _ _ p (fun i => w i • (s i).indicator 1)]
  · exact (p.point_shift _ _).symm
  · intro i _
    rw [p.point_smul _ (hw i), point_indicator]

namespace Book
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

theorem dist_sum_le {z w : α → BookPoint Ω} (hz : BookPoint.Common z)
    (hw : BookPoint.Common w) (s : Finset α) :
    dist (B (BookPoint.sum s z)) (B (BookPoint.sum s w)) ≤ ∑ i ∈ s, dist (B (z i)) (B (w i)) := by
  classical
  obtain ⟨_, _, _, _, rfl⟩ := hz
  obtain ⟨_, _, _, _, rfl⟩ := hw
  rw [Page.sum_point, Page.sum_point]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      map_point_add, map_point_add]
    exact (dist_coneAdd_le ..).trans (add_le_add le_rfl ih)

theorem pairing_sum_ge {z : α → BookPoint Ω} (hz : BookPoint.Common z)
    (s : Finset α) (x : X) :
    ∑ i ∈ s, pairing (B (z i)) x ≤ pairing (B (BookPoint.sum s z)) x := by
  classical
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rw [Page.sum_point]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, map_point_add]
    exact (add_le_add le_rfl ih).trans (pairing_coneAdd_ge ..)

variable [Finite Ω] [Fintype α]

theorem dist_combo_le {r t : α → Reading Ω} (hr : Reading.Common r)
    (ht : Reading.Common t) {w : α → ℝ} (hw : 0 ≤ w) (a : ℝ) :
    dist (B (Reading.combo r w a)) (B (Reading.combo t w a)) ≤
      ∑ i, w i * dist (B (r i).point) (B (t i).point) := by
  rw [Reading.combo, Reading.combo, dist_shift]
  refine (dist_sum_le B (hr.point.scale hw) (ht.point.scale hw) _).trans_eq ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_scale _ _ (hw i), map_scale _ _ (hw i), dist_dilate _ _ (hw i)]

theorem pairing_combo_ge {r : α → Reading Ω} (hr : Reading.Common r)
    {w : α → ℝ} (hw : 0 ≤ w) (a : ℝ) (x : X) :
    (∑ i, w i * pairing (B (r i).point) x) + pairing (B (BookPoint.const a)) x ≤
      pairing (B (Reading.combo r w a)) x := by
  rw [Reading.combo, map_shift]
  refine (add_le_add ?_ le_rfl).trans (pairing_coneAdd_ge ..)
  refine le_trans ?_ (pairing_sum_ge B (hr.point.scale hw) _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [map_scale _ _ (hw i), pairing_dilate _ _ (hw i)]

end Book

namespace Reading

theorem Common.comap {r : α → Reading Ω} (hr : Common r) (e : Ω' ≃ Ω) :
    Common (fun i => (r i).comap e) := by
  obtain ⟨ι, inst, p, s, rfl⟩ := hr
  exact ⟨ι, inst, p.comap e, s, funext fun i => (p.read_comap e _).symm⟩

private def unionDigits (s : Set ι) (t : Set κ) : Set (ι ⊕ κ) :=
  {i | Sum.elim (· ∈ s) (· ∈ t) i}

private theorem prod_read (p : Page Ω ι) (q : Page Ω' κ) (s : Set ι) (t : Set κ) :
    (p.read s).prod (q.read t) = (p.prod q).read (unionDigits s t) :=
  Reading.ext (Page.part_prod p q (unionDigits s t)).symm

theorem Common.prod {r : α → Reading Ω} {t : α → Reading Ω'}
    (hr : Common r) (ht : Common t) :
    Common (fun i => (r i).prod (t i)) := by
  obtain ⟨ι, inst, p, u, rfl⟩ := hr
  obtain ⟨κ, inst', q, v, rfl⟩ := ht
  exact ⟨_, inferInstance, p.prod q, fun i => unionDigits (u i) (v i), funext fun i => prod_read ..⟩

variable [Fintype α] [Finite Ω] [Finite Ω']

theorem combo_comap {r : α → Reading Ω} (hr : Common r) (e : Ω' ≃ Ω)
    {w : α → ℝ} (hw : 0 ≤ w) (a : ℝ) :
    combo (fun i => (r i).comap e) w a = (combo r w a).comap e := by
  obtain ⟨_, _, _, _, rfl⟩ := hr
  simp only [← Page.read_comap, Page.combo_read _ _ hw, Page.point_comap]

set_option backward.isDefEq.respectTransparency.types false in
theorem combo_prod {r : α → Reading Ω} {t : α → Reading Ω'}
    (hr : Common r) (ht : Common t)
    {w : α → ℝ} (hw : 0 ≤ w) (a : ℝ) :
    combo (fun i => (r i).prod (t i)) w a = (combo r w a).prod (combo t w a) := by
  obtain ⟨_, _, _, _, rfl⟩ := hr
  obtain ⟨_, _, _, _, rfl⟩ := ht
  simp only [prod_read, Page.combo_read _ _ hw, ← Page.point_prod]
  congr 1
  ext (i|i) <;> simp [Finset.sum_apply, Set.indicator, unionDigits]
  all_goals refine Finset.sum_congr rfl (fun i _ => ?_); split_ifs <;> rfl

end Reading

end OAI.NumberTheory.Langlands
