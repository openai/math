module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Slim

/-!
# Support and edges
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


variable {x y i j k : ℕ} {u v : Set ℕ} {r : Pair}

theorem within_at (h : r ∈ Pair.within u) (hi : i ∈ r.ends) : i ∈ u := by
  rcases (r.mem_ends i).mp hi with rfl | rfl
  · exact h.1
  · exact h.2

theorem within_or (h : r ∈ Pair.within {x,y}) :
    (r.i = x ∧ r.j = y) ∨ (r.i = y ∧ r.j = x) := by
  simp only [Pair.mem_within, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with ⟨hx|hx,hy|hy⟩
  · exact (r.ne (hx.trans hy.symm)).elim
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hx,hy⟩
  · exact (r.ne (hx.trans hy.symm)).elim

theorem within_x (h : r ∈ Pair.within {x,y}) : x ∈ r.ends := by
  rcases within_or h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem within_pair (r : Pair) : Pair.within {r.i,r.j} = {r} := by
  refine Set.ext fun t ↦ ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rcases within_or h with h | h
  · exact Pair.ext h.1 h.2
  have := t.lt
  rw [h.1,h.2] at this
  exact (this.not_gt r.lt).elim

theorem not_within (hx : x ∉ u) (hr : r ∈ Pair.within u) : r ∉ Pair.within {x,y} :=
  fun h ↦ hx (within_at hr (within_x h))

theorem within_diag : Pair.within {x,x} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun r h ↦ by
    obtain ⟨a,b⟩ := or_self_iff.mp (within_or h)
    exact r.ne (a.trans b.symm)

/-- Converting along x will turn an i-j read into an i-k read. -/
inductive Hop (x y : ℕ) : ℕ → ℕ → ℕ → Prop
| avoid {i j : ℕ} (hi : x ≠ i) (hj : x ≠ j) : Hop x y i j j
| hit (h : x ≠ y) : Hop x y y x y

theorem Hop.ne (h : Hop x y i j k) : x ≠ i := by cases h <;> assumption

theorem Hop.notMem (h : Hop x y i j k) : x ∉ ({i,k} : Set ℕ) := by
  simp
  cases h <;> constructor <;> assumption

theorem Hop.edge (h : Hop x y i j k) {A : Set Pair}
    (hA : Pair.within {i,j} ⊆ A ∪ Pair.within {x,y}) :
    Pair.within {i,k} ⊆ A := by
  have hn := h.notMem
  cases h
  · exact fun _ hr ↦ (hA hr).resolve_right (not_within hn hr)
  · rw [within_diag]
    exact Set.empty_subset _

theorem hop_either (h : x ≠ y) (i j : ℕ) :
    (∃ k, Hop x y i j k) ∨ (∃ k, Hop y x i j k) := by
  by_cases hi : x = i
  · subst i
    right
    by_cases hj : y = j
    · subst j
      exact ⟨_, .hit h.symm⟩
    exact ⟨_, .avoid h.symm hj⟩
  by_cases hj : x = j
  · subst j
    by_cases hi : y = i
    · subst i
      exact .inl ⟨_, .hit h⟩
    exact .inr ⟨_, .avoid hi h.symm⟩
  exact .inl ⟨_, .avoid hi hj⟩

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {d e t : Twist P S}

namespace Around

theorem refl : Around u d d := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem symm (h : Around u d e) : Around u e d :=
  ⟨fun i hi ↦ (h.pole i hi).symm, fun r hr ↦ (h.seam r hr).symm⟩

theorem trans (h : Around u d e) (h' : Around u e t) : Around u d t :=
  ⟨fun i hi ↦ (h.pole i hi).trans (h'.pole i hi), fun r hr ↦ (h.seam r hr).trans (h'.seam r hr)⟩

theorem axes (h : Around u d e) {a : Finset ℕ} (ha : u ⊆ a) (he : e.axes ⊆ a) : d.axes ⊆ a := by
  rw [Twist.axes_subset] at he ⊢
  exact ⟨fun i hi ↦ (h.pole i (fun hi' ↦ hi (ha hi'))).trans (he.1 i hi),
    fun r hr ↦ (h.seam r (fun hr' ↦ hr (Pair.within_mono ha hr'))).trans (he.2 r hr)⟩

theorem parallel (h : Around {x,x} d e) : Parallel x d e :=
  ⟨fun i hi ↦ h.pole i (by simpa), Finsupp.ext fun r ↦ h.seam r (by rw [within_diag]; simp)⟩

theorem incident (h : Around u d e) (hx : x ∉ u) (r : Pair) (hr : x ∈ r.ends) :
    d.2 r = e.2 r := h.seam r fun hh ↦ hx (within_at hh hr)

end Around

theorem Parallel.around (h : Parallel x d e) (hx : x ∈ u) : Around u d e :=
  ⟨fun i hi ↦ h.1 i (by rintro rfl; contradiction), fun _ _ ↦ by rw [h.2]⟩

theorem Space.Upper.around [Lattice P] [PartialOrder S] {s : Space P S}
    (ht : s.Upper d e t) (h : Around u d e) : Around u t d :=
  ⟨fun i hi ↦ by rw [ht.pole, h.pole i hi, sup_idem],
    fun r hr ↦ ht.same r (h.seam r hr)⟩

variable [PartialOrder S] [Turn S] {s : Space P S}

theorem Around.width (h : Around u d e) (hx : x ∉ u) : s.bed.w d x = s.bed.w e x := by
  rw [s.w_bill, s.w_bill, h.pole x hx, Space.bill_eq (h.incident hx)]

theorem Around.read (h : Around u d e) (hx : x ∉ u) (y : ℕ) :
    d.read x y = e.read x y := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · rw [Twist.read_of_lt _ hl, Twist.read_of_lt _ hl, h.incident hx _ (by simp)]
  · simp
  · rw [Twist.read_of_gt _ hl, Twist.read_of_gt _ hl, h.incident hx _ (by simp)]

namespace Space

variable [Lattice P] {m : P}

theorem Link.symm (h : s.Link x y m d e) : s.Link x y m e d :=
  ⟨h.around.symm, fun i hi ↦ (h.width i hi).symm, h.agree.symm⟩

theorem link_par (h : Parallel x d e) (ha : Agree x m d e) :
    s.Link x y m d e :=
  ⟨h.around (by simp), fun _ hi ↦ h.width hi, ha⟩

theorem path_diag {I : Type} {d : I → Twist P S} {C : Card I P} :
    s.Path x x d e C ↔ s.Valid x d e C :=
  ⟨fun h ↦ ⟨h.1, fun m hm ↦ ⟨(h.2 m hm).around.parallel, (h.2 m hm).agree⟩⟩,
    fun h ↦ ⟨h.1, fun m hm ↦ link_par (h.2 m hm).1 (h.2 m hm).2⟩⟩

theorem paths_diag {I J} {d : Plan P S I} {e : Plan P S J} {C} :
    s.Paths x x d e C ↔ s.Deals x d e C := by simp only [Paths, path_diag, Deals]

end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
