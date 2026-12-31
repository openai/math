module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Live
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint

/-!
Transport charts across a gap between events.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable (M : Osc p L)

def cuts : Finset ℝ :=
  M.dom.image (fun o ↦ (M.port o).cut)

def events : Finset ℝ :=
  cuts M ∪ (M.dom.image (fun o ↦ (M.port o).lo)) ∪
    (M.dom.image (fun o ↦ (M.port o).hi))

theorem cut_event {o} (ho : o ∈ M.dom) : (M.port o).cut ∈ events M :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ho))

theorem lo_event {o} (ho : o ∈ M.dom) : (M.port o).lo ∈ events M :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho))

theorem hi_event {o} (ho : o ∈ M.dom) : (M.port o).hi ∈ events M :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho)

def Hop (x y : ℝ) : Prop :=
  x ≠ y ∧ ∀ z ∈ events M, z ≤ min x y ∨ max x y ≤ z

def bank (x y : ℝ) : Finset Var :=
  M.dom.filter (fun o ↦ (M.port o).time (decide (y < x)) = y)

variable {M} {x y : ℝ}

theorem Hop.symm (h : Hop M x y) : Hop M y x :=
  ⟨h.1.symm, fun z hz ↦ by rw [min_comm, max_comm]; exact h.2 z hz⟩

theorem Hop.active (h : Hop M x y) :
    M.active x ⊆ M.active y ∪ bank M x y := by
  rintro o ⟨ho,h₁,h₂⟩
  rcases lt_or_gt_of_ne h.1 with hx|hx
  · have hh := h.2 _ (hi_event M ho)
    rw [min_eq_left hx.le, max_eq_right hx.le] at hh
    rcases (hh.resolve_left h₂.not_ge).lt_or_eq with ht|rfl
    · exact .inl ⟨ho,h₁.trans hx,ht⟩
    · right
      exact Finset.mem_filter.mpr ⟨ho,by simp [hx.asymm, Port.time]⟩
  · have hh := h.2 _ (lo_event M ho)
    rw [min_eq_right hx.le, max_eq_left hx.le] at hh
    rcases (hh.resolve_right h₁.not_ge).lt_or_eq with ht|rfl
    · exact .inl ⟨ho,ht,hx.trans h₂⟩
    · right
      exact Finset.mem_filter.mpr ⟨ho,by simp [hx, Port.time]⟩

theorem Hop.chart (h : Hop M x y) (hx : x < y) (l) :
    M.chartSide x true l = M.chart y l := by
  have c (o) : M.coord x true o l = M.coord y false o l := by
    by_cases ho : o ∈ M.dom
    · have hh := h.2 _ (cut_event M ho)
      rw [min_eq_left hx.le,max_eq_right hx.le] at hh
      obtain (hx'|hx') := hh
      · simp only [Osc.coord, Port.shifted_gt (hx'.trans_lt hx)]
        rcases hx'.lt_or_eq with ht|rfl
        · rw [Port.shifted_gt ht]
        · simp [Port.shifted_cut]
      · simp only [Osc.coord, Port.shifted_lt (hx.trans_le hx')]
        rcases hx'.lt_or_eq with ht|rfl
        · rw [Port.shifted_lt ht]
        · simp [Port.shifted_cut]
    · rw [Osc.coord_outside ho, Osc.coord_outside ho]
  have f : M.fromSide x true l = M.fromSide y false l :=
    congrArg MvPolynomial.bind₁ (funext c)
  unfold Osc.chart Osc.chartSide
  rw [f]

theorem Hop.control {R} (h : Hop M x y) (hm : M.Good R) {l l' : L} (hr : R (min x y) l l')
    (P Q : Poly p Var) :
    M.chart x l P = M.chart x l' Q ↔ M.chart y l P = M.chart y l' Q := by
  rcases lt_or_gt_of_ne h.1 with hx|hx
  · rw [min_eq_left hx.le] at hr
    rw [← h.chart hx, ← h.chart hx]
    exact hm.side_eq true hr
  · rw [min_eq_right hx.le] at hr
    rw [← h.symm.chart hx, ← h.symm.chart hx]
    exact (hm.side_eq true hr).symm

open MvPolynomial in
private theorem widen (hm : M.Valid) {S : Set Var} (hs : M.active y ⊆ S)
    {P : Poly p Var} {l} (hu : Uses (M.chartSide y true l P) S) :
    Uses (M.chart y l P) S := by
  rw [← hm.lower.from_chartSide (t := y) (b := true) (l := l) P]
  apply Uses.map (f := (M.chart y l).comp (M.fromSide y true l)) hu
  intro o ho
  rw [AlgHom.comp_apply, Osc.fromSide_X]
  by_cases ha : o ∈ M.active y
  · exact ((hm.good_false.live_coord ha true).here l).mono hs
  have hc : M.coord y true o l = M.coord y false o l := by
    by_cases e : y = (M.port o).cut
    · subst y
      have hx : o ∉ M.dom := fun h ↦ ha ⟨h,(hm.good o h).active⟩
      rw [Osc.coord_outside hx,Osc.coord_outside hx]
    · rw [Osc.coord_eq_of_ne e true false]
  rw [hc,hm.lower.chart_coord]
  simpa using ho

theorem Hop.uses (h : Hop M x y) (hm : M.Valid) {l} {P : Poly p Var}
    (hu : M.Here x l P) :
    Uses (M.chart y l P) (M.active y ∪ bank M x y) := by
  rcases lt_or_gt_of_ne h.1 with hx|hx
  · rw [← h.chart hx]
    exact (hm.chartSide_uses hu).mono h.active
  · apply widen hm Set.subset_union_left
    rw [h.symm.chart hx]
    exact Uses.mono hu h.active

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
