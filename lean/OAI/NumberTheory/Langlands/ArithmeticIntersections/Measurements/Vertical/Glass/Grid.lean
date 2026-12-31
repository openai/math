module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Hop

/-!
A discrete maximum principle on a vertical grid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

/-- Two-point interpolation weights. -/
structure Weights where
  w : Bool → ℝ
  pos (b) : 0 < w b
  sum : (∑ᶠ b, w b) = 1

namespace Weights

def mean (W : Weights) (f : Bool → ℝ) := ∑ᶠ b, W.w b * f b

def mix (W : Weights) (f : Bool → EReal) := ∑ᶠ b, ↑(W.w b) * f b

theorem mean_const (W : Weights) (a) : W.mean (fun _ ↦ a) = a := by
  rw [mean,finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,W.sum,one_mul]

theorem exists_mean {f : Bool → ℝ} {a} (hl : f false < a) (hr : a < f true) :
    ∃ W : Weights, W.mean f = a := by
  let d := f true - f false
  have hd : 0 < d := sub_pos.mpr (hl.trans hr)
  let w : Bool → ℝ := fun b ↦ (if b then a - f false else f true - a) / d
  have pos (b) : 0 < w b := div_pos (by split <;> linarith) hd
  refine ⟨⟨w, pos, ?_⟩, ?_⟩
  · simp [finsum_eq_sum_of_fintype,w]
    field_simp
    unfold d
    ring
  · simp [mean,finsum_eq_sum_of_fintype,w]
    field_simp
    unfold d
    ring

variable (W : Weights) {f g : Bool → EReal}

theorem mix_coe (x : Bool → ℝ) : W.mix (fun b ↦ ↑(x b)) = ↑(W.mean x) := by
  simp [mix,mean,finsum_eq_sum_of_fintype]

theorem mix_mono (h : ∀ b, f b ≤ g b) : W.mix f ≤ W.mix g := by
  simp only [mix,finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h b)
    (EReal.coe_nonneg.mpr (W.pos b).le)

theorem mix_le {d} (h : ∀ b, f b ≤ d) : W.mix f ≤ d := by
  by_contra! h₀
  obtain ⟨x,x₁,x₂⟩ := EReal.exists_between_coe_real h₀
  have h' := W.mix_mono fun b ↦ (h b).trans x₁.le
  rw [W.mix_coe,W.mean_const] at h'
  exact x₂.not_ge h'

theorem mix_lt {d} (hd : d < ⊤) (h : ∀ b, f b ≤ d) (b) (hb : f b < d) :
    W.mix f < d := by
  cases d with
  | bot => exact (not_lt_bot hb).elim
  | top => exact (lt_irrefl _ hd).elim
  | coe x =>
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hb
    let r i := if i = b then y else x
    have hr i : f i ≤ (↑(r i) : EReal) := by
      dsimp only [r]
      split
      · subst i
        exact hy.le
      · exact h i
    apply lt_of_le_of_lt (W.mix_mono hr)
    rw [W.mix_coe,EReal.coe_lt_coe_iff, ← W.mean_const x]
    rw [EReal.coe_lt_coe_iff] at hy'
    simp only [mean,finsum_eq_sum_of_fintype]
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (W.pos i).le)
      ⟨b,Finset.mem_univ _,mul_lt_mul_of_pos_left (by simpa [r]) (W.pos b)⟩
    dsimp only [r]; split
    · exact hy'.le
    · exact le_rfl

end Weights

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable {M : Osc p L}

/-- All events, plus markers right of the cuts. -/
structure Grid (M : Osc p L) where
  nodes : Finset ℝ
  covers : events M ⊆ nodes

namespace Grid

variable (g : Grid M)

/-- Successor node. -/
def after (x : ℝ) : ℝ :=
  if h : (g.nodes.filter (x < ·)).Nonempty then (g.nodes.filter (x < ·)).min' h else x

theorem after_spec {x y} (hy : y ∈ g.nodes) (hlt : x < y) :
    g.after x ∈ g.nodes ∧ x < g.after x ∧ g.after x ≤ y := by
  have h : y ∈ g.nodes.filter (x < ·) := Finset.mem_filter.mpr ⟨hy,hlt⟩
  have ne : (g.nodes.filter (x < ·)).Nonempty := ⟨_,h⟩
  rw [after,dite_eq_left ne]
  have hh := Finset.mem_filter.mp (Finset.min'_mem _ ne)
  exact ⟨hh.1,hh.2,Finset.min'_le _ _ h⟩

/-- Undirected adjacency. -/
def Adj (x y : ℝ) : Prop := x ≠ y ∧ g.after (min x y) = max x y

theorem hop {x y} (h : g.Adj x y) : Hop M x y := by
  refine ⟨h.1, fun z hz ↦ or_iff_not_imp_left.mpr fun hn ↦ ?_⟩
  rw [← h.2]
  exact (g.after_spec (g.covers hz) (not_le.mp hn)).2.2

/-- A node with active variables has neighbors on both sides of it. -/
theorem neighbors {x} (hx : x ∈ g.nodes) (ha : (M.active x).Nonempty) :
    ∃ y : Bool → ℝ, y false < x ∧ x < y true ∧
      ∀ b, y b ∈ g.nodes ∧ g.Adj x (y b) := by
  obtain ⟨o,ho,hl,hr⟩ := ha
  have ne : (g.nodes.filter (· < x)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨g.covers (lo_event M ho),hl⟩⟩
  obtain ⟨hn,hn'⟩ := Finset.mem_filter.mp (Finset.max'_mem _ ne)
  let u := (g.nodes.filter (· < x)).max' ne
  have eq : g.after u = x := by
    obtain ⟨mn,lt,le⟩ := g.after_spec hx hn'
    refine le.eq_or_lt.resolve_right fun hh ↦ lt.not_ge ?_
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨mn,hh⟩)
  obtain ⟨mn,lt,_⟩ := g.after_spec (g.covers (hi_event M ho)) hr
  refine ⟨fun b ↦ if b then g.after x else u,hn',lt,?_⟩
  intro b
  cases b
  · change u ∈ _ ∧ g.Adj x u
    exact ⟨hn,hn'.ne',by rw [min_eq_right hn'.le,max_eq_left hn'.le]; exact eq⟩
  · exact ⟨mn,lt.ne,by simp [lt.le]⟩

theorem maximum (F : ℝ → EReal) (C : EReal)
    (finite : ∀ x, F x < ⊤)
    (outer : ∀ x, M.active x = ∅ → F x ≤ C)
    (step : ∀ (x) (W : Weights) (y : Bool → ℝ), W.mean y = x →
      (∀ b, g.Adj x (y b)) → F x ≤ W.mix (F ∘ y))
    {x} (hx : x ∈ g.nodes) : F x ≤ C := by
  obtain ⟨a,ha,hF⟩ := g.nodes.exists_max_image F ⟨x,hx⟩
  let s := g.nodes.filter (fun v ↦ F a ≤ F v)
  have ns : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl⟩⟩
  let b := s.max' ns
  obtain ⟨hb,hba⟩ := Finset.mem_filter.mp (s.max'_mem ns)
  apply (hF _ hx).trans
  rcases Set.eq_empty_or_nonempty (M.active b) with he|hm
  · exact hba.trans (outer _ he)
  obtain ⟨y,yl,yr,hy⟩ := g.neighbors hb hm
  obtain ⟨W,hw⟩ := Weights.exists_mean yl yr
  have h := step b W y hw (fun i ↦ (hy i).2)
  have hh : F (y true) < F a := lt_of_not_ge fun ge ↦ yr.not_ge
    (s.le_max' _ (Finset.mem_filter.mpr ⟨(hy true).1,ge⟩))
  exact ((W.mix_lt (f := F ∘ y) (finite a) (fun i ↦ hF _ (hy i).1) true hh).not_ge
    (hba.trans h)).elim

theorem exists_fine (M : Osc p L) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Grid M, x ∈ g.nodes ∧ ∀ y ∈ cuts M, y < g.after y ∧ g.after y ≤ y + δ := by
  let g : Grid M := ⟨insert x (events M ∪ (cuts M).image (·+δ)), by
    intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)⟩
  refine ⟨g,Finset.mem_insert_self ..,?_⟩
  intro y hy
  have h : y+δ ∈ g.nodes := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  exact (g.after_spec h (lt_add_of_pos_right _ hδ)).2

end Grid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
