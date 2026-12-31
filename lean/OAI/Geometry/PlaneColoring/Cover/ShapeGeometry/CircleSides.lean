module

public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircularCap

/-!
# Sides of circles

Also general topology conveniences.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

section Connected
variable {X : Type*} [TopologicalSpace X] {C A : Set X}

lemma switch_loc (hc : IsPreconnected C) (h : (C ∩ A).Nonempty)
    (h' : (C \ A).Nonempty) :
    ∃ x ∈ C, (∃ᶠ y in 𝓝 x, y ∈ C ∩ A) ∧ ∃ᶠ y in 𝓝 x, y ∈ C \ A := by
  have sub : C ⊆ closure (C ∩ A) ∪ closure (C \ A) := by
    intro x hx
    by_cases p : x ∈ A
    · exact .inl (subset_closure ⟨hx,p⟩)
    · exact .inr (subset_closure ⟨hx,p⟩)
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  obtain ⟨x,hx,h₁,h₂⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure sub
    ⟨_,ha.1,subset_closure ha⟩ ⟨_,hb.1,subset_closure hb⟩
  exact ⟨x,hx,mem_closure_iff_frequently.mp h₁,mem_closure_iff_frequently.mp h₂⟩

lemma propagate (hc : IsPreconnected C) (h : (C ∩ A).Nonempty) (ha : IsClosed A)
    (hf : ∀ x ∈ C, x ∈ A → ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ A) : C ⊆ A := by
  intro z hz
  by_contra g
  obtain ⟨x,hx,h₁,h₂⟩ := switch_loc hc h ⟨z,hz,g⟩
  have hax := closure_minimal inter_subset_right ha (mem_closure_iff_frequently.mpr h₁)
  exact h₂ ((hf x hx hax).mono fun _ p q => q.2 (p q.1))

lemma switch_front (hc : IsPreconnected C) (h : (C ∩ A).Nonempty)
    (h' : (C \ A).Nonempty) : (C ∩ frontier A).Nonempty := by
  obtain ⟨x,hx,h₁,h₂⟩ := switch_loc hc h h'
  exact ⟨x,hx,mem_closure_iff_frequently.mpr (h₁.mono fun _ => And.right),
    fun g => h₂ ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp g)).mono
      fun _ p q => q.2 p)⟩
end Connected

section Extrema
variable {K : Set ℂ} {x : ℂ} {r : ℝ}

lemma le_of_front (hk : IsCompact K) (h : ∀ y ∈ frontier K, dist x y ≤ r) :
    ∀ y ∈ K, dist x y ≤ r := by
  intro y hy
  obtain ⟨z,hz,m⟩ := hk.exists_isMaxOn ⟨y,hy⟩ (continuous_const.dist
    continuous_id : Continuous (dist x)).continuousOn
  refine (m hy).trans (h _ ⟨subset_closure hz, ?_⟩)
  have sub : K ⊆ Metric.closedBall x (dist x z) :=
    fun w hw => Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le (m hw))
  have := interior_mono sub
  rw [interior_closedBall'] at this
  exact fun hz => (Metric.mem_ball.mp (this hz)).ne (dist_comm ..)

lemma ge_of_front (hk : IsCompact K) (hx : x ∉ interior K)
    (h : ∀ y ∈ frontier K, r ≤ dist x y) : ∀ y ∈ K, r ≤ dist x y := by
  intro y hy
  obtain ⟨z,hz,m⟩ := hk.exists_isMinOn ⟨y,hy⟩ (continuous_const.dist
    continuous_id : Continuous (dist x)).continuousOn
  refine (h _ ⟨subset_closure hz, ?_⟩).trans (m hy)
  by_cases e : x = z
  · exact e ▸ hx
  have sub : K ⊆ (Metric.ball x (dist x z))ᶜ :=
    fun w hw => fun hh => (m hw).not_gt ((dist_comm _ _).trans_lt hh)
  have := interior_mono sub
  rw [interior_compl, closure_ball _ (dist_ne_zero.mpr e)] at this
  exact fun hz => this hz (Metric.mem_closedBall.mpr (dist_comm _ _).le)
end Extrema

def side (x : ℂ) (i : Bool) : Set ℂ :=
  if i then {z | dist z x < 1} else {z | 1 < dist z x}

variable {x y z : ℂ} {i : Bool}

lemma side_compl : (side x i)ᶜ = closedSide x (!i) := by
  cases i <;> ext <;> simp [side, closedSide]

lemma interior_side : interior (closedSide x i) = side x i := by
  cases i
  · rw [show closedSide x false = (Metric.ball x 1)ᶜ from side_compl (i := true) |>.symm,
      interior_compl, closure_ball _ one_ne_zero]
    exact compl_eq_comm.mp (side_compl (i := false))
  · exact interior_closedBall _ one_ne_zero

lemma open_side : IsOpen (side x i) := interior_side ▸ isOpen_interior

lemma side_sub : side x i ⊆ closedSide x i :=
  interior_side ▸ interior_subset

lemma side_eventually (hy : y ∈ side x i) :
    ∀ᶠ z in 𝓝 y, z ∈ closedSide x i :=
  mem_interior_iff_mem_nhds.mp (interior_side.symm ▸ hy)

lemma side_iff : y ∈ side x i ↔ y ∈ closedSide x i ∧ dist y x ≠ 1 := by
  cases i
  · change 1 < dist y x ↔ _; rw [ne_comm]; exact lt_iff_le_and_ne
  · change dist y x < 1 ↔ _; exact lt_iff_le_and_ne

lemma side_ne (hy : y ∈ side x i) : dist y x ≠ 1 :=
  (side_iff.mp hy).2

lemma side_eq (hy : dist y x = 1) : y ∈ closedSide x i := by
  cases i
  · exact hy.ge
  · exact hy.le

lemma cap_side {p q r : ℝ} (hne : x ≠ y) (hd : dist x y ≤ 1)
    (hp : x + ray p ∈ closedSide y i) (hr : x + ray r ∈ closedSide y i)
    (hpq : p < q) (hqr : q < r) (len : r - p < 1) :
    x + ray q ∈ side y i := by
  cases i
  · exact cap_exterior hne hd hpq hqr len hp hr
  · exact (middle_mk x hpq hqr (by linarith only [len])).disk hne hp hr

lemma body_side {a : ShortArc} (hne : x ≠ y) (hd : dist x y ≤ 1)
    (h : ∀ b, a.tip x b ∈ closedSide y i) (hz : z ∈ a.body x) :
    z ∈ side y i := by
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz
  have l : a.stop - a.start < 1 := by unfold ShortArc.stop; linarith only [a.short]
  exact cap_side hne hd (h false) (h true) ht ht' l

lemma trace_side {a : ShortArc} (hne : x ≠ y) (hd : dist x y ≤ 1)
    (h : ∀ b, a.tip x b ∈ closedSide y i) (hz : z ∈ a.trace x) :
    z ∈ closedSide y i := by
  rcases a.body_or_tip hz with g|⟨b,rfl⟩
  · exact side_sub (body_side hne hd h g)
  · exact h b

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
