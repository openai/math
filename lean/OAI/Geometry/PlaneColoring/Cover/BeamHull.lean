module

public import OAI.Geometry.PlaneColoring.Cover.BeamTangents

/-!
# Short arcs and tangent hulls
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {u v l r m : ℝ}

theorem close_angle (s t : ℝ) : ∃ u, |u - s| ≤ 3 ∧ ray u = ray t := by
  obtain ⟨u, ⟨hu, hu'⟩, h⟩ := exists_ray_eq_Ico (s - 3) (norm_ray t)
  exact ⟨_, abs_le.mpr ⟨by linarith, by linarith⟩, h⟩

theorem shift_ray_eq {s t : ℝ} (h : ray s = ray t) (u : ℝ) : ray (u + (s - t)) = ray u := by
  obtain ⟨n, hn⟩ := ray_eq_ray_iff.mp h
  rw [show s - t = n * (6:ℝ) by linarith, ray_add_int_mul]

theorem short_gap_eq {l r s t : ℝ}
    (h : |r - l| < 3) (h' : |t - s| ≤ 3)
    (hl : ray l = ray s) (hr : ray r = ray t) : r - l = t - s :=
  ray_inj (abs_lt.mpr (by rw [abs_lt] at h; rw [abs_le] at h'; constructor <;> linarith))
    (by rw [ray_sub, ray_sub, hr, hl])

theorem dot_lift (h : 0 ≤ ⟪ray t, ray s⟫_ℝ) : ∃ u, |u - s| ≤ 3/2 ∧ ray u = ray t := by
  obtain ⟨u, hu, he⟩ := close_angle s t
  rw [← he, ← not_lt, inner_ray_neg hu, not_lt] at h
  exact ⟨u, h, he⟩

theorem dot_short {l r t : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (hl : l ≤ t) (hr : t ≤ r) (hlr : r < l + 3)
    (h : 0 ≤ ⟪ray l, z⟫_ℝ) (h' : 0 ≤ ⟪ray r, z⟫_ℝ) :
    0 ≤ ⟪ray t, z⟫_ℝ ∧ (l < t → t < r → 0 < ⟪ray t, z⟫_ℝ) := by
  rcases hl.eq_or_lt with rfl | hlt
  · exact ⟨h, fun h => (lt_irrefl _ h).elim⟩
  rcases hr.eq_or_lt with rfl | htr
  · exact ⟨h', fun _ h => (lt_irrefl _ h).elim⟩
  suffices 0 < ⟪ray t, z⟫_ℝ from ⟨this.le, fun _ _ => this⟩
  obtain ⟨s, rfl⟩ := exists_ray_eq hz
  obtain ⟨u, hu, eu⟩ := dot_lift h
  obtain ⟨v, hv, ev⟩ := dot_lift h'
  rw [abs_le] at hu hv
  have he := short_gap_eq (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩) eu.symm ev.symm
  have ha : |t + (u - l) - s| < 3/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← shift_ray_eq eu t, inner_ray_pos (ha.le.trans (by norm_num))]
  exact ha

theorem Hull.dot_pos (ht : H.Hull x a t) (hz : ‖z‖ = 1)
    (h : ∀ s, H.Tangent x a s → 0 < ⟪ray s, z⟫_ℝ) :
    0 < ⟪ray t, z⟫_ℝ := by
  obtain ⟨l,r,h₁,h₂,hl,hr,hlr⟩ := ht
  rcases hl.eq_or_lt with rfl | hlt
  · exact h _ h₁
  rcases hr.eq_or_lt with rfl | htr
  · exact h _ h₂
  exact (dot_short hz hl hr hlr (h _ h₁).le (h _ h₂).le).2 hlt htr

theorem Pointed.tame (h : H.Pointed x a) : H.Tame x a := by
  obtain ⟨ha, c, hc⟩ := h
  exact ⟨ha, c, fun t ht => (hc t ht).le⟩

theorem Pointed.short (h : H.Pointed x a) (hs : H.Hull x a s) (ht : H.Hull x a t) :
    ray s ≠ -ray t := by
  intro hn
  obtain ⟨-, c, hc⟩ := h
  have hc : ∀ s, H.Tangent x a s → 0 < ⟪ray s, ray c⟫_ℝ :=
    fun s hs => by rw [real_inner_comm]; exact hc s hs
  have hs := hs.dot_pos (norm_ray c) hc
  rw [hn, inner_neg_left] at hs
  exact (ht.dot_pos (norm_ray c) hc).asymm (neg_pos.mp hs)

theorem Tangent.hull (h : H.Tangent x a t) : H.Hull x a t :=
  ⟨_, _, h, h, le_rfl, le_rfl, by linarith⟩

theorem ThroughTangent.hull (h : H.ThroughTangent x a t) : H.ThroughHull x a t :=
  ⟨_, _, h, h, le_rfl, le_rfl, by linarith⟩

theorem ThroughHull.hull (h : H.ThroughHull x a t) : H.Hull x a t := by
  obtain ⟨l,r,h₁,h₂,hs⟩ := h
  exact ⟨l,r,h₁.tangent,h₂.tangent,hs⟩

private def hull (P : ℝ → Prop) (t : ℝ) : Prop :=
  ∃ l r, P l ∧ P r ∧ l ≤ t ∧ t ≤ r ∧ r < l + 3

private theorem hull_congr {P : ℝ → Prop} (hp : ∀ {s t}, P s → ray s = ray t → P t)
    (h : hull P s) (e : ray s = ray t) : hull P t := by
  obtain ⟨l,r,h₁,h₂,hl,hr,hlr⟩ := h
  exact ⟨_, _, hp h₁ (shift_ray_eq e.symm _).symm, hp h₂ (shift_ray_eq e.symm _).symm,
    by linarith, by linarith, by linarith⟩

theorem Hull.congr (h : H.Hull x a s) (e : ray s = ray t) : H.Hull x a t :=
  hull_congr Tangent.congr h e

theorem ThroughHull.congr (h : H.ThroughHull x a s) (e : ray s = ray t) :
    H.ThroughHull x a t :=
  hull_congr ThroughTangent.congr h e

private theorem exists_short_arc_bounds {P : ℝ → Prop}
    (hp : ∀ {s t}, P s → ray s = ray t → P t)
    (hc : IsClosed {s | P s}) (hne : ∃ s, P s)
    (hd : ∃ c, ∀ s, P s → 0 < ⟪ray c, ray s⟫_ℝ) :
    ∃ l r, P l ∧ P r ∧ l ≤ r ∧ r < l + 3 ∧
      ∀ t, hull P t ↔ ∃ s ∈ Icc l r, ray s = ray t := by
  obtain ⟨c, hd⟩ := hd
  let K := Icc (c-3) (c+3) ∩ {s | P s}
  have hcK : IsCompact K := isCompact_Icc.inter_right hc
  have hw {s} (hs : P s) : ∃ u ∈ K, ray u = ray s := by
    obtain ⟨u, hu, eu⟩ := close_angle c s
    rw [abs_le] at hu
    exact ⟨u, ⟨⟨by linarith, by linarith⟩, hp hs eu.symm⟩, eu⟩
  have hk : K.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨u, hu, -⟩ := hw hs
    exact ⟨u, hu⟩
  obtain ⟨l, hl, hlo⟩ := hcK.exists_isMinOn hk continuousOn_id
  obtain ⟨r, hr, hhi⟩ := hcK.exists_isMaxOn hk continuousOn_id
  have hd' {s} (hs : s ∈ K) : -(3/2) < c - s ∧ c - s < 3/2 := by
    obtain ⟨⟨h₁,h₂⟩, h₃⟩ := hs
    exact abs_lt.mp ((inner_ray_pos (abs_le.mpr ⟨by linarith, by linarith⟩)).mp (hd s h₃))
  have short : r < l + 3 := by linarith [(hd' hl).2, (hd' hr).1]
  refine ⟨l, r, hl.2, hr.2, hlo hr, short, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨s,z,hs,hz,hs',hz',hsz⟩
    obtain ⟨u, hu, eu⟩ := hw hs
    obtain ⟨v, hv, ev⟩ := hw hz
    have hdu := hd' hu
    have hdv := hd' hv
    have he := short_gap_eq (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) eu.symm ev.symm
    have hlu : l ≤ u := hlo hu
    have hvr : v ≤ r := hhi hv
    exact ⟨t + (u - s), ⟨by linarith, by linarith⟩, shift_ray_eq eu t⟩
  · rintro ⟨s, ⟨hs, hs'⟩, es⟩
    exact hull_congr hp ⟨l, r, hl.2, hr.2, hs, hs', short⟩ es

theorem Pointed.hull_bounds (h : H.Pointed x a) :
    ∃ l r, H.Tangent x a l ∧ H.Tangent x a r ∧ l ≤ r ∧ r < l + 3 ∧
      ∀ t, H.Hull x a t ↔ ∃ s ∈ Icc l r, ray s = ray t :=
  exists_short_arc_bounds Tangent.congr (isClosed_tangent ..) (tangent_of_mem h.1) h.2

theorem Pointed.throughHull_bounds (h : H.Pointed x a) (ha : H.Through x a) :
    ∃ l r, H.ThroughTangent x a l ∧ H.ThroughTangent x a r ∧ l ≤ r ∧ r < l + 3 ∧
      ∀ t, H.ThroughHull x a t ↔ ∃ s ∈ Icc l r, ray s = ray t := by
  obtain ⟨c, hc⟩ := h.2
  exact exists_short_arc_bounds ThroughTangent.congr (isClosed_throughTangent ..) ha
    ⟨c, fun t ht => hc t ht.tangent⟩

theorem orthogonal_pair (h : ⟪ray t, ray s⟫_ℝ = 0) :
    ray t = ray (s + 3/2) ∨ ray t = -ray (s + 3/2) := by
  obtain ⟨u, hu, eu⟩ := close_angle s t
  rw [← eu] at h ⊢
  have he : |u - s| = 3/2 :=
    le_antisymm (not_lt.mp (by rw [← inner_ray_neg hu, h]; exact lt_irrefl _))
      (not_lt.mp (by rw [← inner_ray_pos hu, h]; exact lt_irrefl _))
  rcases abs_cases (u - s) with h' | h'
  · left; congr 1; linarith
  · right; rw [← ray_sub_three]; congr 1; linarith

theorem parallel_of_orth (hz : ‖z‖ = 1)
    (ht : ⟪ray t, z⟫_ℝ = 0) (hs : ⟪ray s, z⟫_ℝ = 0) :
    ray t = ray s ∨ ray t = -ray s := by
  obtain ⟨u, rfl⟩ := exists_ray_eq hz
  rcases orthogonal_pair ht with h|h <;>
    rcases orthogonal_pair hs with h'|h' <;> simp [h, h']

theorem avoid_orth (t : ℝ) (hz : ‖z‖ = 1) :
    ∀ᶠ s in 𝓝[≠] t, ⟪ray s, z⟫_ℝ ≠ 0 := by
  obtain ⟨u, rfl⟩ := exists_ray_eq hz
  filter_upwards [eventually_ray_ne t (ray (u+3/2)), eventually_ray_ne t (-ray (u+3/2))] with s h h' he
  exact (orthogonal_pair he).elim h h'

end OAI.Geometry.PlaneColoring.Cover
