module

public import OAI.Geometry.PlaneColoring.AlgebraicSkeleton
public import OAI.Geometry.PlaneColoring.Voices.Gate.Pattern

/-!
# Fan and cyclic motion at a skeleton center
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

variable {c v w : S.V} {i j : Fin 6} {g : Gate}

lemma fan_colors (hc : S.Center c) (hv : S.Adj c v) :
    S.colors (S.fan c v) = {S.color c, S.color v, S.color (S.turn c v)} := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton, S.mem_colors, S.fan_inc hc hv,
    or_and_right, exists_or, exists_eq_left]
  exact or_congr eq_comm (or_congr eq_comm eq_comm)

lemma fan_center_inc (hc : S.Center c) (hv : S.Adj c v) : S.Inc (S.fan c v) c :=
  (S.fan_inc hc hv).mpr (.inl rfl)

lemma fan_tip_inc (hc : S.Center c) (hv : S.Adj c v) : S.Inc (S.fan c v) v :=
  (S.fan_inc hc hv).mpr (.inr (.inl rfl))

lemma fan_next_inc (hc : S.Center c) (hv : S.Adj c v) : S.Inc (S.fan c v) (S.turn c v) :=
  (S.fan_inc hc hv).mpr (.inr (.inr rfl))

lemma tip_cases (hc : S.Center c) (hv : S.Adj c v) (hw : S.Inc (S.fan c v) w)
    (hne : S.color c ≠ S.color w) : w = v ∨ w = S.turn c v := by
  rcases (S.fan_inc hc hv).mp hw with rfl | h
  · exact False.elim (hne rfl)
  · exact h

lemma fan_tip_unique {f} (hc : S.Center c) (hi : S.Inc f c)
    (hv : S.Inc f v) (hw : S.Inc f w) (he : S.color v = S.color w) (hn : S.color c ≠ S.color w) :
    v = w := by
  obtain ⟨u, hu, rfl⟩ := S.is_fan hc hi
  have hne := S.adj_color (S.turn_neighbor hc hu)
  rcases S.tip_cases hc hu hv (he.symm ▸ hn) with rfl|rfl <;>
    rcases S.tip_cases hc hu hw hn with rfl|rfl
  · rfl
  · exact (hne he).elim
  · exact (hne he.symm).elim
  · rfl

lemma prev_adj : S.Adj c ((S.turn c).symm v) ↔ S.Adj c v := by
  rw [← S.turn_adj, Equiv.apply_symm_apply]

lemma prev_color (hc : S.Center c) (hv : S.Adj c v) (hw : S.Adj c w) :
    S.color ((S.turn c).symm v) = S.color ((S.turn c).symm w) ↔ S.color v = S.color w := by
  rw [← S.turn_color hc (S.prev_adj.mpr hv) (S.prev_adj.mpr hw),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- At a center, color `i` leads to color `j` by a forward turn. -/
def Forward (c : S.V) (i j : Fin 6) : Prop :=
  ∃ v, S.Adj c v ∧ S.color v = i ∧ S.color (S.turn c v) = j

lemma not_forward_swap (hc : S.Center c) (h : S.Forward c i j) : ¬S.Forward c j i := by
  obtain ⟨v, hv, rfl, rfl⟩ := h
  rintro ⟨w, hw, h₁, h₂⟩
  exact S.turn_two hc hv (h₂.symm.trans ((S.turn_color hc hw (S.turn_adj.mpr hv)).mpr h₁))

/-- Slot motion for a turn from target `i` to target `j` (arbitrarily use
negative turn at centers whose link doesn't pair those colors). -/
def motion (c : S.V) (i j : Fin 6) : Equiv.Perm S.V :=
  if S.Forward c i j then S.turn c else (S.turn c).symm

lemma motion_adj : S.Adj c (S.motion c i j v) ↔ S.Adj c v := by
  unfold motion; split
  · exact S.turn_adj
  · exact S.prev_adj

@[simp] lemma motion_self : S.motion c i j c = c := by
  have h := S.turn_fixed (c:=c) (v:=c) (fun h => S.adj_color h rfl)
  unfold motion; split
  · exact h
  · exact (S.turn c).symm_apply_eq.mpr h.symm

lemma motion_color (hc : S.Center c) (hv : S.Adj c v) (hw : S.Adj c w) :
    S.color (S.motion c i j v) = S.color (S.motion c i j w) ↔ S.color v = S.color w := by
  unfold motion; split
  · exact S.turn_color hc hv hw
  · exact S.prev_color hc hv hw

lemma opp_motion : S.opp c (S.motion c i j v) = S.motion c i j (S.opp c v) := by
  unfold motion; split
  · exact S.opp_turn _ _
  · apply (S.turn c).injective
    rw [← S.opp_turn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma motion_next (hv : S.Adj c v) :
    S.motion c (S.color v) (S.color (S.turn c v)) v = S.turn c v := by
  rw [motion, ite_eq_left]
  exact ⟨v, hv, rfl, rfl⟩

lemma motion_prev (hc : S.Center c) (hv : S.Adj c v) :
    S.motion c (S.color (S.turn c v)) (S.color v) (S.turn c v) = v := by
  rw [motion, ite_eq_right, Equiv.symm_apply_apply]
  exact S.not_forward_swap hc ⟨v, hv, rfl, rfl⟩

lemma motion_face {f} (hc : S.Center c) (hi : S.Inc f c)
    (hv : S.Inc f v) (hw : S.Inc f w)
    (hcv : S.color c ≠ S.color v) (hcw : S.color c ≠ S.color w) (hvw : S.color v ≠ S.color w) :
    S.motion c (S.color v) (S.color w) v = w := by
  obtain ⟨u, hu, rfl⟩ := S.is_fan hc hi
  rcases S.tip_cases hc hu hv hcv with rfl|rfl <;> rcases S.tip_cases hc hu hw hcw with rfl|rfl
  · exact (hvw rfl).elim
  · exact S.motion_next hu
  · exact S.motion_prev hc hu
  · exact (hvw rfl).elim

lemma center_face_adj {f} (hc : S.Center c) (hi : S.Inc f c)
    (hv : S.Inc f v) (hcv : S.color c ≠ S.color v) : S.Adj c v := by
  obtain ⟨u, hu, rfl⟩ := S.is_fan hc hi
  rcases S.tip_cases hc hu hv hcv with rfl|rfl
  · exact hu
  · exact S.turn_adj.mpr hu

/-- A face at one tip is replicated, with the same colors, at any same-color tip. -/
lemma replicate_tip {f} (hc : S.Center c) (hi : S.Inc f c)
    (hv : S.Adj c v) (hm : S.color v ∈ S.colors f) :
    ∃ f', S.Inc f' c ∧ S.Inc f' v ∧ S.colors f' = S.colors f := by
  obtain ⟨u, hu, rfl⟩ := S.is_fan hc hi
  rw [S.fan_colors hc hu] at hm ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h|h|h
  · exact (S.adj_color hv h.symm).elim
  · refine ⟨_, S.fan_center_inc hc hv, S.fan_tip_inc hc hv, ?_⟩
    rw [S.fan_colors hc hv, h, (S.turn_color hc hv hu).mpr h]
  · have ha := S.prev_adj.mpr hv
    have ht : S.color (S.turn c ((S.turn c).symm v)) = S.color (S.turn c u) := by
      rwa [Equiv.apply_symm_apply]
    refine ⟨_, S.fan_center_inc hc ha, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using S.fan_next_inc hc ha
    rw [S.fan_colors hc ha, ht, (S.turn_color hc ha hu).mp ht]

/-- No bad triple at this vertex, relative to the current gate frame. -/
def Coherent (g : Gate) (v : S.V) : Prop :=
  ∀ f, S.Inc f v → ¬ g.Bad (S.colors f)

lemma coherent_shift (k) : S.Coherent (g.shift k) c ↔ S.Coherent g c := by
  simp only [Coherent, g.shift_bad]

lemma coherent_center (hc : S.Center c) (he : S.color c = g.base) :
    S.Coherent g c ↔
      ∀ v, S.Adj c v → Skel.Cons g.link (S.color v) (S.color (S.turn c v)) := by
  constructor
  · intro h v hv
    have hf := h _ (S.fan_center_inc hc hv)
    obtain ⟨k, hk⟩ := g.exists_link (c:=S.color v) (by rw [← he]; exact (S.adj_color hv).symm)
    have hl : S.color v = (g.shift k).link 0 := by rw [g.shift_link, add_zero, hk]
    rw [S.fan_colors hc hv, hl, he, ← g.shift_bad k] at hf
    have hn : S.color (S.turn c v) ≠ g.base := by
      rw [← he]; exact (S.adj_color (S.turn_adj.mpr hv)).symm
    have hn' : S.color (S.turn c v) ≠ (g.shift k).link 0 := by
      rw [← hl]; exact (S.adj_color (S.turn_neighbor hc hv)).symm
    rcases (g.shift k).tri_or_bad _ hn hn' with he'|he'|he'
    · exact ⟨k, .inl ⟨hk.symm, he'⟩⟩
    · refine ⟨k+4, .inr ⟨he', ?_⟩⟩
      rw [add_assoc]; exact hl
    · exact (hf he').elim
  · intro h f hf
    obtain ⟨v, hv, rfl⟩ := S.is_fan hc hf
    obtain ⟨k, hk⟩ := h v hv
    have hn := (g.shift k).not_bad_tri plus
    simp only [Gate.tri, g.shift_bad, g.shift_base, g.shift_link, add_zero] at hn
    rw [S.fan_colors hc hv, he]
    rcases hk with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
    · rwa [h₁,h₂]
    · rwa [h₁,h₂, Finset.pair_comm]

private lemma cons_zero {g : Gate} {i} (h : Skel.Cons g.link (g.link 0) i) :
    i = g.link 1 ∨ i = g.link 4 := by
  rcases h with ⟨k, ⟨he,hi⟩|⟨hi,he⟩⟩
  · have := g.inj he
    rw [← this] at hi
    exact .inl hi
  · have : (4 : Fin 5)+1 = k+1 := g.inj he
    rw [← add_right_cancel this] at hi
    exact .inr hi

private lemma cons_symm {l i j} (h : Skel.Cons l i j) : Skel.Cons l j i := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.symm⟩

lemma next_options (hc : S.Center c) (he : S.color c = g.base)
    (hh : S.Coherent g c) (hv : S.Adj c v) (hl : S.color v = g.link 0) :
    S.color (S.turn c v) = g.link 1 ∨ S.color (S.turn c v) = g.link 4 := by
  have h := (S.coherent_center hc he).mp hh v hv
  rw [hl] at h
  exact cons_zero h

lemma touches_next (hc : S.Center c) (he : S.color c = g.base)
    (hh : S.Coherent g c) (hv : S.Adj c v) (hl : S.color v = g.link 0) :
    S.color (S.turn c v) = g.link 1 ∨ S.color ((S.turn c).symm v) = g.link 1 := by
  rcases S.next_options hc he hh hv hl with hv' | hv'
  · exact .inl hv'
  have ha := S.prev_adj.mpr hv
  have h := (S.coherent_center hc he).mp hh _ ha
  rw [Equiv.apply_symm_apply, hl] at h
  rcases cons_zero (cons_symm h) with h | h
  · exact .inr h
  exfalso
  apply S.turn_two hc ha
  rw [Equiv.apply_symm_apply, h, hv']

lemma motion_next_color (hc : S.Center c) (he : S.color c = g.base)
    (hh : S.Coherent g c) (hv : S.Adj c v) (hl : S.color v = g.link 0) :
    S.color (S.motion c (g.link 0) (g.link 1) v) = g.link 1 := by
  rcases S.touches_next hc he hh hv hl with h|h
  · rw [← hl, ← h, S.motion_next hv]
  · have hm := S.motion_prev hc (S.prev_adj.mpr hv)
    rw [Equiv.apply_symm_apply, h, hl] at hm
    rwa [hm]

def sign (g : Gate) (c : S.V) : ℚ :=
  if S.Forward c (g.link 0) (g.link 1) then 1 else -1

lemma sign_cases (g c) : S.sign g c = 1 ∨ S.sign g c = -1 := by
  unfold sign
  split
  · left; rfl
  · right; rfl

private def fanPlus (g : Gate) (c v : S.V) : S.F :=
  if S.Forward c (g.link 0) (g.link 1) then S.fan c v
  else S.fan c ((S.turn c).symm v)

private lemma fanPlus_info (hc : S.Center c) (he : S.color c = g.base)
    (hh : S.Coherent g c) (hv : S.Adj c v) (hl : S.color v = g.link 0) :
    S.colors (fanPlus S g c v) = g.tri plus ∧
      S.wt (fanPlus S g c v) c v = S.sign g c := by
  unfold fanPlus sign Gate.tri
  have hm := S.motion_next_color hc he hh hv hl
  unfold motion at hm
  split at hm
  · rename_i h
    rw [ite_eq_left h, ite_eq_left h, S.fan_colors hc hv, hm, hl, he]
    exact ⟨rfl, (S.fan_wt hc hv).1⟩
  · rename_i h
    have ha := S.prev_adj.mpr hv
    rw [ite_eq_right h, ite_eq_right h, S.fan_colors hc ha, Equiv.apply_symm_apply, hm, hl, he]
    constructor
    · rw [Finset.pair_comm]
    · simpa only [Equiv.apply_symm_apply] using (S.fan_wt hc ha).2

private lemma eq_fanPlus (hc : S.Center c) (he : S.color c = g.base)
    (hl : S.color v = g.link 0) {f} (hic : S.Inc f c) (hiv : S.Inc f v)
    (hf : S.colors f = g.tri plus) :
    f = fanPlus S g c v := by
  have hm : g.link 1 ∈ S.colors f := by rw [hf]; simp [Gate.tri]
  obtain ⟨u, hu, rfl⟩ := S.is_fan hc hic
  rw [S.fan_colors hc hu, he] at hm
  have hne : g.link 1 ≠ g.link 0 := g.inj.ne (by decide)
  have hcv : S.color c ≠ S.color v := by rw [he, hl]; exact g.ne 0
  rcases S.tip_cases hc hu hiv hcv with rfl | rfl
  · have : S.color (S.turn c v) = g.link 1 := by
      symm
      simpa [hl, hne, g.ne'] using hm
    rw [fanPlus, ite_eq_left]
    exact ⟨v, hu, hl, this⟩
  · have : S.color u = g.link 1 := by
      symm
      simpa [hl, hne, g.ne'] using hm
    rw [fanPlus, ite_eq_right, Equiv.symm_apply_apply]
    exact S.not_forward_swap hc ⟨u, hu, this, hl⟩

/-- Signed weight at a spoke at a coherent center, towards the current
target, using the positive triangle at the current gate. -/
lemma sum_wt_center (hc : S.Center c) (he : S.color c = g.base)
    (hh : S.Coherent g c) (hv : S.Adj c v) (hl : S.color v = g.link 0) :
    ∑ᶠ f, (if S.colors f = g.tri plus then S.wt f c v else 0) = S.sign g c := by
  rw [finsum_eq_single _ (fanPlus S g c v)]
  · have h := fanPlus_info S hc he hh hv hl
    rw [ite_eq_left h.1, h.2]
  intro f hne
  split
  · rename_i hf
    by_contra hn
    have h := S.wt_ne hn
    exact hne (eq_fanPlus S hc he hl h.1 h.2.1 hf)
  · rfl

end OAI.Geometry.PlaneColoring.Skeleton
