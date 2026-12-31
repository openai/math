module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Ground

/-!
# AV Peel: fee-paying algebra

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Filter

variable {s : Shore K} {f g i j h k : ℝ} {F G : Profile K}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private lemma pay (s : Shore K) (b : f ≤ i) (c : g ≤ j) :
    ∃ a, 0 ≤ a ∧ Tendsto (fun t => t + s.film.cut a) (s.net f g) (s.net i j) := by
  have q := tendsto_add_x (s := s) (f := f) (g := g) (Stamp.ink (i-f))
  rw [add_sub_cancel] at q
  have r := tendsto_add_y (s := s) (f := i) (g := g) (Stamp.ink (j-g))
  rw [add_sub_cancel] at r
  refine ⟨fun e => cond e (ink K (j-g)) (ink K (i-f)), ?_, ?_⟩
  · rintro (_|_) <;> simp [-map_sub, b, c]
  simp only [Film.cut, ← add_assoc]
  exact r.comp q

lemma Z_le_J : s.Z f 0 F ≤ s.J f h F := le_sup_left

lemma W_le_J : s.W (-h) 0 ≤ s.J f h F := le_sup_right

end

variable {R : Rates K} (l : s.film.Lit R)
include l

lemma W_grow (b : f ≤ i) (c : g ≤ j) : s.W f g ≤ s.W i j := by
  intro z hz
  obtain ⟨_, e, t⟩ := s.pay b c
  obtain ⟨_, hz, ht⟩ := (((mem_W l).mp hz).and (t.eventually eventually_placed)).exists
  exact ht.leW l (l.grow e _ hz)

lemma Z_le (e : Gentle F) : s.Z f g F ≤ s.W f g := l.zAway_le e ..

lemma Z_anti (d : Gentle F) (e : Gentle G) (p : F ≤ G) :
    s.Z f g G ≤ s.Z f g F := l.zAway_anti d e p ..

lemma Z_zero [R.Valid] : s.Z f g 0 = s.W f g := l.zAway_zero ..

lemma Z_grow (e : Gentle F) (b : f ≤ i) (c : g ≤ j) : s.Z f g F ≤ s.Z i j F := by
  intro z hz
  obtain ⟨_, q, t⟩ := s.pay b c
  obtain ⟨_, hz, ht⟩ := (((mem_Z l e).mp hz).and (t.eventually eventually_placed)).exists
  exact ht.leZ l e (l.z_grow e q _ hz)

/-- Reflection (seam read). -/
lemma Z_pull (e : Gentle F) (b : f ≤ i) (c : g ≤ j) :
    s.W f g ⊓ s.Z i j F = s.Z f g F := by
  refine le_antisymm ?_ (le_inf (Z_le l e) (Z_grow l e b c))
  rintro z ⟨m, hz⟩
  obtain ⟨_, q, t⟩ := s.pay b c
  apply (mem_Z l e).mpr
  filter_upwards [(mem_W l).mp m, t.eventually ((mem_Z l e).mp hz)] with v w r
  exact (l.enlarge q e _).le ⟨w, r⟩

lemma J_le (e : Gentle F) (p : -h ≤ f) : s.J f h F ≤ s.W f 0 :=
  sup_le (Z_le l e) (W_grow l p le_rfl)

lemma J_grow (e : Gentle F) (b : f ≤ i) : s.J f h F ≤ s.J i h F :=
  sup_le_sup (Z_grow l e b le_rfl) le_rfl

lemma J_shrink (b : k ≤ h) : s.J f h F ≤ s.J f k F :=
  sup_le_sup le_rfl (W_grow l (neg_le_neg b) le_rfl)

lemma J_anti (d : Gentle F) (e : Gentle G) (p : F ≤ G) :
    s.J f h G ≤ s.J f h F :=
  sup_le_sup (Z_anti l d e p) le_rfl

/-- Reflection (joint read). -/
lemma J_pull (e : Gentle F) (p : -h ≤ f) (b : f ≤ i) :
    s.W f 0 ⊓ s.J i h F = s.J f h F := by
  unfold J
  rw [← inf_sup_assoc_of_le _ (W_grow l p le_rfl), Z_pull l e b le_rfl]

/-- If fee can drop, actual prefix can drop. -/
lemma Placed.prefix_x {t} (ht : s.Placed f g t) {h : ℝ} (nn : 0 ≤ h) :
    s.X t ⊓ s.W (f-h) g ≤ s.X (t - Finsupp.single s.x (ink K h)) := by
  rintro z ⟨hz, w⟩
  obtain ⟨_, ⟨a, q, rfl⟩, r⟩ :=
    ((ht.sub_x (Stamp.ink h)).eventually_later.and ((mem_W l).mp w)).exists
  have apart : a ⊓ Pi.single false (ink K h) = 0 := by
    funext i
    cases i
    · simp only [Pi.inf_apply, Pi.single_eq_same, Pi.zero_apply]
      exact (inf_comm ..).trans ((q.off false).coin_inf nn)
    · simpa using q.nonneg true
  have k := l.meet apart (t + s.film.cut a)
  rw [add_sub_cancel_right, Film.cut_x, add_sub_right_comm] at k
  exact k.le ⟨hz, r⟩

lemma W_cover [R.Valid] (e : Gentle F)
    (r : Covered F (ink K (f+h)) (ink K k)) : s.W f (-k) ≤ s.J f h F := by
  intro z hz
  obtain ⟨b, m⟩ := r R
  have t := tendsto_sub_y (s := s) (f := f) (g := 0) (Stamp.ink k)
  rw [zero_sub] at t
  apply (mem_J l e).mpr
  filter_upwards [eventually_wide l b, t.eventually ((mem_W l).mp hz)] with v w r
  have p := l.guard m e Gentle.zero Gentle.zero w.1 w.2
  simp only [Film.cut_y, l.z_zero, Film.cut_zero, sub_zero, Film.cut_x] at p
  exact p r

lemma W_choose [R.Valid] (m : Coupon F G f) :
    s.W 0 g ≤ s.Z f g F ⊔ s.Z f g G := by
  obtain ⟨_, b, _, e, r⟩ := m.guard R
  intro z hz
  have t := tendsto_sub_x (s := s) (f := f) (g := g) e
  rw [sub_self] at t
  obtain ⟨v, hv, w, d⟩ := (eventually_placed.and <|
    (eventually_wide l b).and (t.eventually ((mem_W l).mp hz))).exists
  have p := l.guard r m.left m.right Gentle.zero w.1 w.2
  simp only [l.z_zero, Film.cut_zero, sub_zero, Film.cut_x] at p
  exact sup_le_sup (hv.leZ l m.left) (hv.leZ l m.right) (p d)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
