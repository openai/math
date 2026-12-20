module

public import OAI.NumberTheory.BSD.C04.D.Finish.Forecast
import OAI.NumberTheory.BSD.C04.Down.Measure
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04.Finish

variable {α : Type} [Fintype α] {h : ℝ} {a : α → ℝ} {L : Type*} [RankLat L]

/-- The packet cut from the profiles on one column (one slot). -/
def pkt (T : ℝ → ℝ → L) (d : ℝ) : L :=
  ⨆ n : ℕ, T (n+1) ((n+1)*d)

/-- Profile data validated by a calculation on events in a single frame.
`u s` is the age prefix at thickness s; `T i β t` the profile cut. -/
structure FrameRead (h : ℝ) (a : α → ℝ) (u : ℝ → L) (T : α → ℝ → ℝ → L) where
  h_pos : 0 < h
  a_pos (i) : 0 < a i
  f : Forecast h a L
  raw_age (s : ℝ) : f.Raw {p | p.1 < s} (u s)
  raw_prof (i : α) {β t : ℝ} : 0 < β → f.Raw {p | p.1 + β*p.2 i < t} (T i β t)

namespace FrameRead

variable {u : ℝ → L} {T : α → ℝ → ℝ → L}
  (R : FrameRead h a u T)

lemma age (s : ℝ) : R.f.Has {p | p.1 < s} (u s) :=
  R.f.has (R.raw_age s)

lemma prof (i : α) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    R.f.Has {p | p.1 + β*p.2 i < t} (T i β t) :=
  R.f.has (R.raw_prof i hβ)

lemma packet (i : α) (d : ℝ) :
    R.f.Has {p | p.2 i < d} (pkt (T i) d) :=
  R.f.rectangle i d (fun _ => R.raw_prof i (by positivity))

lemma packets (d : α → ℝ) :
    R.f.Has {p | ∀ i, p.2 i < d i} (⨅ i, pkt (T i) (d i)) :=
  (R.f.has_iInf fun i => R.packet i (d i)).congr (by simp)

include R

lemma age_full {s : ℝ} (hs : h ≤ s) : u s = ⊤ :=
  (R.age s).eq R.f.top fun _ hp => iff_of_true ((mem_ageBox.mp hp).1.2.trans_le hs)
    (Set.mem_univ _)

lemma age_empty {s : ℝ} (hs : s ≤ 0) : u s = ⊥ :=
  (R.age s).eq R.f.bot fun _ hp => iff_of_false
    (not_lt_of_ge (hs.trans (mem_ageBox.mp hp).1.1.le)) (Set.notMem_empty _)

lemma age_mono : Monotone u :=
  fun _ _ h => (R.age _).le (R.age _) fun _ _ h' => lt_of_lt_of_le h' h

lemma prof_mono (i : α) {β : ℝ} (hβ : 0 < β) : Monotone (T i β) :=
  fun _ _ h => (R.prof i hβ _).le (R.prof i hβ _) fun _ _ h' => lt_of_lt_of_le h' h

lemma pkt_mono (i : α) : Monotone (pkt (T i)) :=
  fun _ _ h => (R.packet i _).le (R.packet i _) fun _ _ h' => lt_of_lt_of_le h' h

lemma pkt_full (i : α) {d : ℝ} (hd : a i ≤ d) : pkt (T i) d = ⊤ :=
  (R.packet i d).eq R.f.top fun _ hp => iff_of_true
    (((mem_ageBox.mp hp).2 i).2.trans_le hd) (Set.mem_univ _)

lemma pkt_empty (i : α) {d : ℝ} (hd : d ≤ 0) : pkt (T i) d = ⊥ :=
  (R.packet i d).eq R.f.bot fun _ hp => iff_of_false
    (not_lt_of_ge (hd.trans ((mem_ageBox.mp hp).2 i).1.le)) (Set.notMem_empty _)

lemma pkt_clamp (i : α) (d : ℝ) :
    pkt (T i) (max (min d (a i)) 0) = pkt (T i) d := by
  rcases le_total (a i) d with h|h
  · rw [min_eq_right h, max_eq_left (R.a_pos i).le, R.pkt_full i h, R.pkt_full i le_rfl]
  rw [min_eq_left h]
  rcases le_total d 0 with h'|h'
  · rw [max_eq_right h', R.pkt_empty i h', R.pkt_empty i le_rfl]
  rw [max_eq_left h']

lemma len_age (s : ℝ) :
    len (u s) = total L * (max (min s h) 0 / h) := by
  rw [(R.age s).len_eq]
  exact congrArg _ (Age.real_uPrefix R.a_pos s)

lemma len_pkt (i : α) (d : ℝ) :
    len (pkt (T i) d) = total L * (max (min d (a i)) 0 / a i) := by
  rw [(R.packet i d).len_eq]
  exact congrArg _ (Age.real_yPrefix R.h_pos R.a_pos i d)

lemma len_age_inf_iInf_pkt (s : ℝ) (d : α → ℝ) :
    len (u s ⊓ ⨅ i, pkt (T i) (d i)) =
      (total L * (max (min s h) 0 / h)) * ∏ i, (max (min (d i) (a i)) 0 / a i) := by
  have r : R.f.Has (Age.rect (s, d)) (u s ⊓ ⨅ i, pkt (T i) (d i)) :=
    ((R.age s).inf (R.packets d)).congr (fun p _ => (Age.mem_rect (x := p) (z := (s,d))).symm)
  rw [r.len_eq, Age.real_rect, mul_assoc]

lemma len_iInf_pkt (d : α → ℝ) :
    len (⨅ i, pkt (T i) (d i)) =
      total L * ∏ i, (max (min (d i) (a i)) 0 / a i) := by
  have e := R.len_age_inf_iInf_pkt h d
  rwa [R.age_full le_rfl, top_inf_eq, min_self, max_eq_left R.h_pos.le,
    div_self R.h_pos.ne', mul_one] at e

lemma len_age_inf_pkt [Subsingleton α] (i : α) (s d : ℝ) :
    len (u s ⊓ pkt (T i) d) = len (u s) * (max (min d (a i)) 0 / a i) := by
  let : Unique α := { default := i, uniq := fun _ => Subsingleton.elim _ _ }
  have e := R.len_age_inf_iInf_pkt s (fun _ => d)
  rw [R.len_age]
  rwa [iInf_unique, Fintype.prod_unique] at e

lemma tendsto_prof_shift (i : α) (d : ℝ) {b e : ℕ → ℝ} {M : ℝ}
    (hb : Tendsto b atTop atTop) (hb' : ∀ n, 0 < b n)
    (he : ∀ n, e n ∈ Set.Icc 0 M) :
    Tendsto (fun n => T i (b n) (b n * d - e n)) atTop (𝓝 (pkt (T i) d)) :=
  R.f.rectangle_limit hb (fun n => (hb' n).le) he
    (fun n => R.prof i (hb' n) _) (R.packet i d)

lemma tendsto_prof_sub (i : α) (d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => T i (n + 1) ((n+1)*d-c)) atTop (𝓝 (pkt (T i) d)) :=
  R.tendsto_prof_shift i d
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    (fun n => by positivity) (fun _ => ⟨hc, le_rfl⟩)

lemma tendsto_prof (i : α) (d : ℝ) :
    Tendsto (fun n : ℕ => T i (n + 1) ((n+1)*d)) atTop (𝓝 (pkt (T i) d)) := by
  simpa only [sub_zero] using R.tendsto_prof_sub i d (le_refl 0)

/-- Convergence of the cuts used in the sharp degree bound. -/
lemma tendsto_rect (d : α → ℝ) {b e : ℕ → ℝ} {M : ℝ}
    (hb : Tendsto b atTop atTop) (hb' : ∀ n, 0 < b n)
    (he : ∀ n, e n ∈ Set.Icc 0 M) (he' : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => u (h-e n) ⊓ ⨅ i, T i (b n) (b n * d i - e n))
      atTop (𝓝 (⨅ i, pkt (T i) (d i))) := by
  have x := Tendsto.finset_inf_nhds_apply (s := Finset.univ)
    (fun i _ => R.tendsto_prof_shift i (d i) hb hb' he)
  simp only [Finset.inf_univ_eq_iInf] at x
  have y := R.f.age_limit he' (fun n => R.age _)
  simpa only [top_inf_eq] using y.inf_nhds x

lemma inf_le_prof (i : α) {s d t β : ℝ} (hβ : 0 < β) (h : s + β*d ≤ t) :
    u s ⊓ pkt (T i) d ≤ T i β t := by
  apply ((R.age _).inf (R.packet ..)).le (R.prof _ hβ _)
  intro p _
  exact fun hp => (add_lt_add hp.1 (mul_lt_mul_of_pos_left hp.2 hβ)).trans_le h

lemma prof_le_split_sup (i : α) {s d t β : ℝ} (hβ : 0 < β) (h : t ≤ s + β*d) :
    T i β t ≤ u s ⊔ (pkt (T i) d ⊓ T i β t) := by
  apply (R.prof _ hβ _).le ((R.age _).sup ((R.packet ..).inf (R.prof _ hβ _)))
  intro p _ hp
  rcases lt_or_ge p.1 s with hs|hs
  · exact Or.inl hs
  right
  refine ⟨show p.2 i < d from ?_, hp⟩
  change p.1 + β * p.2 i < t at hp
  cash

lemma prof_le_sup (i : α) {s d t β : ℝ} (hβ : 0 < β) (h : t ≤ s + β*d) :
    T i β t ≤ u s ⊔ pkt (T i) d :=
  (R.prof_le_split_sup i hβ h).trans (sup_le_sup le_rfl inf_le_left)

end FrameRead

variable {M : Type*} [RankLat M] {r : L → M} {c : ℝ}

lemma reduce_inf_iff (hr : Monotone r) (hl : ∀ x, len (r x) = c * len x) (x y : L) :
    r (x ⊓ y) = r x ⊓ r y ↔ r (x ⊔ y) = r x ⊔ r y := by
  have e : len (r (x ⊓ y)) + len (r (x ⊔ y)) =
      len (r x ⊓ r y) + len (r x ⊔ r y) := by
    rw [len_val, hl, hl, hl, hl, ← mul_add, ← mul_add, len_val]
  constructor
  · intro h
    rw [h] at e
    exact (eq_of_len_eq (hr.le_map_sup ..) (add_left_cancel e).symm).symm
  · intro h
    rw [h] at e
    exact eq_of_len_eq (hr.map_inf_le ..) (add_right_cancel e)

private lemma reduce_corner (hr : Monotone r) (hl : ∀ x, len (r x) = c * len x)
    {x y z : L} (hi : x ⊓ y ≤ z) (hs : z ≤ x ⊔ (y ⊓ z))
    (h : r (x ⊓ y) = r x ⊓ r y) :
    r (x ⊓ z) = r x ⊓ r z := by
  have h' : r (x ⊓ (y ⊓ z)) = r x ⊓ r (y ⊓ z) := by
    refine le_antisymm (hr.map_inf_le ..) ?_
    rw [← inf_assoc, inf_eq_left.mpr hi, h]
    exact inf_le_inf le_rfl (hr inf_le_left)
  rw [reduce_inf_iff hr hl] at h' ⊢
  exact le_antisymm
    (((hr (sup_le le_sup_left hs)).trans_eq h').trans (sup_le_sup le_rfl (hr inf_le_right)))
    (hr.le_map_sup ..)

private lemma reduce_compl (hr : Monotone r) (hl : ∀ x, len (r x) = c * len x)
    {x y z : L} (hd : Disjoint (r y) (r z))
    (hi : len (x ⊓ y) + len (x ⊓ z) = len x) :
    r (x ⊓ y) = r x ⊓ r y := by
  have i := hr inf_le_left (a := x ⊓ z)
  have j : Disjoint (r x ⊓ r y) (r (x ⊓ z)) := hd.mono inf_le_right (hr inf_le_right)
  have rr : r x ⊓ r y ⊔ r (x ⊓ z) ≤ r x := sup_le inf_le_left i
  apply eq_of_len_eq (hr.map_inf_le ..)
  apply le_antisymm (len_mono (hr.map_inf_le ..))
  apply le_of_add_le_add_right (a := len (r (x ⊓ z)))
  rw [← len_val, disjoint_iff.mp j, len_bot, zero_add]
  refine (len_mono rr).trans ?_
  rw [hl, hl, hl, ← mul_add, hi]

namespace FrameRead

variable {u : ℝ → L} {T T' : α → ℝ → ℝ → L}
  (R : FrameRead h a u T)
include R

/-- Local point-independent complementary packets (at the same column,
another label) force local prefix exactness at this point. -/
lemma reduce_age_inf_pkt [Subsingleton α]
    (R' : FrameRead h a u T') (i : α)
    (hr : Monotone r) (hl : ∀ x, len (r x) = c * len x)
    (hind : ∀ d ∈ Set.Icc 0 (a i),
      Disjoint (r (pkt (T i) d)) (r (pkt (T' i) (a i - d))))
    (s d : ℝ) :
    r (u s ⊓ pkt (T i) d) = r (u s) ⊓ r (pkt (T i) d) := by
  rw [← R.pkt_clamp]
  let e := max (min d (a i)) 0
  have ha := R.a_pos i
  have he : e ∈ Set.Icc 0 (a i) :=
    ⟨le_max_right .., max_le (min_le_right ..) ha.le⟩
  apply reduce_compl hr hl (hind e he)
  rw [R.len_age_inf_pkt, R'.len_age_inf_pkt,
      min_eq_left he.2, max_eq_left he.1,
      min_eq_left (sub_le_self _ he.1), max_eq_left (sub_nonneg.mpr he.2),
      ← mul_add, ← add_div, add_sub_cancel, div_self ha.ne', mul_one]

lemma reduce_age_inf_prof (i : α)
    (hr : Monotone r) (hl : ∀ x, len (r x) = c * len x)
    (s : ℝ)
    (hex : ∀ d, r (u s ⊓ pkt (T i) d) = r (u s) ⊓ r (pkt (T i) d))
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    r (u s ⊓ T i β t) = r (u s) ⊓ r (T i β t) := by
  have e : s + β * ((t-s)/β) = t := by cash
  exact reduce_corner hr hl (R.inf_le_prof _ hβ e.le) (R.prof_le_split_sup _ hβ e.ge) (hex _)

end FrameRead
end OAI.NumberTheory.BSD.C04.Finish
