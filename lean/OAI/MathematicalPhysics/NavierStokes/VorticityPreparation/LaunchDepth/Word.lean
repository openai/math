module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures

/-!
# Word identities and shape of excursions

* Algebra of the events (dilation, reversal, substitution).
* For positive rotation count: first trip, multiplier bounds,
  total count, which rotations occur.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Word algebra -/

namespace VorticityPreparation.LaunchDepth

variable {α β γ : Type}



namespace Evt

@[simp] theorem flip_atom (e : Excursion.Evt α) : e.flip.atom = e.atom := rfl

@[simp] theorem flip_dur (e : Excursion.Evt α) : e.flip.dur = -e.dur := rfl

@[simp] theorem scale_atom (e : Excursion.Evt α) (d) : (e.scale d).atom = e.atom := rfl

@[simp] theorem scale_dur (e : Excursion.Evt α) (d) : (e.scale d).dur = d * e.dur := rfl

@[simp] theorem recolor_atom (e : Excursion.Evt α) (f : α → β) :
    (e.recolor f).atom = f e.atom := rfl

@[simp] theorem recolor_dur (e : Excursion.Evt α) (f : α → β) : (e.recolor f).dur = e.dur := rfl

@[simp] theorem flip_flip (e : Excursion.Evt α) : e.flip.flip = e := by ext <;> simp

@[simp] theorem scale_one (e : Excursion.Evt α) : e.scale 1 = e := by ext <;> simp

theorem scale_flip (e : Excursion.Evt α) (d) : e.flip.scale d = (e.scale d).flip := by
  ext <;> simp

theorem scale_scale (e : Excursion.Evt α) (c d) : (e.scale c).scale d = e.scale (d * c) := by
  ext <;> simp [mul_assoc]

theorem recolor_flip (e : Excursion.Evt α) (f : α → β) : e.flip.recolor f = (e.recolor f).flip := rfl

theorem recolor_scale (e : Excursion.Evt α) (d) (f : α → β) :
    (e.scale d).recolor f = (e.recolor f).scale d := rfl

end Evt

namespace Word

variable {d : ℝ}

@[simp] theorem back_nil : Excursion.Word.back ([] : Excursion.Word α) = [] := rfl

theorem back_append (w v : Excursion.Word α) :
    Excursion.Word.back (w ++ v) = Excursion.Word.back v ++ Excursion.Word.back w := by
  simp [Excursion.Word.back]

@[simp] theorem length_back (w : Excursion.Word α) :
    (w.back).length = w.length := by simp [Excursion.Word.back]

@[simp] theorem dil_nil (d : ℝ) : Excursion.Word.dil ([] : Excursion.Word α) d = [] := rfl

theorem dil_append (w v : Excursion.Word α) (d : ℝ) :
    Excursion.Word.dil (w ++ v) d = Excursion.Word.dil w d ++ Excursion.Word.dil v d := by
  simp [Excursion.Word.dil]

@[simp] theorem length_dil (w : Excursion.Word α) (d : ℝ) :
    (w.dil d).length = w.length := by simp [Excursion.Word.dil]

@[simp] theorem recolor_nil (f : α → β) : Excursion.Word.recolor ([] : Excursion.Word α) f = [] := rfl

theorem recolor_append (w v : Excursion.Word α) (f : α → β) :
    Excursion.Word.recolor (w ++ v) f = Excursion.Word.recolor w f ++ Excursion.Word.recolor v f := by
  simp [Excursion.Word.recolor]

@[simp] theorem length_recolor (w : Excursion.Word α) (f : α → β) :
    (w.recolor f).length = w.length := by simp [Excursion.Word.recolor]

@[simp] theorem subst_nil (f : α → Excursion.Word β) :
    Excursion.Word.subst ([] : Excursion.Word α) f = [] := rfl

theorem subst_append (w v : Excursion.Word α) (f : α → Excursion.Word β) :
    Excursion.Word.subst (w ++ v) f = Excursion.Word.subst w f ++ Excursion.Word.subst v f := by
  simp [Excursion.Word.subst]

@[simp] theorem back_back (w : Excursion.Word α) : w.back.back = w := by
  simp [Excursion.Word.back, Function.comp_def]

@[simp] theorem dil_one (w : Excursion.Word α) : w.dil 1 = w := by simp [Excursion.Word.dil]

theorem dil_back (w : Excursion.Word α) (d) : w.back.dil d = (w.dil d).back := by
  simp [Excursion.Word.dil, Excursion.Word.back, Function.comp_def, Evt.scale_flip]

theorem dil_dil (w : Excursion.Word α) (c d) : (w.dil c).dil d = w.dil (d * c) := by
  simp [Excursion.Word.dil, Function.comp_def, Evt.scale_scale]

@[simp] theorem signed_zero (w : Excursion.Word α) :
    w.signed 0 = [] := by simp [Excursion.Word.signed]

@[simp] theorem signed_one (w : Excursion.Word α) : w.signed 1 = w := by simp [Excursion.Word.signed]

theorem signed_of_pos (w : Excursion.Word α) (hd : 0 < d) : w.signed d = w.dil d := by
  simp [Excursion.Word.signed, hd.ne', hd]

theorem signed_of_neg (w : Excursion.Word α) (hd : d < 0) : w.signed d = w.back.dil (-d) := by
  simp [Excursion.Word.signed, hd.ne, hd.not_gt]

theorem signed_neg (w : Excursion.Word α) (d) : w.signed (-d) = (w.signed d).back := by
  rcases lt_trichotomy 0 d with h | h | h
  · rw [signed_of_neg _ (neg_lt_zero.mpr h), neg_neg, dil_back, signed_of_pos _ h]
  · simp [← h]
  · rw [signed_of_pos _ (neg_pos.mpr h), signed_of_neg _ h, dil_back, back_back]

theorem dil_signed (w : Excursion.Word α) (c) (hd : 0 < d) :
    (w.signed c).dil d = w.signed (d * c) := by
  rcases lt_trichotomy 0 c with h | h | h
  · rw [signed_of_pos _ h, dil_dil, signed_of_pos _ (mul_pos hd h)]
  · simp [← h]
  · rw [signed_of_neg _ h, dil_dil, signed_of_neg _ (mul_neg_of_pos_of_neg hd h), mul_neg]

theorem length_signed_le (w : Excursion.Word α) (d) : (w.signed d).length ≤ w.length := by
  unfold Excursion.Word.signed
  split_ifs <;> simp

@[simp] theorem subst_unit (a : α) (f : α → Excursion.Word β) :
    (Excursion.Word.unit a).subst f = f a := by
  simp [Excursion.Word.unit, Excursion.Word.subst]

theorem subst_cons (e : Excursion.Evt α) (w : Excursion.Word α) (f : α → Excursion.Word β) :
    Excursion.Word.subst (e :: w) f = (f e.atom).signed e.dur ++ w.subst f := rfl

theorem back_cons (e : Excursion.Evt α) (w : Excursion.Word α) :
    Excursion.Word.back (e :: w) = w.back ++ [e.flip] := by simp [Excursion.Word.back]

theorem dil_cons (e : Excursion.Evt α) (w : Excursion.Word α) (d) :
    Excursion.Word.dil (e :: w) d = e.scale d :: w.dil d := rfl

theorem subst_back (w : Excursion.Word α) (f : α → Excursion.Word β) :
    w.back.subst f = (w.subst f).back := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [back_cons, subst_append, subst_cons, ih, Evt.flip_atom, Evt.flip_dur,
      signed_neg, subst_nil, List.append_nil, back_append]

theorem subst_dil (w : Excursion.Word α) (hd : 0 < d) (f : α → Excursion.Word β) :
    (w.dil d).subst f = (w.subst f).dil d := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [dil_cons, subst_cons, ih, Evt.scale_atom, Evt.scale_dur, dil_append,
      dil_signed _ _ hd]

theorem recolor_recolor (w : Excursion.Word α) (f : α → β) (g : β → γ) :
    (w.recolor f).recolor g = w.recolor (g ∘ f) := by
  simp only [Excursion.Word.recolor, List.map_map]
  rfl

theorem recolor_back (w : Excursion.Word α) (f : α → β) :
    w.back.recolor f = (w.recolor f).back := by
  simp [Excursion.Word.recolor, Excursion.Word.back, Function.comp_def, Evt.recolor_flip]

theorem recolor_dil (w : Excursion.Word α) (d) (f : α → β) :
    (w.dil d).recolor f = (w.recolor f).dil d := by
  simp [Excursion.Word.recolor, Excursion.Word.dil, Function.comp_def, Evt.recolor_scale]

theorem subst_recolor (w : Excursion.Word α) (f : α → β) (g : β → Excursion.Word γ) :
    (w.recolor f).subst g = w.subst (g ∘ f) := by
  simp [Excursion.Word.subst, Excursion.Word.recolor, List.flatMap_map]

@[simp] theorem length_repeatN (w : Excursion.Word α) (n) : (w.repeatN n).length = n * w.length := by
  simp [Excursion.Word.repeatN]

@[simp] theorem repeatN_zero (w : Excursion.Word α) : w.repeatN 0 = [] := rfl

@[simp] theorem repeatN_one (w : Excursion.Word α) :
    w.repeatN 1 = w := by simp [Excursion.Word.repeatN]

theorem repeatN_add (w : Excursion.Word α) (m n) :
    w.repeatN (m + n) = w.repeatN m ++ w.repeatN n := by
  simp only [Excursion.Word.repeatN, List.replicate_add, List.flatten_append]

end Word

end VorticityPreparation.LaunchDepth

/-! ## Trip scheme -/

namespace VorticityPreparation.LaunchDepth.Scheme

theorem nodes_length (m p o) : (Excursion.Scheme.nodes m p o).length = 2 ^ m := by
  induction m generalizing p o with
  | zero => rfl
  | succ m ih => simp [Excursion.Scheme.nodes, ih, pow_succ, mul_two]

theorem nodes_bound {i : ℕ × Bool} {m p o}
    (h : i ∈ Excursion.Scheme.nodes m p o) : i.1 ≤ p + m := by
  induction m generalizing p o with
  | zero => simp [Excursion.Scheme.nodes] at h; simp [h]
  | succ m ih =>
    rw [Excursion.Scheme.nodes] at h
    rcases List.mem_append.mp h with h | h <;> have := ih h <;> omega

@[simp] theorem length_downs (j p : ℕ) (o : Bool) :
    (Excursion.Scheme.downs j p o).length = 2 ^ j := by simp [Excursion.Scheme.downs, nodes_length]

theorem downs_step (j p : ℕ) (o : Bool) :
    Excursion.Scheme.downs (j + 1) p o =
      Excursion.Scheme.downs j p o ++ Excursion.Scheme.downs j (p + 1) (!o) := by
  simp [Excursion.Scheme.downs, Excursion.Scheme.nodes]

theorem head_downs (j p : ℕ) (o : Bool) :
    ∃ L, Excursion.Scheme.downs j p o = (if o then p else p + 1) :: L ∧ ∀ k ∈ L, p < k := by
  induction j generalizing p o with
  | zero => simp [Excursion.Scheme.downs, Excursion.Scheme.nodes]
  | succ j ih =>
    obtain ⟨L, hL, h⟩ := ih p o
    obtain ⟨M, hM, h'⟩ := ih (p + 1) (!o)
    rw [downs_step, hL, hM]
    refine ⟨_, rfl, ?_⟩
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h _ hk
    rcases List.mem_cons.mp hk with rfl | hk
    · split <;> omega
    · exact Nat.lt_of_succ_lt (h' _ hk)

theorem downs_pos {j p k : ℕ} (h : k ∈ Excursion.Scheme.downs j p false) : p < k := by
  obtain ⟨L, hL, h'⟩ := head_downs j p false
  rw [hL] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact p.lt_succ_self
  · exact h' _ h

theorem downs_bound {j p k : ℕ} {o : Bool}
    (h : k ∈ Excursion.Scheme.downs j p o) : k ≤ p + j + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  split
  · exact Nat.le_succ_of_le (nodes_bound hi)
  · exact Nat.succ_le_succ (nodes_bound hi)

private theorem flatLength {α β : Type} (f : α → List β) {n : ℕ} (h : ∀ a, (f a).length = n)
    (L : List α) : (L.flatMap f).length = L.length * n := by
  simp [List.length_flatMap, h]

@[simp] theorem length_around (n j a : ℕ) : (Excursion.Scheme.around n j a).length = n ^ j := by
  induction j generalizing a with
  | zero => simp [Excursion.Scheme.around]
  | succ j ih => rw [Excursion.Scheme.around, flatLength _
    (fun i => ih (a + i)), List.length_range, pow_succ']

theorem head_around {n : ℕ} (hn : 0 < n) (j a : ℕ) :
    ∃ L, Excursion.Scheme.around n j a = (a % n) :: L := by
  obtain _ | n := n
  · omega
  induction j with
  | zero => simp [Excursion.Scheme.around]
  | succ j ih =>
    obtain ⟨L, h⟩ := ih
    rw [Excursion.Scheme.around, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero a, h]
    exact ⟨_, rfl⟩

theorem around_lt {n j a r : ℕ} (hn : 0 < n) (h : r ∈ Excursion.Scheme.around n j a) : r < n := by
  induction j generalizing a with
  | zero =>
    simp [Excursion.Scheme.around] at h
    rw [h]
    exact Nat.mod_lt _ hn
  | succ j ih =>
    rw [Excursion.Scheme.around] at h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    exact ih h

theorem mem_around_zero {n j r : ℕ} (hj : 0 < j)
    (hr : r < n) : r ∈ Excursion.Scheme.around n j 0 := by
  obtain _ | j := j
  · omega
  rw [Excursion.Scheme.around]
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
  obtain ⟨L, h⟩ := head_around (by omega : 0 < n) j r
  simp [h, Nat.mod_eq_of_lt hr]

@[simp] theorem length_block (s : Excursion.Scheme) (o : Bool) (a : ℕ) :
    (s.block o a).length = 2 ^ s.q := by simp [Excursion.Scheme.block]

@[simp] theorem length_trips (s : Excursion.Scheme) (o : Bool) :
    (s.trips o).length = s.count := by
  unfold Excursion.Scheme.trips Excursion.Scheme.count
  rw [← length_around s.n s.q 0]
  cases Excursion.Scheme.around s.n s.q 0 with
  | nil => simp
  | cons a L =>
    dsimp
    rw [List.length_append, length_block, flatLength _ (Scheme.length_block s false)]
    rw [add_mul, one_mul, add_comm]

theorem trips_false (s : Excursion.Scheme) :
    s.trips false = (Excursion.Scheme.around s.n s.q 0).flatMap (s.block false) := by
  unfold Excursion.Scheme.trips
  cases Excursion.Scheme.around s.n s.q 0 <;> rfl

variable {s : Excursion.Scheme} {t : Excursion.Trip} {o : Bool}

theorem of_mem_trips (h : t ∈ s.trips o) :
    t.rot ∈ Excursion.Scheme.around s.n s.q 0 ∧
      (t.k ∈ Excursion.Scheme.downs s.q 0 o ∨ t.k ∈ Excursion.Scheme.downs s.q 0 false) := by
  unfold Excursion.Scheme.trips Excursion.Scheme.block at h
  split at h
  · simp at h
  · rename_i a L e
    rw [e]
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, Or.inl hk⟩
    · obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_of_mem _ hr, Or.inr hk⟩

theorem trips_rot_lt (hn : 0 < s.n) (h : t ∈ s.trips o) : t.rot < s.n :=
  around_lt hn (of_mem_trips h).1

theorem trips_k_le (h : t ∈ s.trips o) : t.k ≤ s.q + 1 := by
  rcases (of_mem_trips h).2 with h | h <;> simpa using downs_bound h

theorem trips_k_pos (h : t ∈ s.trips false) : 0 < t.k := by
  rcases (of_mem_trips h).2 with h | h <;> exact downs_pos h

theorem head_trips (hn : 0 < s.n) (o : Bool) :
    ∃ L, s.trips o = ⟨0, if o then 0 else 1⟩ :: L ∧ ∀ t ∈ L, 0 < t.k := by
  obtain ⟨M, h⟩ := head_around hn s.q 0
  rw [Nat.zero_mod] at h
  obtain ⟨L, hL, h'⟩ := head_downs s.q 0 o
  simp only [Excursion.Scheme.trips, h, Excursion.Scheme.block, hL, List.map_cons]
  refine ⟨_, rfl, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    exact h' _ hk
  · obtain ⟨r, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    exact downs_pos hk

theorem succ_q_le_count (hn : 0 < s.n) : s.q + 1 ≤ s.count :=
  (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ (pow_pos hn _))

theorem n_le_count (hq : 0 < s.q) : s.n ≤ s.count :=
  (Nat.le_self_pow hq.ne' _).trans (Nat.le_mul_of_pos_right _ (by positivity))

end VorticityPreparation.LaunchDepth.Scheme

end

end OAI.MathematicalPhysics.NavierStokes
