module

public import OAI.NumberTheory.Langlands.Digit.LocBasic

/-!
# Real shifts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit



variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

variable {s t a b c d : ℝ} {q r : ℚ} {U V : Raw p M}

lemma shift_le_iff : shift s U ≤ V ↔ ∀ q : ℚ, s ≤ q * logP p → qshift q U ≤ V := by
  simp only [shift, iSup_le_iff]

lemma qshift_le_shift (h : s ≤ q * logP p) : qshift q U ≤ shift s U :=
  shift_le_iff.mp le_rfl q h

lemma shift_le_qshift (h : q * logP p ≤ s) : shift s U ≤ qshift q U := by
  refine shift_le_iff.mpr fun r hr ↦ qshift_anti ?_
  exact_mod_cast (mul_le_mul_iff_left₀ (logP_pos p)).mp (h.trans hr)

lemma shift_q (q : ℚ) (U : Raw p M) : shift (q * logP p) U = qshift q U :=
  le_antisymm (shift_le_qshift le_rfl) (qshift_le_shift le_rfl)

lemma shift_zero (U : Raw p M) : shift 0 U = U := by
  simpa only [Rat.cast_zero, zero_mul, qshift_zero] using shift_q 0 U

lemma shift_anti (h : s ≤ t) : shift t U ≤ shift s U :=
  shift_le_iff.mpr fun _ hr ↦ qshift_le_shift (h.trans hr)

lemma shift_le (h : 0 ≤ s) : shift s U ≤ U :=
  le_trans (shift_anti h) (shift_zero U).le

lemma le_shift (h : s ≤ 0) : U ≤ shift s U :=
  le_trans (shift_zero U).ge (shift_anti h)

lemma shift_mono (h : U ≤ V) : shift s U ≤ shift s V :=
  shift_le_iff.mpr fun _ hr ↦ le_trans (qshift_mono h) (qshift_le_shift hr)

section
variable (p)

lemma exists_depth_between (h : s < t) : ∃ q : ℚ, s < q * logP p ∧ q * logP p < t := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right (logP_pos p)).mpr h)
  exact ⟨q, (div_lt_iff₀ (logP_pos p)).mp hq, (lt_div_iff₀ (logP_pos p)).mp hq'⟩

lemma exists_lt_depth (s : ℝ) : ∃ q : ℚ, s < q * logP p := by
  obtain ⟨q, hq, -⟩ := exists_depth_between p (lt_add_one s)
  exact ⟨q, hq⟩

lemma exists_depth_lt (t : ℝ) : ∃ q : ℚ, q * logP p < t := by
  obtain ⟨q, -, hq⟩ := exists_depth_between p (sub_one_lt t)
  exact ⟨q, hq⟩

end

lemma mem_shift {x : Loc p M} :
    x ∈ shift s U ↔ ∃ q : ℚ, s ≤ q * logP p ∧ x ∈ qshift q U := by
  have : Nonempty {q : ℚ // s ≤ q * logP p} := by
    obtain ⟨q, hq⟩ := exists_lt_depth p s
    exact ⟨q, hq.le⟩
  rw [show shift s U = ⨆ q : {q : ℚ // s ≤ q * logP p}, qshift q U by rw [iSup_subtype]; rfl,
    Submodule.mem_iSup_of_directed, Subtype.exists]
  · simp only [exists_prop]
  intro q r
  rcases le_total q.val r.val with h|h
  · exact ⟨q, le_rfl, qshift_anti h⟩
  · exact ⟨r, qshift_anti h, le_rfl⟩

section
variable (s t q U V)

lemma shift_sup : shift s (U ⊔ V) = shift s U ⊔ shift s V := by
  refine le_antisymm (shift_le_iff.mpr fun q hq ↦ ?_) (sup_le (shift_mono le_sup_left)
    (shift_mono le_sup_right))
  rw [qshift_sup]
  exact sup_le_sup (qshift_le_shift hq) (qshift_le_shift hq)

lemma shift_inf : shift s (U ⊓ V) = shift s U ⊓ shift s V := by
  refine le_antisymm (le_inf (shift_mono inf_le_left) (shift_mono inf_le_right)) ?_
  intro x hx
  obtain ⟨q, hq, hxq⟩ := mem_shift.mp hx.1
  obtain ⟨r, hr, hxr⟩ := mem_shift.mp hx.2
  rw [mem_shift]
  rcases le_total q r with h|h
  · exact ⟨q, hq, by rw [qshift_inf]; exact ⟨hxq, qshift_anti h hxr⟩⟩
  · exact ⟨r, hr, by rw [qshift_inf]; exact ⟨qshift_anti h hxq, hxr⟩⟩

lemma map_shift (f : Loc p M →ₗ[AinfC p] Loc p N) :
    (shift s U).map f = shift s (U.map f) := by
  simp only [shift, Submodule.map_iSup, map_qshift]

lemma comap_shift (f : Loc p N →ₗ[AinfC p] Loc p M) :
    (shift s U).comap f = shift s (U.comap f) := by
  ext
  simp only [Submodule.mem_comap, mem_shift, ← comap_qshift]

lemma shift_qshift : shift s (qshift q U) = qshift q (shift s U) :=
  (map_shift ..).symm

lemma qshift_shift : qshift q (shift s U) = shift (q * logP p + s) U := by
  apply le_antisymm
  · rw [← shift_qshift]
    refine shift_le_iff.mpr fun r hr ↦ ?_
    rw [← qshift_add]
    exact qshift_le_shift (by rw [Rat.cast_add, add_mul, add_comm]; exact add_le_add_left hr _)
  · refine shift_le_iff.mpr fun r hr ↦ ?_
    rw [le_qshift_iff, ← qshift_add]
    exact qshift_le_shift (by rw [Rat.cast_add, Rat.cast_neg, add_mul]; linarith)

lemma shift_shift_le : shift s (shift t U) ≤ shift (s+t) U := by
  refine shift_le_iff.mpr fun q hq ↦ ?_
  rw [qshift_shift]
  exact shift_anti (add_le_add_left hq _)

/-- Shifts commute exactly even at irrational boundaries. -/
lemma shift_comm : shift s (shift t U) = shift t (shift s U) := by
  apply le_antisymm
  all_goals
    refine shift_le_iff.mpr fun q hq ↦ ?_
    rw [← shift_qshift]
    exact shift_mono (qshift_le_shift hq)

end

lemma le_shift_shift (h : s+t < a) : shift a U ≤ shift s (shift t U) := by
  obtain ⟨q, hq, hqa⟩ := exists_depth_between p (show s < a-t by linarith)
  apply le_trans _ (qshift_le_shift hq.le)
  rw [qshift_shift]
  exact shift_anti (by linarith)

lemma between_std_iff : Between 0 b U ↔ shift b (std p M) ≤ U ∧ U ≤ std p M := by
  rw [Between, shift_zero]

lemma between_std (ha : a ≤ 0) (hb : 0 ≤ b) : Between a b (std p M) :=
  ⟨shift_le hb, le_shift ha⟩

lemma Between.isLat (h : Between a b U) : IsLat U := ⟨_, _, h⟩

lemma Between.mono (h : Between a b U) (ha : c ≤ a) (hb : b ≤ d) : Between c d U :=
  ⟨le_trans (shift_anti hb) h.1, le_trans h.2 (shift_anti ha)⟩

lemma Between.shift (h : Between a b U) (ha : c ≤ s+a) (hb : s+b < d) :
    Between c d (shift s U) :=
  ⟨le_trans (le_shift_shift hb) (shift_mono h.1),
    le_trans (shift_mono h.2) ((shift_shift_le ..).trans (shift_anti ha))⟩

lemma Between.qshift (h : Between a b U) (q : ℚ) :
    Between (q * logP p + a) (q * logP p + b) (qshift q U) := by
  rw [Between, ← qshift_shift, ← qshift_shift]
  exact ⟨qshift_mono h.1, qshift_mono h.2⟩

lemma Between.sup (hU : Between a b U) (hV : Between a b V) : Between a b (U ⊔ V) :=
  ⟨le_trans hU.1 le_sup_left, sup_le hU.2 hV.2⟩

lemma Between.inf (hU : Between a b U) (hV : Between a b V) : Between a b (U ⊓ V) :=
  ⟨le_inf hU.1 hV.1, le_trans inf_le_left hU.2⟩

lemma Between.map (h : Between a b U) {f : Loc p M →ₗ[AinfC p] Loc p N}
    (hf : (std p M).map f = std p N) :
    Between a b (U.map f) := by
  rw [Between, ← hf, ← map_shift, ← map_shift]
  exact ⟨Submodule.map_mono h.1, Submodule.map_mono h.2⟩

lemma Between.comap (h : Between a b U) {f : Loc p N →ₗ[AinfC p] Loc p M}
    (hf : (std p M).comap f = std p N) :
    Between a b (U.comap f) := by
  rw [Between, ← hf, ← comap_shift, ← comap_shift]
  exact ⟨Submodule.comap_mono h.1, Submodule.comap_mono h.2⟩

variable (p M) in
lemma isLat_std : IsLat (std p M) := (between_std le_rfl le_rfl).isLat

lemma IsLat.shift (h : IsLat U) (s : ℝ) : IsLat (shift s U) := by
  obtain ⟨_, _, hu⟩ := h
  exact (hu.shift le_rfl (lt_add_one _)).isLat

lemma IsLat.qshift (h : IsLat U) (q : ℚ) : IsLat (qshift q U) := by
  rw [← shift_q]
  exact h.shift _

lemma IsLat.both (hU : IsLat U) (hV : IsLat V) :
    ∃ a b, Between a b U ∧ Between a b V := by
  obtain ⟨a, b, hu⟩ := hU
  obtain ⟨c, d, hv⟩ := hV
  exact ⟨_, _, hu.mono (min_le_left ..) (le_max_left ..),
    hv.mono (min_le_right ..) (le_max_right ..)⟩

lemma IsLat.sup (hU : IsLat U) (hV : IsLat V) : IsLat (U ⊔ V) := by
  obtain ⟨_, _, hu, hv⟩ := hU.both hV
  exact (hu.sup hv).isLat

lemma IsLat.inf (hU : IsLat U) (hV : IsLat V) : IsLat (U ⊓ V) := by
  obtain ⟨_, _, hu, hv⟩ := hU.both hV
  exact (hu.inf hv).isLat

lemma between_q : Between (q * logP p) (r * logP p) U ↔
    qshift r (std p M) ≤ U ∧ U ≤ qshift q (std p M) := by
  rw [Between, shift_q, shift_q]

lemma isLat_iff : IsLat U ↔
    ∃ q r : ℚ, qshift r (std p M) ≤ U ∧ U ≤ qshift q (std p M) := by
  constructor
  · rintro ⟨a, b, hu⟩
    obtain ⟨q, hq⟩ := exists_depth_lt p a
    obtain ⟨r, hr⟩ := exists_lt_depth p b
    exact ⟨_, _, between_q.mp (hu.mono hq.le hr.le)⟩
  · rintro ⟨_, _, hu⟩
    exact (between_q.mpr hu).isLat

end OAI.NumberTheory.Langlands.Digit
