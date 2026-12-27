module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Mesh

/-!
# Lengths as cell counts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-! ## Aligned counts -/

lemma Aligned.mul_nat {n : ℕ} {x : ℝ} (h : Aligned n x) (a : ℕ) : Aligned n (a * x) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨a*z, by push_cast; rw [hz]; ring⟩

lemma Aligned.nat {n : ℕ} {x : ℝ} (h : Aligned n x) (hx : 0 ≤ x) :
    ∃ k : ℕ, x * n = k := by
  obtain ⟨z,hz⟩ := h
  have : (0:ℝ) ≤ z := by rw [hz]; positivity
  lift z to ℕ using (by exact_mod_cast this)
  exact ⟨z,by rw [← hz]; norm_cast⟩

lemma Aligned.succ_nat {n : ℕ} {x : ℝ} (h : Aligned n x) (hx : -1 ≤ x) :
    ∃ k : ℕ, (x+1) * n = k := by
  obtain ⟨z,hz⟩ := h
  exact Aligned.nat ⟨z+n, by push_cast; rw [hz]; ring⟩ (by linarith)

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r)

/-- Grid point of the age interval. -/
structure Point (y : ℝ) : Prop where
  nonneg : 0 ≤ y
  le : y ≤ 1
  align : Aligned M.n y

/-- Valid column interval. -/
structure Valid (S : Span) : Prop where
  left : -1 ≤ S.lo
  le : S.lo ≤ S.hi
  right : S.hi ≤ 1
  align : AlignedSpan M.n S

lemma lower_mul (a) : M.lower a * M.n = a := by rw [lower,mul_assoc,M.step_mul,mul_one]

lemma upper_mul (a : M.Age) : M.upper a * M.n = a + 1 := by
  rw [upper,add_mul,M.lower_mul,M.step_mul]

@[simp]
lemma mem_young {a y} : a ∈ M.young y ↔ M.upper a ≤ y := by simp [young]

lemma young_mono : Monotone M.young :=
  fun _ _ h _ ha ↦ M.mem_young.mpr ((M.mem_young.mp ha).trans h)

lemma young_card {y} (hy : M.Point y) : ((M.young y).card : ℝ) = y * M.n := by
  obtain ⟨k,hk⟩ := hy.align.nat hy.nonneg
  have le : k ≤ M.n := by exact_mod_cast
    (show (k:ℝ) ≤ M.n from hk ▸ mul_le_of_le_one_left M.n_pos.le hy.le)
  have : M.young y = (univ.filter (fun a ↦ a.val < k)) := by
    ext a
    simp only [mem_young, mem_filter, mem_univ,true_and]
    rw [← mul_le_mul_iff_left₀ M.n_pos, hk, M.upper_mul]
    exact_mod_cast Iff.rfl
  rw [this, Fin.card_filter_val_lt, min_eq_right le,hk]

lemma e_young {y} (hy : M.Point y) : 𝔼 a, ind (a ∈ M.young y) = y := by
  rw [e_ind, M.young_card hy, M.card_age, mul_div_cancel_right₀ _ M.n_pos.ne']

lemma ε_point : M.Point r.ε := ⟨r.ε_pos.le,r.ε_lt.le,M.align⟩

lemma coarse_point (j : ℕ) (hj : j ≤ r.k) : M.Point ((j:ℝ)/r.k) := by
  refine ⟨by positivity, (div_le_one (by exact_mod_cast r.k_pos)).mpr (by exact_mod_cast hj), ?_⟩
  simpa only [Round.ε, mul_one_div] using M.align.mul_nat j

lemma slot_lo (c : M.Col ⊥) : ((M.slot c).lo + 1) * M.n = c := by
  change (_ - 1 + 1) * _ = _
  rw [sub_add_cancel,mul_assoc,M.step_mul,mul_one]

lemma slot_hi (c : M.Col ⊥) : ((M.slot c).hi + 1) * M.n = c + 1 := by
  change ((M.slot c).lo + M.step + 1) * _ = _
  rw [add_right_comm,add_mul,M.slot_lo,M.step_mul]

lemma slot_left (c) : -1 ≤ (M.slot c).lo := by
  change -1 ≤ _ - 1
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.val) M.step_pos.le]

lemma slot_right (c) : (M.slot c).hi ≤ 1 := by
  have : (c.val:ℝ) + 1 ≤ 2*M.n := by exact_mod_cast (show c.val+1 ≤ 2*M.n from c.isLt)
  rw [← M.slot_hi, mul_le_mul_iff_left₀ M.n_pos] at this
  linarith

lemma slot_sep {c d} (h : c < d) : (M.slot c).hi ≤ (M.slot d).lo := by
  rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos, M.slot_hi,M.slot_lo]
  exact_mod_cast (show c.val+1 ≤ d.val from h)

lemma slot_len (c) : (M.slot c).hi - (M.slot c).lo = M.step := add_sub_cancel_left _ _

lemma mem_cols {c S} : c ∈ M.cols ⊥ S ↔ M.slot c ≤ S := by simp [cols]

@[simp]
lemma cols_coe (i : ι) (S) : M.cols i S = univ := rfl

lemma cols_card {S} (hS : M.Valid S) : ((M.cols ⊥ S).card : ℝ) = S.len * M.n := by
  obtain ⟨a,ha⟩ := hS.align.1.succ_nat hS.left
  obtain ⟨b,hb⟩ := hS.align.2.succ_nat (hS.left.trans hS.le)
  have le : a ≤ b := by
    exact_mod_cast (show (a:ℝ) ≤ b by
      rw [← ha, ← hb]
      gcongr
      exact hS.le)
  have top : b ≤ 2*M.n := by
    exact_mod_cast (show (b:ℝ) ≤ 2*M.n by
      rw [← hb]
      gcongr
      linarith [hS.right])
  have eq (c) : c ∈ M.cols ⊥ S ↔ c.val ∈ Ico a b := by
    rw [M.mem_cols, mem_Ico]
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos, M.slot_lo, ha]
    apply and_congr (by exact_mod_cast Iff.rfl)
    rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos, M.slot_hi,hb]
    exact_mod_cast Iff.rfl
  have : (M.cols ⊥ S).card = (Ico a b).card := by
    apply card_bij (fun c _ ↦ c.val)
    · exact fun c hc ↦ (eq c).mp hc
    · exact fun _ _ _ _ h ↦ Fin.ext h
    · exact fun j hj ↦ ⟨⟨j,(mem_Ico.mp hj).2.trans_le top⟩,(eq _).mpr hj,rfl⟩
  rw [this,Nat.card_Ico, Nat.cast_sub le, ← ha, ← hb, Span.len]
  ring

lemma e_cols {S} (hS : M.Valid S) :
    𝔼 c, ind (c ∈ M.cols ⊥ S) = S.len / 2 := by
  rw [e_ind, M.cols_card hS, M.card_col]
  push_cast
  field_simp [M.n_pos.ne']

lemma cols_subset {S T : Span} (h : S ≤ T) :
    M.cols ⊥ S ⊆ M.cols ⊥ T := by
  intro c hc
  rw [M.mem_cols] at hc ⊢
  exact ⟨h.1.trans hc.1,hc.2.trans h.2⟩

lemma cols_inf (S T) :
    M.cols ⊥ (S ⊓ T) = M.cols ⊥ S ∩ M.cols ⊥ T := by
  ext c
  simp only [M.mem_cols, mem_inter]
  change (max _ _ ≤ _ ∧ _ ≤ min _ _) ↔ ((_ ≤ _ ∧ _) ∧ (_ ≤ _ ∧ _))
  rw [max_le_iff, le_min_iff, and_and_and_comm]

lemma Valid.inf {M : Mesh r} {S T} (hs : M.Valid S) (ht : M.Valid T)
    (h : S.lo ≤ T.hi) (h' : T.lo ≤ S.hi) : M.Valid (S ⊓ T) := by
  refine ⟨hs.left.trans (le_max_left _ _), max_le (le_min hs.le h) (le_min h' ht.le),
    (min_le_left _ _).trans hs.right, ?_, ?_⟩
  · change Aligned _ (max _ _)
    cases max_choice S.lo T.lo with
    | inl e => rw [e]; exact hs.align.1
    | inr e => rw [e]; exact ht.align.1
  · change Aligned _ (min _ _)
    cases min_choice S.hi T.hi with
    | inl e => rw [e]; exact hs.align.2
    | inr e => rw [e]; exact ht.align.2

lemma strip_valid (b c) : M.Valid (strip r b c) := by
  have := abs_le.mp (r.center_bound b c)
  refine ⟨?_,?_,?_,M.strip_aligned b c⟩ <;> simp only [strip] <;> linarith [r.ε_pos]

lemma right_valid : M.Valid (right r) :=
  ⟨show _ ≤ r.ε / 2 by linarith [r.ε_pos],
    show r.ε/2 ≤ 1 by linarith [r.ε_lt], le_rfl, M.right_aligned⟩

lemma window_valid (b) : M.Valid (window r b) := by
  have := abs_le.mp (r.mid_bound b)
  have hs : (1-r.ε)^2 ≤ 1 := by nlinarith [r.ε_pos,r.ε_lt]
  refine ⟨?_,?_,?_,M.window_aligned b⟩ <;> simp only [window] <;> linarith [r.ε_pos,r.ε_lt]

end Mesh

lemma strip_wrap (r : Round ι) (b c) :
    (strip r b c).lo ≤ - (r.ε / 2) ∧ r.ε / 2 ≤ (strip r b c).hi := by
  have := abs_le.mp (r.center_bound b c)
  simp only [strip]
  constructor <;> linarith

lemma window_strip (r : Round ι) (b c) : window r b ≤ strip r b c := by
  have := abs_le.mp (r.center_close b c)
  constructor <;> simp only [strip,window] <;> linarith

lemma strip_len (r : Round ι) (b c) : (strip r b c).len = 1 := by
  simp only [strip,Span.len]
  ring

lemma window_len (r : Round ι) (b) : (window r b).len = 1-r.ε := by
  simp only [window,Span.len]
  ring

lemma mini_len (s : Stage r) (a) :
    (mini s a).len = (1-r.ε) * (a.width / s.ℓ) := by
  rw [← window_len r a.bin,Span.len,Span.len]
  exact (sub_mul _ _ _).symm

lemma mini_len_pos (s : Stage r) (a) : 0 < (mini s a).len := by
  rw [mini_len]
  exact mul_pos r.one_sub_pos (div_pos a.width_pos s.ℓ_pos)

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)

include M in
lemma probeDepth_pos (i a t) : 0 < probeDepth s i a t :=
  div_pos (a.depth_pos M.ok i _) (s.depth_pos ..)

include M in
lemma mini_small {a : Entry r} (h : a.time < s.turn ⊥) :
    -(r.ε / 2) ≤ (mini s a).lo ∧ (mini s a).hi ≤ r.ε / 2 := by
  have hs : a.width / s.ℓ ≤ r.ε / 2 :=
    ((div_le_iff₀ s.ℓ_pos).mpr (a.width_sep h)).trans
      (by nlinarith [r.ε_pos,r.ε_le])
  have hp := (div_pos a.width_pos s.ℓ_pos).le
  have vl := mul_le_mul_of_nonneg_right (M.window_valid a.bin).left hp
  have vr := mul_le_mul_of_nonneg_right (M.window_valid a.bin).right hp
  simp only [mini]
  constructor <;> linarith

include M in
lemma mini_strip {a : Entry r} (h : a.time < s.turn ⊥) (b c) : mini s a ≤ strip r b c :=
  ⟨(strip_wrap r b c).1.trans (M.mini_small s h).1,
    (M.mini_small s h).2.trans (strip_wrap r b c).2⟩

lemma mini_valid {a : Entry r} (h : a.time ≤ s.turn ⊥) : M.Valid (mini s a) := by
  have hs := (div_le_one s.ℓ_pos).mpr (a.width_bound h)
  have hp := (div_pos a.width_pos s.ℓ_pos).le
  have vl := mul_le_mul_of_nonneg_right (M.window_valid a.bin).left hp
  have vr := mul_le_mul_of_nonneg_right (M.window_valid a.bin).right hp
  refine ⟨?_,(sub_pos.mp (mini_len_pos s a)).le,?_, M.mini_aligned ..⟩ <;>
    simp only [mini] <;> linarith

include M in
lemma probe_small {a : Entry r} {i} (h : a.time < s.turn i) (t) : probeDepth s i a t ≤ r.ε :=
  ((div_le_iff₀ (s.depth_pos ..)).mpr
    ((a.depth_le M.ok i _).trans (a.depth_sep i h))).trans
      (by nlinarith [r.ε_pos,r.ε_lt])

lemma probe_point {a : Entry r} {i} (h : a.time ≤ s.turn i) (t) : M.Point (probeDepth s i a t) :=
  ⟨(M.probeDepth_pos ..).le,
   (div_le_one (s.depth_pos ..)).mpr ((a.depth_le M.ok i _).trans (a.depth_bound i h)),
   M.probe_aligned ..⟩

lemma e_strip_pair (b c d) :
    𝔼 z, ind (z ∈ M.cols ⊥ (strip r b c) ∧ z ∈ M.cols ⊥ (strip r b d)) =
      (1 - |r.center b c - r.center b d|) / 2 := by
  have w := strip_wrap r b c
  have v := strip_wrap r b d
  simp only [← mem_inter, ← M.cols_inf]
  rw [M.e_cols ((M.strip_valid b c).inf (M.strip_valid b d)
    (by linarith [r.ε_pos]) (by linarith [r.ε_pos]))]
  congr 1
  change min _ _ - max _ _ = _
  simp only [strip]
  obtain h|h := le_total (r.center b c) (r.center b d)
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

lemma e_strip_right (b c) :
    𝔼 z, ind (z ∈ M.cols ⊥ (strip r b c) ∧ z ∈ M.cols ⊥ (right r)) =
      (r.center b c + (1-r.ε)/2) / 2 := by
  have v := M.strip_valid b c
  have w := strip_wrap r b c
  simp only [← mem_inter, ← M.cols_inf]
  rw [M.e_cols (v.inf M.right_valid (v.le.trans v.right) w.2)]
  congr 1
  change min _ 1 - max _ (r.ε/2) = _
  rw [min_eq_left v.right,max_eq_right (by linarith [r.ε_pos])]
  simp only [strip]
  ring

lemma cover_pos {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) :
    ∃ a : M.Age, M.lower a < t ∧ t ≤ M.upper a := by
  have h := mul_pos hp M.n_pos
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr h).ne'
  have hc := Nat.ceil_le.mpr (mul_le_of_le_one_left M.n_pos.le ht)
  rw [ha] at hc
  refine ⟨⟨a,hc⟩,?_,?_⟩
  · rw [← mul_lt_mul_iff_left₀ M.n_pos,M.lower_mul]
    change (a:ℝ) < _
    have hh := Nat.ceil_lt_add_one h.le
    rw [ha] at hh; push_cast at hh; linarith
  · rw [← mul_le_mul_iff_left₀ M.n_pos,M.upper_mul]
    simpa [ha] using Nat.le_ceil (t * M.n)

lemma cover {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ 1) :
    ∃ a : M.Age, M.lower a ≤ t ∧ t ≤ M.upper a := by
  obtain rfl|h := hp.eq_or_lt
  · exact ⟨0, by simp [lower], (M.upper_pos _).le⟩
  · obtain ⟨a,ha,hb⟩ := M.cover_pos h ht
    exact ⟨a,ha.le,hb⟩

lemma lower_point (a) : M.Point (M.lower a) :=
  ⟨M.lower_nonneg a, (M.lower_lt a).le.trans (M.upper_le a), a, by simp [M.lower_mul]⟩

lemma upper_point (a) : M.Point (M.upper a) :=
  ⟨(M.upper_pos a).le, M.upper_le a, a.val + 1, by simp [M.upper_mul]⟩

lemma peak {F : Finset M.Age} (h : F.Nonempty)
    (hd : ∀ a ∈ F, ∀ b ≤ a, b ∈ F) :
    M.upper (F.max' h) = (𝔼 a, ind (a ∈ F)) := by
  have eq : M.young (M.upper (F.max' h)) = F := by
    ext b
    rw [M.mem_young, M.upper_mono.le_iff_le]
    exact ⟨hd _ (F.max'_mem h) b,F.le_max' b⟩
  simpa only [eq] using (M.e_young (M.upper_point (F.max' h))).symm

end Mesh
end BSD.H.Restrict.Geo

/-!
# Mask relations and areas
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)

/-! ## Relations -/

lemma mem_initial {i z} : z ∈ M.initial i ↔ z.2 ∈ M.young r.ε := by
  simp only [initial, mem_product, mem_univ,true_and]

lemma mem_central {i z b} : z ∈ M.central i b ↔
    z.1 ∈ M.cols i (window r b) ∧ z ∉ M.initial i := by
  simp only [central, mem_product, mem_compl, M.mem_initial]

lemma central_coe (i : ι) (b b') : M.central i b = M.central i b' := rfl

lemma probe_initial {j : Entry r} {i} (hj : j.time < s.turn i) (d) :
    M.probe s i j d ⊆ M.initial i := by
  intro z hz
  exact M.mem_initial.mpr (M.young_mono (M.probe_small s hj d) (mem_product.mp hz).2)

lemma pilot_initial : M.pilot ⊆ M.initial ⊥ :=
  fun _ h ↦ M.mem_initial.mpr (mem_product.mp h).2

lemma probe_pilot {z} {j : Entry r} {d} (hj : j.time < s.turn ⊥)
     (h : z ∈ M.probe s ⊥ j d) (h' : z ∈ M.pilot) : False := by
  have le := (M.mem_cols.mp (mem_product.mp h').1).1
  have hi := (M.mem_cols.mp (mem_product.mp h).1).2.trans (M.mini_small s hj).2
  change r.ε/2 ≤ (M.slot z.1).lo at le
  linarith [M.slot_len z.1,M.step_pos]

variable {M s}

lemma band_of_central_bot {b} {x : M.Pixel} (h : M.site x ⊥ ∈ M.central ⊥ b) (c) :
    M.Band b c x :=
  M.cols_subset (window_strip r b c) (M.mem_central.mp h).1

lemma Central.band {b x} (h : M.Central b x) (c) : M.Band b c x :=
  band_of_central_bot (h ⊥) c

lemma Central.active {b x} (h : M.Central b x) (i) : M.Active b x i :=
  fun l _ ↦ h l

variable {P : M.Scheme s}

lemma Probe.band {b x i j} (h : M.Probe s P b i j x) (c) : M.Band b c x := by
  obtain rfl|lt := (bot_le (a:=i)).eq_or_lt
  · exact M.cols_subset (M.mini_strip s (P.small ..) b c) (mem_product.mp h.2).1
  exact band_of_central_bot (h.1 ⊥ lt) c

lemma Probe.higher {b x i j l} (h : M.Probe s P b i j x) (hl : i < l) :
    ¬ M.Active b x l :=
  fun ha ↦ (M.mem_central.mp (ha i hl)).2 (M.probe_initial s (P.small ..) _ h.2)

lemma Probe.not_pilot {b x i j} (h : M.Probe s P b i j x) : ¬ M.Pilot x := by
  obtain rfl|lt := (bot_le (a:=i)).eq_or_lt
  · exact M.probe_pilot s (P.small ..) h.2
  exact fun hp ↦ (M.mem_central.mp (h.1 ⊥ lt)).2 (M.pilot_initial hp)

lemma Pilot.higher {x} (h : M.Pilot x) (b) {l} (hl : ⊥ < l) : ¬ M.Active b x l :=
  fun ha ↦ (M.mem_central.mp (ha ⊥ hl)).2 (M.pilot_initial h)

variable (M s)

lemma active_bot (b x) : M.Active b x ⊥ := fun _ h ↦ (h.not_ge bot_le).elim

lemma probe_bot (P : M.Scheme s) (b j x) :
    M.Probe s P b ⊥ j x ↔ M.site x ⊥ ∈ M.probe s ⊥ (P.pick ⊥ x.1 j.1) j.2 :=
  and_iff_right (M.active_bot b x)

lemma active_congr (b) {x y i} (h : ∀ l < i, M.site x l = M.site y l) :
    M.Active b x i ↔ M.Active b y i :=
  forall₂_congr fun l hl ↦ by rw [h l hl]

/-! ## Areas -/

lemma e_product {i} (C : Finset (M.Col i)) (A : Finset M.Age) :
    𝔼 z, ind (z ∈ C ×ˢ A) = (𝔼 c, ind (c ∈ C)) * 𝔼 a, ind (a ∈ A) := by
  rw [e_prod]
  simp only [mem_product, ind_and, ← mul_expect, ← expect_mul]

lemma e_initial (i) : 𝔼 z, ind (z ∈ M.initial i) = r.ε := by
  rw [e_prod]
  simp only [M.mem_initial, M.e_young M.ε_point,Fintype.expect_const]

lemma area_initial (i) : M.area s i * (M.initial i).card = areaAll s i * r.ε := by
  rw [M.area_card,M.e_initial]

lemma e_cols_coe (i : ι) (S) :
    𝔼 c, ind (c ∈ M.cols i S) = 1 := by simp [ind]

omit [LinearOrder ι] [Fintype ι] in
lemma p_bot (a : Entry r) (t) :
    a.p ⊥ t = a.depth ⊥ t * ((1-r.ε)*a.width) / r.W * r.tint := by
  rw [Entry.p,Entry.mass,_root_.ite_eq_left rfl,Entry.depth]
  ring

omit [LinearOrder ι] [Fintype ι] in
lemma p_coe (a : Entry r) (i : ι) (t) : a.p i t = a.depth i t := by
  rw [Entry.p,Entry.mass,_root_.ite_eq_right WithBot.coe_ne_bot,mul_one,Entry.depth]

lemma area_probe {a : Entry r} {i} (h : a.time ≤ s.turn i) (t) :
    M.area s i * (M.probe s i a t).card = a.p i t := by
  rw [M.area_card, probe, M.e_product, M.e_young (M.probe_point s h t), areaAll]
  cases i with
  | bot =>
    rw [M.e_cols (M.mini_valid s h), mini_len, _root_.ite_eq_left rfl, s.v_bot,p_bot,
      show probeDepth s ⊥ a t = a.depth ⊥ t / s.h from rfl]
    field_simp [s.h_pos.ne',s.ℓ_pos.ne',M.ok.W_pos.ne']
  | coe i =>
    rw [M.e_cols_coe, _root_.ite_eq_right WithBot.coe_ne_bot,s.v_coe,p_coe,probeDepth,
      one_mul,one_mul,mul_div_cancel₀ _ (s.depth_pos ..).ne']

/-- Fraction of sites selected by the fresh shape. Deterministic
across bins and stages. -/
def portion (r : Round ι) (i : WithBot ι) (y : ℝ) : ℝ :=
  (if i = ⊥ then (1-r.ε)/2 else 1) * y

lemma portion_bounds {y} (hy : M.Point y) (i) :
    portion r i y ∈ Set.Icc (0:ℝ) 1 := by
  unfold portion
  split
  · constructor
    · exact mul_nonneg (by linarith [r.ε_lt]) hy.nonneg
    · exact (mul_le_of_le_one_left hy.nonneg (by linarith [r.ε_pos])).trans hy.le
  · rw [one_mul]
    exact ⟨hy.nonneg,hy.le⟩

lemma area_fresh {y} (hy : M.Point y) (i b) :
    M.area s i * (M.fresh i b y).card = areaAll s i * portion r i y := by
  rw [M.area_card, fresh, M.e_product, M.e_young hy, portion]
  cases i with
  | bot => rw [M.e_cols (M.window_valid b), window_len, _root_.ite_eq_left rfl]
  | coe i => rw [M.e_cols_coe, _root_.ite_eq_right WithBot.coe_ne_bot]

/-! ## Energies and losses -/

lemma e_band (b c) (f : M.Ages → ℝ) :
    𝔼 x, ind (M.Band b c x) * f x.1 = (𝔼 a, f a) / 2 := by
  rw [e_prod]
  simp only [Band, ← expect_mul, M.e_cols (M.strip_valid ..), strip_len, ← mul_expect]
  ring

lemma e_band_ξ (b c) :
    𝔼 x, ind (M.Band b c x) * M.ξ x.1 = M.μ / 2 := by
  rw [μ, M.e_band]

lemma e_band_pair (b c d) :
    𝔼 x, ind (M.Band b c x ∧ M.Band b d x) * (M.ξ x.1)^2 =
      (1 - |r.center b c - r.center b d|) / 2 * M.ν := by
  rw [e_prod, ν]
  simp only [Band, ← expect_mul, M.e_strip_pair, ← mul_expect]

lemma e_glow :
    M.glow = 𝔼 x : M.Ages, ind (x ⊥ ∈ M.young r.ε) * (M.ξ x)^2 := by
  rw [glow]
  apply expect_congr rfl; intro x _
  by_cases h : x ⊥ ∈ M.young r.ε <;> simp only [h,ind] <;> norm_num

lemma e_band_pilot (b c) :
    𝔼 x, ind (M.Band b c x ∧ M.Pilot x) * (M.ξ x.1)^2 =
      (r.center b c + (1-r.ε)/2) / 2 * M.glow := by
  rw [e_prod, M.e_glow, mul_expect]
  apply expect_congr rfl; intro x _
  rw [← M.e_strip_right, expect_mul]
  apply expect_congr rfl; intro z _
  rw [Pilot,pilot,mem_product,← and_assoc,ind_and,mul_assoc]
  rfl

def Old (A : Set (WithBot ι)) (x : M.Ages) : Prop :=
  ∀ i ∈ A, x i ∉ M.young r.ε

lemma central_iff (b x) :
    M.Central b x ↔ x.2 ∈ M.cols ⊥ (window r b) ∧ M.Old Set.univ x.1 := by
  simp only [Central, M.mem_central, M.mem_initial, Old, Set.mem_univ, forall_const,
    forall_and]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h ↦ h ⊥, fun h i ↦ ?_⟩
  cases i
  · exact h
  · exact mem_univ _

lemma young_loss (A) :
    𝔼 x, ind (¬ M.Old A x) ≤ r.D * r.ε := by
  calc
    _ ≤ 𝔼 x : M.Ages, ∑ i, ind (x i ∈ M.young r.ε) := by
      apply expect_le_expect; intro x _
      by_cases h : ¬M.Old A x
      · rw [ind_yes h]
        unfold Old at h
        push Not at h
        obtain ⟨i,_,hi⟩ := h
        rw [← ind_yes hi]
        exact single_le_sum (f:=fun i ↦ ind (x i ∈ M.young r.ε))
          (fun _ _ ↦ ind_nonneg _) (mem_univ i)
      · rw [ind_no h]
        exact sum_nonneg (fun _ _ ↦ ind_nonneg _)
    _ = _ := by
      have he (i) : (𝔼 x : M.Ages, ind (x i ∈ M.young r.ε)) = r.ε :=
        (M.e_age i (fun a ↦ ind (a ∈ M.young r.ε))).trans (M.e_young M.ε_point)
      simp only [expect_sum_comm, he, sum_const,card_univ,card_ax r,nsmul_eq_mul]

lemma central_loss (b c) :
    𝔼 x, ind (M.Band b c x ∧ ¬M.Central b x) ≤ (r.D+1) * r.ε := by
  calc
    _ ≤ 𝔼 x, ((ind (M.Band b c x) - ind (x.2 ∈ M.cols ⊥ (window r b))) +
        ind (¬M.Old Set.univ x.1)) := by
      apply expect_le_expect; intro x _
      rw [M.central_iff]
      by_cases h : x.2 ∈ M.cols ⊥ (window r b)
      · have hb : M.Band b c x := M.cols_subset (window_strip r b c) h
        simp only [hb,h,true_and,sub_self,zero_add,le_refl]
      · simp only [h,false_and,not_false_eq_true,and_true]
        rw [ind_no not_false, sub_zero]
        exact le_add_of_nonneg_right (ind_nonneg _)
    _ ≤ _ := by
      rw [e_prod]
      simp only [Band,expect_add_distrib,expect_sub_distrib,M.e_cols (M.strip_valid b c),
        M.e_cols (M.window_valid b),strip_len,window_len,Fintype.expect_const]
      linarith [M.young_loss Set.univ,r.ε_pos]

/-- Age energy at an axis, restricted on earlier axes and with own
age limited through y. -/
def energy (i : WithBot ι) (y : ℝ) : ℝ :=
  𝔼 x : M.Ages, ind (M.Old (Set.Iio i) x ∧ x i ∈ M.young y) * (M.ξ x)^2

lemma glow_eq : M.glow = M.energy ⊥ r.ε := by
  rw [M.e_glow,energy]
  simp [Old]

variable (P : M.Scheme s)

lemma probe_iff (b i j x) :
    M.Probe s P b i j x ↔
     x.2 ∈ M.cols ⊥ (if i = ⊥ then mini s (P.pick i x.1 j.1) else window r b) ∧
     M.Old (Set.Iio i) x.1 ∧ x.1 i ∈ M.young (probeDepth s i (P.pick i x.1 j.1) j.2) := by
  cases i with
  | bot =>
    rw [M.probe_bot,probe,mem_product,_root_.ite_eq_left rfl]
    simp only [Set.Iio_bot,Old,Set.notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
    rfl
  | coe i =>
    rw [Probe,probe,mem_product,cols_coe,and_iff_right (mem_univ _),
        _root_.ite_eq_right WithBot.coe_ne_bot, ← and_assoc]
    refine and_congr ?_ Iff.rfl
    simp only [Active,M.mem_central,M.mem_initial,Old,Set.mem_Iio,forall_and]
    refine and_congr ?_ Iff.rfl
    refine ⟨fun h ↦ h ⊥ (WithBot.bot_lt_coe i), fun h l _ ↦ ?_⟩
    cases l
    · exact h
    · exact mem_univ _

lemma e_power (b i j) :
    𝔼 x, ind (M.Probe s P b i j x) * (M.ξ x.1)^2 = M.power s P b i j := by
  rw [power]
  apply expect_congr rfl; intro x _
  simp [ind]

lemma price_eq (i j b) :
    (M.game s P i).price j = s.T^2 * M.power s P b i j / M.ν := by
  change s.T^2 * M.power s P 0 i j / M.ν = _
  rw [← M.e_power,← M.e_power, e_prod, e_prod]
  simp only [M.probe_iff, ind_and, ← expect_mul]
  split
  · rfl
  · simp only [M.e_cols (M.window_valid _),window_len]

lemma power_le (b i j) : M.power s P b i j ≤ M.ν := by
  calc
    _ = _ := (M.e_power ..).symm
    _ ≤ 𝔼 x : M.Pixel, (M.ξ x.1)^2 := expect_le_expect (fun _ _ ↦
      mul_le_of_le_one_left (sq_nonneg _) (ind_le _))
    _ = _ := by rw [e_prod, ν]; simp only [Fintype.expect_const]

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
