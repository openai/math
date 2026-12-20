module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Pace
import OAI.NumberTheory.BSD.RADCOM.C04.IndexExists
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Folner

open Filter Finset Classical
open scoped Topology

/-! ### Cubes -/

/-- A sequence of polynomial growth exhibits arbitrarily small
multiplicative growth across any fixed step. -/
lemma slow_growth (d H : ℕ) {r : ℝ} (hr : 1 < r) (f : ℕ → ℕ) (hf : 0 < f 0)
    (hp : ∀ n, f n ≤ (n+1)^d) : ∃ n, (f (n+H) : ℝ) < r * f n := by
  have hr' : 0 < r := one_pos.trans hr
  by_contra! hg
  have hge (k : ℕ) : r^k ≤ (f (H*k) : ℝ) := by
    induction k with
    | zero => simpa using (Nat.one_le_cast.mpr hf : 1 ≤ (f 0 : ℝ))
    | succ k ih =>
      rw [pow_succ', Nat.mul_succ]
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (hg _)
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul
    (((H:ℝ)+1)^d)
  rw [mul_zero] at hlim
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds one_pos))).exists
  rw [← mul_div_assoc, div_lt_one (pow_pos hr' _), ← mul_pow] at h
  refine h.not_ge ((hge k).trans ?_)
  exact_mod_cast (hp (H*k)).trans (Nat.pow_le_pow_left
    (by rw [add_mul, one_mul]; omega : H*k+1 ≤ (H+1)*k) d)

section cube
variable {ι : Type} [Fintype ι]

/-- Box sums in directions δ. -/
def cube (δ : ι → TI) (n : ℕ) : Finset TI :=
  univ.image fun k : ι → Fin (n+1) => ∑ i, (k i).val • δ i

lemma cube_nonempty (δ : ι → TI) (n) : (cube δ n).Nonempty :=
  univ_nonempty.image _

lemma slow_cube (δ : ι → TI) (H : ℕ) {r} (hr : 1 < r) :
    ∃ n, (#(cube δ (n+H)) : ℝ) < r * #(cube δ n) := by
  refine slow_growth (Fintype.card ι) H hr (fun n => #(cube δ n))
    (card_pos.mpr (cube_nonempty ..)) ?_
  intro n
  refine card_image_le.trans ?_
  simp [Fintype.card_pi]

variable {δ : ι → TI} {n m : ℕ} {x : TI}

lemma cube_mono (h : n ≤ m) : cube δ n ⊆ cube δ m := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun i => ⟨(k i).val, by omega⟩, mem_univ _, rfl⟩

lemma cube_add (hx : x ∈ cube δ n) (i) (h : n < m) : x + δ i ∈ cube δ m := by
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨fun j => ⟨(k j).val + if i = j then 1 else 0, by split <;> omega⟩,
    mem_univ _, ?_⟩
  simp [add_smul, ite_smul, sum_add_distrib]

lemma cube_wt (hx : x ∈ cube δ n) (h : ∀ i, TI.wt (δ i) = 0) : TI.wt x = 0 := by
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  simp [h]

lemma legalize {G s} {a b : ι → TI} (ha : ∀ i, TI.Legal G s (a i))
    (hb : ∀ i, TI.Legal G s (b i)) (n) :
    ∃ c, TI.Legal G s c ∧ ∀ x ∈ cube (a-b) n, TI.Legal G s (c + x) := by
  refine ⟨∑ i, n • b i, TI.Legal.sum (fun i _ => (hb i).nsmul n), ?_⟩
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  rw [← sum_add_distrib]
  refine TI.Legal.sum fun i _ => ?_
  have hl : (k i).val ≤ n := Nat.lt_succ_iff.mp (k i).isLt
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hl
  have e : n • b i = (k i).val • b i + r • b i := by rw [← add_smul, ← hr]
  rw [e, Pi.sub_apply, smul_sub, add_sub, add_assoc, add_sub_cancel_left]
  exact ((hb i).nsmul _).add ((ha i).nsmul _)

end cube

/-! ### Lifts to indices -/

variable {P : GoodSet} {g : ℕ}

abbrev Leg (P : GoodSet) (g : ℕ) := TI.Legal (· ∈ P) (range g)

/-- Maximum padded width (for a triple with R=M+1, W=M). -/
def cap (g M : ℕ) : Width := ((M:ℝ) • HMat.diagId (range g), M)

/-- Width lives on g axes. -/
def Here (g : ℕ) (X : Width) := Allowed X ∧ X.1.On (range g)

lemma Here.add {X Y} (h : Here g X) (h' : Here g Y) : Here g (X+Y) :=
  ⟨HMat.EntriesIn.add h.1 h'.1, h.2.add h'.2⟩

lemma here_wt {x} (hx : Leg P g x) : Here g (TI.wt x) :=
  ⟨hx.wi.wt_rat, hx.wi.wt_on⟩

lemma here_cap (g M : ℕ) : Here g (cap g M) :=
  ⟨(HMat.entriesIn_diagId _ _).smul (by
     rw [Quaternion.coe_natCast]
     exact natCast_mem ..),
   (HMat.on_diagId _).smul _⟩

lemma eventually_here {X} (h : Allowed X) : ∀ᶠ g in atTop, Here g X := by
  obtain ⟨s, hs⟩ := X.1.exists_on
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with g hg
  exact ⟨h, hs.mono hg⟩

lemma eventually_leg {e} (h : AllowedStep P e) : ∀ᶠ g in atTop, Leg P g e := by
  obtain ⟨s, hs⟩ := h
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with g hg
  exact hs.mono hg

lemma eventually_lift (P) {X} (h : Here g X) :
    ∀ᶠ M in atTop, ∃ x, Leg P g x ∧ TI.wt x = cap g M - X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖X.1‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X.2)] with M h1 h2
  refine TI.exists_wt (GoodSet.exists_mem _) (sub_nonneg.mpr ⟨?_, h2⟩)
    ((here_cap g M).2.sub h.2) (HMat.EntriesIn.sub (here_cap g M).1 h.1)
  exact h.2.le_norm_smul_diagId.trans (smul_le_smul_of_nonneg_right h1 (HMat.diagId_nonneg _))

/-! ### A finite system of requests -/

structure Arrow (P : GoodSet) where
  X : Width
  Y : Width
  e : TI
  edge : Edge P X Y e

def unit (P) {X} (h : Allowed X) : Arrow P :=
  ⟨X, X, 0, h, h, ⟨∅, TI.Legal.zero⟩, by simp⟩

def states (S : Finset (Arrow P)) : Finset Width :=
  S.image Arrow.X ∪ S.image Arrow.Y

lemma state_allowed {S : Finset (Arrow P)} {X} (h : X ∈ states S) : Allowed X := by
  rw [states, mem_union, mem_image, mem_image] at h
  rcases h with ⟨i, _, rfl⟩|⟨i, _, rfl⟩
  · exact i.edge.src
  · exact i.edge.tgt

lemma state_src {S : Finset (Arrow P)} {i} (h : i ∈ S) : i.X ∈ states S :=
  mem_union_left _ (mem_image_of_mem _ h)

lemma state_tgt {S : Finset (Arrow P)} {i} (h : i ∈ S) : i.Y ∈ states S :=
  mem_union_right _ (mem_image_of_mem _ h)

/-- An integer grade strictly increasing across each nonidentity arrow. -/
def grade (S : Finset (Arrow P)) (X : Width) : ℕ :=
  #((states S).filter (· ≤ X))

lemma grade_le (S : Finset (Arrow P)) (X) : grade S X ≤ #(states S) :=
  card_filter_le ..

lemma grade_lt {S : Finset (Arrow P)} {i} (hi : i ∈ S) (hne : i.e ≠ 0) :
    grade S i.X < grade S i.Y := by
  have hxy : i.X < i.Y := by
    obtain ⟨_, hs⟩ := i.edge.step
    rw [← i.edge.add_wt]
    exact lt_add_of_pos_right _ (hs.wt_pos hne)
  refine card_lt_card ⟨?_, ?_⟩
  · intro Z hZ
    obtain ⟨hZ, h⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨hZ, h.trans hxy.le⟩
  · intro h
    exact hxy.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨state_tgt hi, le_rfl⟩))).2

lemma base_lift (S : Finset (Arrow P)) :
    ∀ᶠ g in atTop, (∀ i ∈ S, Leg P g i.e) ∧ ∃ (M : ℕ) (u : Width → TI),
      ∀ X ∈ states S, Leg P g (u X) ∧ TI.wt (u X) = cap g M - X := by
  refine Eventually.and ((eventually_all_finset S).mpr fun i _ =>
    eventually_leg i.edge.step) ?_
  have : ∀ᶠ g in atTop, ∀ X ∈ states S, Here g X :=
    (eventually_all_finset _).mpr fun _ hx => eventually_here (state_allowed hx)
  filter_upwards [this] with g hg
  obtain ⟨M, hM⟩ := ((eventually_all_finset _).mpr fun X hx =>
    eventually_lift P (hg X hx)).exists
  choose! u hu using hM
  exact ⟨M, u, hu⟩

/-- At all sufficiently large dimensions, batches matching every requested
edge, with sizes nearly constant. `L` is the total padded width that makes
the fits exact (not yet multiples of identity; corrected below). -/
lemma batches (S : Finset (Arrow P)) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ g in atTop, ∃ (L : Width) (d : ℕ) (F : Width → Finset TI),
      Here g L ∧ 0 < d ∧
      (∀ X, d ≤ #(F X) ∧ (#(F X) : ℝ) < r * d) ∧
      (∀ X ∈ states S, ∀ x ∈ F X, Leg P g x ∧ TI.wt x = L - X) ∧
      (∀ i ∈ S, ∀ x ∈ F i.X, x - i.e ∈ F i.Y) := by
  filter_upwards [base_lift S] with g hg
  obtain ⟨he, M, u, hu⟩ := hg
  let a (i : S) := u i.val.X
  let b (i : S) := u i.val.Y + i.val.e
  let δ := a - b
  have hδ (i) : TI.wt (δ i) = 0 := by
    dsimp only [δ, Pi.sub_apply, a, b]
    rw [map_sub, map_add, (hu _ (state_src i.2)).2, (hu _ (state_tgt i.2)).2,
      ← i.val.edge.add_wt, sub_add_eq_sub_sub (cap g M), sub_add_cancel, sub_self]
  let H := #(states S)
  obtain ⟨n, hn⟩ := slow_cube δ H hr
  obtain ⟨c, hc, hc'⟩ := legalize (a := a) (b := b)
    (fun i => (hu _ (state_src i.2)).1)
    (fun i => (hu _ (state_tgt i.2)).1.add (he _ i.2)) (n + H)
  have bd (X) : n + grade S X ≤ n + H := Nat.add_le_add_left (grade_le S X) _
  refine ⟨cap g M + TI.wt c, #(cube δ n),
    fun X => (cube δ (n + grade S X)).image (u X + c + ·),
    (here_cap g M).add (here_wt hc), card_pos.mpr (cube_nonempty ..), ?_, ?_, ?_⟩
  · intro X
    rw [card_image_of_injective _ (add_right_injective _)]
    exact ⟨card_le_card (cube_mono (Nat.le_add_right ..)),
      lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (cube_mono (bd X)))) hn⟩
  · intro X hX x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    constructor
    · rw [add_assoc]
      exact (hu X hX).1.add (hc' y (cube_mono (bd X) hy))
    · rw [map_add, map_add, cube_wt hy hδ, add_zero, (hu X hX).2]
      abel
  · intro i hi x hx
    by_cases hz : i.e = 0
    · rw [hz, sub_zero, ← i.edge.add_wt, hz, map_zero, add_zero]
      exact hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨_, cube_add hy ⟨i, hi⟩ (Nat.add_lt_add_left (grade_lt hi hz) n), ?_⟩
    dsimp only [δ, Pi.sub_apply, a, b]
    abel

/-- Final triple for a given cap. -/
def triple (g M : ℕ) (hg : 0 < g) (hM : 0 < M) : Triple :=
  ⟨g, M+1, M, hg, Nat.succ_pos _, hM⟩

lemma cap_fit {g M} (hg hM) {X x} (hx : TI.wt x = cap g M - X) :
    let t := triple g M hg hM
    t.A x = HMat.diagId t.axes + X.1 ∧ t.w x = X.2 := by
  intro t
  have e := congrArg Prod.fst hx
  have e' := congrArg Prod.snd hx
  simp only [TI.wt_fst, TI.wt_snd, cap, Prod.fst_sub, Prod.snd_sub] at e e'
  dsimp only [Triple.A, Triple.w, Triple.axes, t, triple]
  rw [e, e', Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  constructor <;> abel

lemma multiples {d : ℕ} (hd : 0 < d) {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∃ k : ℕ, 0 < k ∧ p (d * k) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact ⟨n+1, Nat.succ_pos _, hn _ ((Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hd))⟩

lemma volume_formula {g d k : ℕ} (hg : 0 < g) (h : 0 < d*k) (m : ℕ) :
    ((m * (k * (d*k+1)^g) : ℕ) : ℝ) * (triple g (d*k) hg h).scale = m / (d:ℝ) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h.ne'
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h.ne'
  dsimp [Triple.scale, triple]
  push_cast
  field_simp

/-- Satisfy finitely many requests. -/
structure Satisfies (S : Finset (Arrow P)) (n : ℕ) (ε : ℝ) (b : Plan) : Prop where
  ge : n ≤ b.t.g
  fits (X) : X ∈ states S → b.Fits P X
  covers (i) : i ∈ S → b.Covers i.X i.Y i.e
  volume (X) : dist (((b.keys X).card : ℝ) * b.t.scale) 1 < ε

lemma exists_satisfies (S : Finset (Arrow P)) (n) {ε} (hε : 0 < ε) :
    ∃ b, Satisfies S n ε b := by
  obtain ⟨g, hg, L, d, F, hL, hd, hcard, hwt, hshift⟩ :=
    ((eventually_gt_atTop n).and (batches S (lt_add_of_pos_right 1 hε))).exists
  have hg0 : 0 < g := (Nat.zero_le n).trans_lt hg
  obtain ⟨k, hk, c, hc, hc'⟩ := multiples hd (eventually_lift P hL)
  have hM : 0 < d*k := Nat.mul_pos hd hk
  let keys (X) := ((F X).image (c + ·)) ×ˢ range (k * (d*k+1)^g)
  have hkeys (X) : (keys X).Nonempty :=
    ((card_pos.mp (hd.trans_le (hcard X).1)).image _).product
      ⟨0, mem_range.mpr (Nat.mul_pos hk (pow_pos (Nat.succ_pos _) _))⟩
  refine ⟨⟨triple g (d*k) hg0 hM, keys, hkeys⟩, hg.le, ?_, ?_, ?_⟩
  · rintro X hX ⟨x, j⟩ hx
    have : x ∈ (F X).image (c + ·) := (mem_product.mp hx).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp this
    obtain ⟨hyL, hyW⟩ := hwt X hX _ hy
    refine ⟨hc.add hyL, cap_fit _ _ ?_⟩
    change TI.wt (c + y) = _
    rw [map_add, hc', hyW, sub_add_sub_cancel]
  · rintro i hi ⟨x, j⟩ hx
    have : x ∈ (F i.X).image (c + ·) := (mem_product.mp hx).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp this
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, hshift i hi y hy, add_sub ..⟩, (mem_product.mp hx).2⟩
  · intro X
    dsimp only [keys]
    rw [card_product, card_image_of_injective _ (add_right_injective _), card_range,
      volume_formula]
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hl := (one_le_div hd').mpr (Nat.cast_le.mpr (hcard X).1)
    have hu := (div_lt_iff₀ hd').mpr (hcard X).2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]

/-! ### Ultrafilter -/

abbrev Request (P : GoodSet) := Finset (Arrow P) × ℕ × (Set.Ioi (0 : ℝ))ᵒᵈ

lemma pace_exists (P : GoodSet) : ∃ U : Ultrafilter Plan, FreeUl U ∧ Pace P U := by
  choose f hf using fun j : Request P => exists_satisfies j.1 j.2.1 j.2.2.ofDual.2
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.map f atTop)
  have up (p : Plan → Prop) (j : Request P) (h : ∀ k ≥ j, p (f k)) : ∀ᶠ b in U, p b :=
    Eventually.filter_mono hU (eventually_map.mpr (eventually_atTop.mpr ⟨j, h⟩))
  let e₀ : (Set.Ioi (0 : ℝ))ᵒᵈ := ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have hg : Tendsto (fun b : Plan => b.t.g) U atTop :=
    tendsto_atTop.mpr fun n => up _ (∅, n, e₀) fun j hj => hj.2.1.trans (hf j).ge
  refine ⟨U, ⟨_, hg⟩, fun s => (tendsto_finset_range.comp hg).eventually
    (eventually_ge_atTop s), ?_, ?_, ?_⟩
  · intro X hX
    exact up _ ({unit P hX}, 0, e₀) fun j hj =>
      (hf j).fits _ (state_src (singleton_subset_iff.mp hj.1))
  · intro X Y e h
    exact up _ ({⟨X, Y, e, h⟩}, 0, e₀) fun j hj =>
      (hf j).covers _ (singleton_subset_iff.mp hj.1)
  · intro X _
    exact Metric.tendsto_nhds.mpr fun ε hε => up _ (∅, 0, ⟨ε, hε⟩) fun j hj =>
      ((hf j).volume X).trans_le hj.2.2

public theorem providePacer : Pacer := ⟨pace_exists⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Folner
