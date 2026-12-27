module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DeckDistance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Thermal tags

Instantiating the packet hypotheses of the thermal collision theorem.
Here the local clear endpoint flags `glyph`, the artificial root flag `loft`,
and their elementary rules: split, recoding via a gate uniformly in local
places, unit test against the unshifted endpoint, bounded number of
labels. Binary-tree averages along a geometric sequence of scales use the
same root split in a later file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Tags

/-! A tag depends on address (via its unsigned integer lift), pad and digit.
To recode tags up to rare disagreements we discharge the rare-address
count explicitly. -/

section Address

open Function

abbrev Addr (m W : ℕ) := Fin m → ZMod W
abbrev Joint (m W : ℕ) (Γ α : Type) := ((Addr m W × Γ) × α)

variable {m W : ℕ} [NeZero W] {Γ α : Type} [Finite Γ] [Finite α]

def central (r : ℕ) (x : Addr m W) : Prop :=
  ∀ i, r ≤ (x i).val ∧ (x i).val + r < W

/-- A non-central address has a specified coordinate encodable by <2r. -/
lemma central_pack {r : ℕ} {x : Addr m W} (h : ¬central r x) :
    ∃ i, ∃ j : Fin (2 * r), (j.val : ZMod W) - r = x i := by
  obtain ⟨i, h⟩ := not_forall.mp h
  use i
  have := (x i).val_lt
  by_cases l : (x i).val < r
  · exact ⟨⟨(x i).val + r, by omega⟩, by simp⟩
  · have le : W ≤ (x i).val + r := by omega
    exact ⟨⟨(x i).val + r - W, by omega⟩, by simp [Nat.cast_sub le]⟩

theorem card_not_central_aux {r : ℕ} (P : Joint m W Γ α → Prop)
    (hP : ∀ x, central r x.1.1 → ¬P x) :
    Nat.card {x // P x} * W ≤ m * (2 * r) * Nat.card (Joint m W Γ α) := by
  -- Encode a bad input times a word by the index, short code and
  -- the original input overwriting that coordinate.
  let dec : ((Fin m × Fin (2 * r)) × Joint m W Γ α) → Joint m W Γ α × ZMod W :=
    fun ((i, j), (x, z), a) => (((update x i (j.val - r), z), a), x i)
  have sur (w : {x // P x} × ZMod W) : ∃ u, dec u = (w.1.val, w.2) := by
    rcases w with ⟨⟨⟨⟨x, z⟩, a⟩, h⟩, b⟩
    have bad : ¬central r x := fun hc => hP _ hc h
    obtain ⟨i, j, hj⟩ := central_pack bad
    exact ⟨((i, j), (update x i b, z), a), by simp [dec, hj]⟩
  choose enc h using sur
  have inj : Injective enc := by
    intro u v e
    have d := (h u).symm.trans ((congrArg dec e).trans (h v))
    exact Prod.ext (Subtype.ext (Prod.mk.inj d).1) (Prod.mk.inj d).2
  have b := Nat.card_le_card_of_injective enc inj
  have : Nat.card (ZMod W) = W := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [Nat.card_prod, Nat.card_fin, this] using b

theorem card_not_central {r : ℕ} (P : Joint m W Γ α → Prop)
    (hP : ∀ x, central r x.1.1 → ¬P x) :
    (Nat.card {x // P x} : ℝ) ≤ (m * (2 * (r : ℝ)) / W) * Nat.card (Joint m W Γ α) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos W) : (0 : ℝ) < W)]
  exact_mod_cast card_not_central_aux P hP

variable {k : Knob}

abbrev Offset (s : Stage k) := Fin s.m → ℤ

section shift

variable (s : Stage k)

/-- Shift x by b·d, preserving z, b. -/
def push (d : Offset s) : Cassette s Γ ≃ Cassette s Γ where
  toFun a :=
    ((a.1.1 + fun i => ↑((a.2.val : ℤ) * d i), a.1.2), a.2)
  invFun a :=
    ((a.1.1 - fun i => ↑((a.2.val : ℤ) * d i), a.1.2), a.2)
  left_inv _ := by simp
  right_inv _ := by simp

omit [Finite Γ] in
lemma push_central (d : Offset s) (hd : ∀ i, |d i| ≤ 1)
    (a : Cassette s Γ) (ha : central s.r a.1.1) (i : Fin s.m) :
    (((push s d a).1.1 i).val : ℤ) = (a.1.1 i).val + (a.2.val : ℤ) * d i := by
  let z : ℤ := (a.1.1 i).val + (a.2.val : ℤ) * d i
  have hz : (z : ZMod s.W) = (push s d a).1.1 i := by
    change (_ : ZMod s.W) = a.1.1 i + ↑((a.2.val : ℤ) * d i)
    simp [z]
  have small : |(a.2.val : ℤ) * d i| < s.r := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a.2.val)]
    exact (mul_le_of_le_one_right (by positivity) (hd _)).trans_lt (by exact_mod_cast a.2.val_lt)
  rw [abs_lt] at small
  have := ha i
  rw [← hz, ZMod.val_intCast, Int.emod_eq_of_lt]
  · omega
  · omega

end shift

/-! Numerical allowances. -/

open Filter

variable (s : Stage k)

/-- Disagreement proportion bound. -/
def spillage : ℝ := s.m * (2 * (s.r : ℝ)) / s.W

/-- Small error allowance used in bounding gate defects and clipping. -/
def fuzz : ℝ := s.P ^ (-2000 : ℝ)

lemma fuzz_nonneg : 0 ≤ fuzz s := by unfold fuzz; positivity
lemma spillage_nonneg : 0 ≤ spillage s := by unfold spillage; positivity

lemma card_disagree {β : Type} (f g : Cassette s Γ → β)
    (h : ∀ x, central s.r x.1.1 → f x = g x) :
    (Nat.card {x // f x ≠ g x} : ℝ) ≤ spillage s * Nat.card (Cassette s Γ) :=
  card_not_central _ (fun x h' => not_ne_iff.mpr (h x h'))

structure Budget (B : ℝ) : Prop where
  shear : 128 * Real.sqrt (spillage s) * (B + 1) ≤ fuzz s ^ 2
  card : B * Real.log s.r ≤ s.P
  tiny : 10 * fuzz s ≤ s.P ^ (-1100 : ℝ)
  tint : 4 * s.P ^ (0.25 : ℝ) ≤ s.P
  shadow : s.P ^ (-7 : ℝ) + 2 * s.P ^ (-20 : ℝ) ≤ s.P ^ (-6 : ℝ)

lemma faster (k : Knob) (C a b : ℝ) (h : a < b) :
    ∀ᶠ s in k.life, C * s.P ^ a ≤ s.P ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp k.tendsto_P).eventually
    (eventually_ge_atTop C)] with s hs
  rwa [← le_div_iff₀ (by positivity : 0 < s.P ^ a), ← Real.rpow_sub s.P_pos]

lemma slow_log (k : Knob) (B : ℝ) :
    ∀ᶠ s in k.life, B * Real.log s.r ≤ s.P := by
  let h := (Real.isLittleO_log_id_atTop.const_mul_left B).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp k.tendsto_r)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with s hs
  have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < s.r)).mp hs
  rw [one_mul] at h'
  exact h'.trans (Nat.cast_le.mpr s.r_le_base)

lemma sqrt_spillage :
    Real.sqrt (spillage s) ≤ s.P ^ (-14000 : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [spillage, div_le_iff₀ (by positivity : (0 : ℝ) < s.W), s.cast_m, s.cast_W]
  calc
    _ ≤ s.P ^ (100 : ℝ) * (s.P * s.P) := by
      have hr : (s.r : ℝ) ≤ s.P := Nat.cast_le.mpr s.r_le_base
      have h2 : (2 : ℝ) ≤ s.r := by exact_mod_cast s.one_lt_r
      gcongr
      exact h2.trans hr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast s.P_pos.le, ← Real.rpow_add s.P_pos]
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_add s.P_pos]
      exact Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)

theorem budget (k : Knob) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ s in k.life, Budget s B := by
  filter_upwards [faster k (128 * (B + 1)) (-14000) (-2000 * ((2 : ℕ) : ℝ)) (by norm_num),
    slow_log k B, faster k 10 (-2000) (-1100) (by norm_num),
    faster k 4 0.25 1 (by norm_num),
    faster k 3 (-7) (-6) (by norm_num)]
    with s hshear hcard htiny htint hshadow
  rw [Real.rpow_one] at htint
  refine ⟨?_, hcard, htiny, htint, ?_⟩
  · rw [mul_right_comm, fuzz, ← Real.rpow_mul_natCast s.P_pos.le]
    exact (mul_le_mul_of_nonneg_left (sqrt_spillage s) (by positivity)).trans hshear
  · calc
      _ ≤ s.P ^ (-7 : ℝ) + 2 * s.P ^ (-7 : ℝ) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)) (by norm_num)) _
      _ ≤ _ := by convert hshadow using 1; ring

end Address

/-! Raw and clipped tags. -/

open Filter P2 H Obs Cassette
open _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped Score SimpleScore

attribute [local instance] BitSpace.finite BitSpace.nonempty

variable {k : Knob}

abbrev Plane (s : Stage k) (Γ : Type) := Addr s.m s.W × Γ
abbrev digit (s : Stage k) := ZMod s.r

variable {A : Arith} (D : BitDeck A) {s : Stage k} {Γ : Type} [AddCommGroup Γ]

lemma push_tag (q : Offset s →+ Γ) (d : Offset s) (hd : ∀ i, |d i| ≤ 1)
    (e : Offset s) (a : Cassette s Γ) (ha : central s.r a.1.1) :
    tag q e (push s d a) = tag q (e + d) a := by
  have ex : address (push s d a).1.1 = address a.1.1 + a.2.val • d := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact push_central s d hd a ha i
  rw [tag_expand, tag_expand, ex, map_add, map_add, map_nsmul, smul_add]
  change _ + a.1.2 + a.2.val • q e = _
  abel

def joint (q : Offset s →+ Γ) (e : Offset s) (a : Cassette s Γ) : Γ × digit s :=
  (tag q e a, a.2)

lemma slice_joint (q : Offset s →+ Γ) (e : Offset s) : Slice (joint q e) :=
  slice_tagPair q e

def glyph (q : Offset s →+ Γ) (e : Offset s) [BitSpace Γ] :
    SimpleScore (Cut (D.obj (Cassette s Γ))) :=
  D.dye s (tag q e)

def base [BitSpace Γ] (q : Offset s →+ Γ) : SimpleScore (Cut (D.obj (Plane s Γ))) :=
  D.dye s (rootTag q)

def stripe (s : Stage k) : SimpleScore (Cut (D.obj (digit s))) :=
  D.dye s id

def loft [BitSpace Γ] (q : Offset s →+ Γ) : SimpleScore (Cut (D.obj (Cassette s Γ))) :=
  D.pair _ _ ▶ₐ (base D q ⊠ₐ stripe D s)

lemma blank_split [BitSpace Γ] (q : Offset s →+ Γ) :
    glyph D q 0 = D.pair (Plane s Γ) (digit s) ▶ₐ (base D q ⊠ₐ 0) := by
  rw [SimpleScore.tensor_zero, glyph, show tag q 0 = fun a => rootTag q a.1 by
      funext; rw [tag_zero]]
  exact D.dye_fst _ _ (slice_rootTag q)

/-- Raw reading (scaled Gaussian in the slice case). On the joint
tag-plus-digit observation it's close to `loft` (the clipped-and-rounded,
factorwise centered version respecting the tensor split), and this helps
show approximate invariance of `loft` for certain address translations. -/
def hear (s : Stage k) {α β : Type} [BitSpace α] (f : α → β) :
    Score (Cut (D.obj α)) :=
  (D.peek f).scale s.vol

lemma hear_L2 {α β : Type} [BitSpace α] (s : Stage k) (f : α → β) :
    (hear D s f).L2 := (D.peek_l2 f).scale _

lemma hear_joint [BitSpace Γ] (q : Offset s →+ Γ) (e : Offset s) :
    hear D s (joint q e) =
      D.pair (Plane s Γ) (digit s) ▶ₛ
        (hear D s (rootTag q) ⊠ₛ hear D s id) := by
  have hi : Slice (id : digit s → digit s) := Slice.equiv (Equiv.refl _)
  unfold hear
  rw [D.peek_same ((slice_rootTag q).prod hi) (joint q e) ?_,
    D.peek_prod (slice_rootTag q) hi]
  · rw [← Score.slideIso_scale, Score.scale_boxtimes]
  · intro x y
    simp only [joint, tag, Prod.mk.injEq, id_eq]
    exact ⟨fun ⟨h, hb⟩ => ⟨add_right_cancel (hb ▸ h), hb⟩,
      fun ⟨h, hb⟩ => ⟨by rw [hb, h], hb⟩⟩

def wind (Γ : Type) [BitSpace Γ] (d : Offset s) :
    D.obj (Cassette s Γ) ≅ D.obj (Cassette s Γ) :=
  D.move (push s d).symm

structure Air (s : Stage k) (Γ : Type) (B : ℝ) : Prop extends Budget s B where
  tintGood : s.TintGood B
  one : 1 ≤ B
  entropy : s.vol ^ 2 * Real.log (Nat.card Γ) ≤ B

lemma fresh_air (k : Knob) (B : ℝ) (h : 1 ≤ B) :
    ∀ᶠ s in k.life, ∀ Γ : Type, s.vol ^ 2 * Real.log (Nat.card Γ) ≤ B → Air s Γ B := by
  filter_upwards [budget k B (zero_le_one.trans h), Stage.eventually_tintGood k B] with
    s hs ht Γ he using ⟨hs, ht, h, he⟩

open Score

lemma digit_entropy (s : Stage k) :
    s.vol ^ 2 * Real.log (Nat.card (digit s)) = 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]
  exact s.vol_sq_mul_log_r

lemma clip_error (s : Stage k) :
    s.P ^ (-2900 : ℝ) ≤ fuzz s :=
  Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)

variable [BitSpace Γ]
variable {B : ℝ}

omit [AddCommGroup Γ] in
lemma joint_entropy (h : Air s Γ B) :
    s.vol ^ 2 * Real.log (Nat.card (Γ × digit s)) ≤ B + 1 := by
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add, digit_entropy]
  · gcongr; exact h.entropy
  all_goals exact (Nat.cast_pos.mpr Nat.card_pos).ne'

lemma glyph_error (h : Air s Γ B) (q : Offset s →+ Γ) (e : Offset s) :
    (hear D s (tag q e)).d₁ (glyph D q e).toScore ≤ fuzz s :=
  (D.d₁_dye h.tintGood (slice_tag q e) h.entropy).trans (clip_error s)

lemma loft_error (h : Air s Γ B) (q : Offset s →+ Γ) (e : Offset s) :
    (hear D s (joint q e)).d₁ (loft D q).toScore ≤ fuzz s + fuzz s := by
  rw [hear_joint, loft, SimpleScore.toScore_slideIso, SimpleScore.toScore_tensor, d₁_slideIso]
  refine (d₁_boxtimes_le (hear_L2 ..).l1 (hear_L2 ..).l1
    (base D q).bounded_toScore.l1 (stripe D s).bounded_toScore.l1).trans ?_
  rw [D.mass_obj, D.mass_obj, one_mul, one_mul]
  have hi : Slice (id : digit s → digit s) := Slice.equiv (Equiv.refl _)
  exact add_le_add
    ((D.d₁_dye h.tintGood (slice_rootTag q) h.entropy).trans (clip_error s))
    ((D.d₁_dye h.tintGood hi ((digit_entropy s).le.trans h.one)).trans (clip_error s))

omit [AddCommGroup Γ] in
lemma wind_raw (h : Air s Γ B) (d : Offset s)
    {β : Type} [BitSpace β] (hβ : s.vol ^ 2 * Real.log (Nat.card β) ≤ B + 1)
    {f g : Cassette s Γ → β} (hf : Slice f) (hg : Slice g)
    (hc : ∀ x, central s.r x.1.1 → f (push s d x) = g x) :
    (wind D Γ d ▶ₛ hear D s f).d₁ (hear D s g) ≤ fuzz s := by
  refine (unit_d₁_le_d₂ (by simp) ((hear_L2 ..).slideIso _) (hear_L2 ..)).trans ?_
  apply le_of_sq_le_sq _ (fuzz_nonneg s)
  unfold hear
  rw [wind, slideIso_scale, ← D.peek_equiv,
    d₂_scale (D.peek_l2 _) (D.peek_l2 _) s.vol_pos.le, mul_pow]
  have hdis := D.disagreement (hf.comp (Slice.equiv (push s d))) hg _
    (card_disagree s (fun x => f (push s d x)) _ hc)
  refine (mul_le_mul_of_nonneg_left hdis (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hβ (by positivity)).trans h.shear

omit [AddCommGroup Γ] in
lemma wind_approx (h : Air s Γ B) (d : Offset s)
    {β : Type} [BitSpace β] (hβ : s.vol ^ 2 * Real.log (Nat.card β) ≤ B + 1)
    {f g : Cassette s Γ → β} (hf : Slice f) (hg : Slice g)
    (hc : ∀ x, central s.r x.1.1 → f (push s d x) = g x)
    {X Y : SimpleScore (Cut (D.obj (Cassette s Γ)))}
    (hX : (hear D s f).d₁ X.toScore ≤ fuzz s + fuzz s)
    (hY : (hear D s g).d₁ Y.toScore ≤ fuzz s + fuzz s) :
    (wind D Γ d ▶ₐ X).d₁ Y ≤ s.P ^ (-1100 : ℝ) := by
  change (wind D Γ d ▶ₐ X).toScore.d₁ Y.toScore ≤ _
  rw [SimpleScore.toScore_slideIso]
  have hy := Y.bounded_toScore.l1
  have hy' := (hear_L2 D s g).l1
  have hx := X.bounded_toScore.l1.slideIso (wind D Γ d)
  have hx' := (hear_L2 D s f).l1.slideIso (wind D Γ d)
  refine (d₁_triangle hx hx' hy).trans ?_
  rw [d₁_slideIso, d₁_comm _ (hear D s f)]
  refine (add_le_add hX ((d₁_triangle hx' hy' hy).trans
    (add_le_add (wind_raw D h d hβ hf hg hc) hY))).trans ?_
  linarith only [h.tiny, fuzz_nonneg s]

lemma wind_glyph (h : Air s Γ B) (q : Offset s →+ Γ)
    (d : Offset s) (hd : ∀ i, |d i| ≤ 1) (e : Offset s) :
    (wind D Γ d ▶ₐ glyph D q e).d₁ (glyph D q (e + d)) ≤ s.P ^ (-1100 : ℝ) :=
  wind_approx D h d (h.entropy.trans (le_add_of_nonneg_right zero_le_one))
    (slice_tag q e) (slice_tag q (e + d)) (push_tag q d hd e)
    ((glyph_error D h q e).trans (le_add_of_nonneg_right (fuzz_nonneg s)))
    ((glyph_error D h q _).trans (le_add_of_nonneg_right (fuzz_nonneg s)))

lemma wind_loft (h : Air s Γ B) (q : Offset s →+ Γ)
    (d : Offset s) (hd : ∀ i, |d i| ≤ 1) :
    (wind D Γ d ▶ₐ loft D q).d₁ (loft D q) ≤ s.P ^ (-1100 : ℝ) :=
  wind_approx D h d (joint_entropy h) (slice_joint q 0) (slice_joint q (0 + d))
    (fun x hx => Prod.ext (push_tag q d hd 0 x hx) rfl)
    (loft_error D h q _) (loft_error D h q _)

/-! Unit tests for root distance. -/

omit [AddCommGroup Γ] [BitSpace Γ] in
lemma stripe_unit (h : Air s Γ B) :
    |(stripe D s).toScore.d₂ 0 - 1| ≤ s.P ^ (-1100 : ℝ) := by
  let x := hear D s (id : digit s → digit s)
  let y := (stripe D s).toScore
  have hi : Slice (id : digit s → digit s) := Slice.equiv (Equiv.refl _)
  have hg : x.Gauss 1 := D.gauss_digit s hi
  have near : x.d₂ y ≤ fuzz s :=
    (D.d₂_dye h.tintGood hi ((digit_entropy s).le.trans h.one)).trans (clip_error s)
  have hx : x.d₂ 0 = 1 := by
    apply (sq_eq_sq₀ (d₂_nonneg ..) zero_le_one).mp
    rw [d₂_sq_inner hg.l2 L2.zero, hg.inner, inner_zero, inner_zero]
    ring
  change |y.d₂ 0 - 1| ≤ _
  have hy : y.L2 := (stripe D s).bounded_toScore.l2
  rw [abs_le]
  constructor <;>
    linarith only [h.tiny, fuzz_nonneg s, near, hx,
      d₂_triangle hg.l2 hy L2.zero, d₂_triangle hy hg.l2 L2.zero, d₂_comm x y]

omit [AddCommGroup Γ] in
lemma split_unit (h : Air s Γ B) {x : Score (Cut (D.obj (Plane s Γ)))} (hx : x.L2) :
    |(D.pair (Plane s Γ) (digit s) ▶ₛ (x ⊠ₛ 0)).d₂
        (D.pair _ _ ▶ₛ (x ⊠ₛ (stripe D s).toScore)) - 1| ≤ s.P ^ (-1100 : ℝ) := by
  rw [d₂_slideIso, d₂_comm]
  have eq : (x ⊠ₛ (stripe D s).toScore).d₂ (x ⊠ₛ 0) = (stripe D s).toScore.d₂ 0 := by
    apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
    rw [d₂_boxtimes_sq hx (stripe D s).bounded_toScore.l2 hx L2.zero]
    simp
  rw [eq]
  exact stripe_unit D h

lemma loft_unit (h : Air s Γ B) (q : Offset s →+ Γ) :
    |(glyph D q 0).toScore.d₂ (loft D q).toScore - 1| ≤ s.P ^ (-1100 : ℝ) := by
  rw [blank_split, loft, SimpleScore.toScore_slideIso, SimpleScore.toScore_slideIso,
    SimpleScore.toScore_tensor, SimpleScore.toScore_tensor, SimpleScore.toScore_zero]
  exact split_unit D h (base D q).bounded_toScore.l2

lemma glyph_count (h : Air s Γ B) (q : Offset s →+ Γ) :
    ∃ t : Finset (SimpleScore (Cut (D.obj (Cassette s Γ)))),
      (t.card : ℝ) ≤ Real.exp s.P ∧ ∀ e, glyph D q e ∈ t := by
  classical
  let f (z : Γ) (a : Cassette s Γ) := rootTag q a.1 + a.2.val • z
  let := Fintype.ofFinite Γ
  refine ⟨Finset.univ.image (fun z => D.dye s (f z)), ?_,
    fun e => Finset.mem_image.mpr ⟨q e, Finset.mem_univ _, rfl⟩⟩
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr Nat.card_pos)]
  refine le_trans ?_ h.card
  have hn := (Real.log_pos (Nat.one_lt_cast.mpr s.one_lt_r)).le
  convert mul_le_mul_of_nonneg_right h.entropy hn using 1
  rw [mul_right_comm (s.vol ^ 2), s.vol_sq_mul_log_r, one_mul]

lemma base_clear (q : Offset s →+ Γ) : (base D q).Clear :=
  D.clear_dye _ _

lemma stripe_clear (s : Stage k) : (stripe D s).Clear :=
  D.clear_dye _ _

lemma loft_clean (h : Air s Γ B) (q : Offset s →+ Γ) :
    (loft D q).Clear ∧ (loft D q).trace = 0 ∧
    SimpleScore.const (-s.P) ≤ loft D q ∧ loft D q ≤ SimpleScore.const s.P := by
  have ht : 4 * s.tint ≤ s.P := h.tint
  unfold loft
  refine ⟨((base_clear D q).tensor (stripe_clear D s)).slideIso _, ?_, ?_, ?_⟩
  · simp [base, stripe, SimpleScore.trace_tensor]
  · refine le_trans ?_ (SimpleScore.slideIso_mono _
      (SimpleScore.tensor_mono (D.dye_lower _ _) (D.dye_lower _ _)))
    rw [SimpleScore.tensor_const_const, SimpleScore.slideIso_const]
    exact SimpleScore.const_mono (by linarith)
  · refine (SimpleScore.slideIso_mono _
      (SimpleScore.tensor_mono (D.dye_upper _ _) (D.dye_upper _ _))).trans ?_
    rw [SimpleScore.tensor_const_const, SimpleScore.slideIso_const]
    exact SimpleScore.const_mono (by linarith)

lemma glyph_clean (h : Air s Γ B) (q : Offset s →+ Γ) (e : Offset s) :
    (glyph D q e).Clear ∧ (glyph D q e).trace = 0 ∧
    SimpleScore.const (-s.P) ≤ glyph D q e ∧ glyph D q e ≤ SimpleScore.const s.P := by
  have ht : 4 * s.tint ≤ s.P := h.tint
  unfold glyph
  refine ⟨D.clear_dye _ _, D.trace_dye _ _,
    le_trans (SimpleScore.const_mono ?_) (D.dye_lower _ _),
    (D.dye_upper _ _).trans (SimpleScore.const_mono ?_)⟩ <;> linarith [s.tint_pos]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Tags
