module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Pixels


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center
open scoped Topology

structure Grid where
  d : ℝ
  w : ℝ
  y : ℝ
  t : ℝ
  hd : 0 < d
  hw : 0 < w
  ht : 0 < t

namespace Grid

variable (g : Grid)

abbrev W := box g.d g.w g.y

def col := ⌊g.d/g.t⌋₊ + 2
def row := ⌊2*g.w/g.t⌋₊ + 2
def indices := (Finset.range g.col) ×ˢ (Finset.range g.row)

def vertex (i : ℕ × ℕ) : ℂ := ⟨-(i.1 * g.t), g.y-g.w + i.2*g.t⟩

lemma injective : Function.Injective g.vertex := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [vertex, g.ht.ne'] using h

/-- Padded nodes: we go up to one beyond the last inside vertex
in each direction (for the hat partition). -/
def nodes := g.indices.image g.vertex

lemma col_pos : 0 < g.col := by unfold col; positivity

lemma col_le : (g.col : ℝ) ≤ g.d/g.t + 2 := by
  have := Nat.floor_le (div_pos g.hd g.ht).le
  simp [col, this]

lemma card_le : (g.nodes.card : ℝ) ≤ (g.d/g.t + 2) * (2*g.w/g.t + 2) := by
  have e : (g.nodes.card : ℝ) ≤ (g.col : ℝ) * g.row := by
    exact_mod_cast (show g.nodes.card ≤ _ from Finset.card_image_le.trans (by simp [indices]))
  refine e.trans (mul_le_mul g.col_le ?_ (by positivity) ((Nat.cast_nonneg _).trans g.col_le))
  simp [row, Nat.floor_le (div_pos (mul_pos two_pos g.hw) g.ht).le]

lemma left {u : ℂ} (hu : u ∈ g.nodes) : u.re ≤ 0 := by
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hu
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) g.ht.le)

private lemma apart {m i j : ℕ} (h : i % m = j % m) (ne : i ≠ j) :
    (m : ℝ) ≤ |(i : ℝ)-j| := by
  wlog hij : i < j
  · rw [abs_sub_comm]
    exact this h.symm (Ne.symm ne) (by omega)
  have md : m ∣ j-i := (Nat.modEq_iff_dvd' hij.le).mp h
  have l := Nat.le_of_dvd (by omega) md
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [le_sub_iff_add_le]
  exact_mod_cast (show m+i ≤ j by omega)

/-- Select vertically separated nodes by residue of row and by column. -/
lemma select (m : ℕ) (hm : 0 < m) (S : Finset ℂ) (hS : S ⊆ g.nodes) :
    ∃ T ⊆ S, (S.card : ℝ) ≤ g.col * (m : ℝ) * T.card ∧
      (T : Set ℂ).Pairwise (fun z w => m * g.t ≤ |z.im - w.im|) := by
  let index := Function.invFun g.vertex
  let color (z : ℂ) := ((index z).1, (index z).2 % m)
  let colors := (Finset.range g.col) ×ˢ (Finset.range m)
  have c (i) : color (g.vertex i) = (i.1, i.2 % m) := by
    unfold color
    rw [show index (g.vertex i) = i from Function.leftInverse_invFun g.injective _]
  have map : MapsTo color S colors := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hS hz)
    rw [c]
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hi).1, Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩
  obtain ⟨k,-,hk⟩ := colors.exists_max_image (fun k => (S.filter (color · = k)).card)
    ⟨(0,0), by simp [colors, hm, g.col_pos]⟩
  refine ⟨_, Finset.filter_subset (color · = k) _, ?_, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise map]
    simpa [colors] using (Nat.cast_le (α := ℝ)).mpr (Finset.sum_le_sum hk)
  intro z hz w hw hne
  obtain ⟨hz,hkz⟩ := Finset.mem_filter.mp hz
  obtain ⟨hw,hkw⟩ := Finset.mem_filter.mp hw
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp (hS hz)
  obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp (hS hw)
  rw [c] at hkz hkw
  have e := Prod.mk.inj (hkz.trans hkw.symm)
  have h : i.2 ≠ j.2 := fun he => hne (by rw [Prod.ext e.1 he])
  unfold vertex
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos g.ht]
  exact mul_le_mul_of_nonneg_right (apart e.2 h) g.ht.le

lemma select_image {α : Type*}
    {S : Finset ℂ} (hS : S ⊆ g.nodes) (f : ℂ → α) (r : α → α → Prop)
    (m : ℕ) (hm : 0 < m) (hirr : ∀ u ∈ S, ¬ r (f u) (f u))
    (h : ∀ u ∈ S, ∀ v ∈ S, m * g.t ≤ |u.im - v.im| → r (f u) (f v)) :
    ∃ T : Finset α, (T : Set α) ⊆ f '' S ∧
      (S.card : ℝ) ≤ g.col * (m : ℝ) * T.card ∧ (T : Set α).Pairwise r := by
  classical
  obtain ⟨T,hT,card,sep⟩ := g.select m hm S hS
  have inj : InjOn f T := by
    intro u hu v hv he
    by_contra hc
    exact hirr u (hT hu) (by simpa only [← he] using h u (hT hu) v (hT hv) (sep hu hv hc))
  refine ⟨T.image f, ?_, by rw [Finset.card_image_of_injOn inj]; exact card, ?_⟩ <;>
    rw [Finset.coe_image]
  · exact image_mono hT
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ne
    exact h _ (hT hu) _ (hT hv) (sep hu hv (ne ∘ congrArg f))

lemma dist_le {z u : ℂ} {a b : ℝ}
    (hr : |z.re-u.re| ≤ a) (hi : |z.im-u.im| ≤ b) :
    dist z u ≤ a+b := by
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr hi)

lemma coords {z : ℂ} (hz : z ∈ g.W) :
    -z.re ∈ Icc 0 g.d ∧ z.im - (g.y-g.w) ∈ Icc 0 (2*g.w) := by
  obtain ⟨⟨l,r⟩,i⟩ := hz
  rw [abs_le] at i
  constructor <;> constructor <;> linarith

lemma coord_floor {t x L : ℝ} (ht : 0 < t) (hx : x ∈ Icc 0 L) :
    let i := ⌊x/t⌋₊
    i+1 < ⌊L/t⌋₊+2 ∧ x - i*t ∈ Ico 0 t ∧ i*t ∈ Icc 0 L := by
  intro i
  have h : i ≤ ⌊L/t⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 ht.le)
  have l : i*t ≤ x := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx.1 ht.le))
  have r : x < (i+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  exact ⟨by omega, ⟨sub_nonneg.mpr l, by linarith⟩, by positivity, l.trans hx.2⟩

/-! ### Hard pixels -/

def label (z : ℂ) :=
  g.vertex (⌊-z.re/g.t⌋₊, ⌊(z.im-(g.y-g.w))/g.t⌋₊)

lemma label_spec {z} (hz : z ∈ g.W) :
    g.label z ∈ g.nodes ∧ g.label z ∈ g.W ∧
    z.im - (g.label z).im ∈ Ico 0 g.t ∧ dist z (g.label z) ≤ 2*g.t := by
  obtain ⟨hr,hi⟩ := g.coords hz
  obtain ⟨im, ⟨ia,ib⟩,iu,iv⟩ := coord_floor g.ht hr
  obtain ⟨jm, ⟨ja,jb⟩,ju,jv⟩ := coord_floor g.ht hi
  refine ⟨Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_of_succ_lt im), Finset.mem_range.mpr (Nat.lt_of_succ_lt jm)⟩, rfl⟩, ?_, ?_, ?_⟩
  all_goals
    clear im jm
    unfold label
    simp only [vertex, W, box, _root_.Set.mem_ofPred_eq]
    generalize (⌊-z.re/g.t⌋₊:ℝ)*g.t = x at ia ib iu iv ⊢
    generalize (⌊(z.im-(g.y-g.w))/g.t⌋₊:ℝ)*g.t = y at ja jb ju jv ⊢
  · rw [abs_le]
    constructor <;> constructor <;> linarith
  · constructor <;> linarith
  · rw [two_mul]; apply dist_le <;> simp only [abs_le] <;> constructor <;> linarith

lemma screen {C} (hC : (g.nodes.card : ℝ) ≤ C) :
    ∃ f : Screen g.W g.t C, f.nodes ⊆ g.nodes ∧ f.label = g.label := by
  classical
  let f : Screen g.W g.t C := {
    nodes := g.nodes.filter (· ∈ g.W)
    label := g.label
    subset := fun _ hu => (Finset.mem_filter.mp hu).2
    card := (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hC
    assigned z hz := Finset.mem_filter.mpr ⟨(g.label_spec hz).1,(g.label_spec hz).2.1⟩
    close z hz := (g.label_spec hz).2.2.2 }
  exact ⟨f, Finset.filter_subset .., rfl⟩

lemma in_cell {C} (f : Screen g.W g.t C) (he : f.label = g.label)
    (ρ : ℂ → ℂ) (u : ℂ) (hu : f.mass ρ u ≠ 0) :
    ∃ z ∈ g.W ∩ Function.support ρ, z.im - u.im ∈ Ico 0 g.t := by
  by_contra h
  apply hu
  have e : (g.W ∩ {z | f.label z = u}).indicator ρ = 0 := by
    ext1 z
    apply indicator_apply_eq_zero.mpr
    rintro ⟨hz, (rfl : f.label z = u)⟩
    by_contra ne
    exact h ⟨z,⟨hz, ne⟩, by rw [he]; exact (g.label_spec hz).2.2.1⟩
  rw [Screen.mass, massOn, e]
  simp

lemma parity {C} (f : Screen g.W g.t C) (he : f.label = g.label)
    {ρ : ℂ → ℂ} {S : Finset ℂ} (hS : S ⊆ g.nodes) (hm : ∀ u ∈ S, f.mass ρ u ≠ 0) :
    ∃ T : Finset ℂ, (↑T : Set ℂ) ⊆ g.W ∩ Function.support ρ ∧
      (S.card : ℝ) ≤ g.col * 2 * (T.card : ℝ) ∧
      (T : Set ℂ).Pairwise (fun z w => g.t ≤ |z.im - w.im|) := by
  choose! z hz hz' using fun u (hu : u ∈ S) => g.in_cell f he ρ u (hm u hu)
  obtain ⟨T,hT,card,sep⟩ := g.select_image hS z (fun z w => g.t ≤ |z.im-w.im|) 2
    (by decide) (by simp [g.ht]) (by
      intro u hu v hv h
      obtain ⟨l,r⟩ := hz' u hu
      obtain ⟨l',r'⟩ := hz' v hv
      norm_num at h
      rw [le_abs] at h ⊢
      rcases h with h|h
      · left; linarith
      · right; linarith)
  exact ⟨T, hT.trans (image_subset_iff.mpr hz), by simpa using card, sep⟩

/-! ### Soft pixels -/

def ramp (x : ℝ) := min 1 (max 0 x)
def hat (x : ℝ) := max 0 (1 - |x| / g.t)

lemma hat_nonneg (x) : 0 ≤ g.hat x := le_max_left ..
lemma hat_le (x) : g.hat x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) g.ht.le))

lemma hat_ne {x} (hx : g.hat x ≠ 0) : |x| ≤ g.t := by
  by_contra! h
  exact hx (max_eq_left (sub_nonpos.mpr ((one_le_div g.ht).mpr h.le)))

lemma hat_neg (x) : g.hat (-x) = g.hat x := by unfold hat; rw [abs_neg]

lemma hat_lip (x y) : |g.hat x - g.hat y| ≤ |x-y| / g.t := by
  unfold hat
  have h := abs_abs_sub_abs_le_abs_sub x y
  have h' := div_le_div_of_nonneg_right h g.ht.le
  rw [← abs_of_pos g.ht, ← abs_div, abs_of_pos g.ht, sub_div] at h'
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · simpa using (div_nonneg (abs_nonneg (x-y)) g.ht.le)
  · rwa [sub_sub_sub_cancel_left, abs_sub_comm]

private lemma ramp_eq (x : ℝ) :
    max 0 (1-|x|) = ramp (1+x) - ramp x := by
  unfold ramp
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : 0 ≤ 1+x),
      min_eq_left (by linarith), max_eq_right h, ← max_sub_sub_left, sub_self]
  · rw [abs_of_nonpos h, sub_neg_eq_add, max_eq_left h, min_eq_right zero_le_one,
      min_eq_right (max_le zero_le_one (by linarith)), sub_zero]

lemma partition_hat {x L} (hx : x ∈ Icc 0 L) :
    ∑ i ∈ Finset.range (⌊L/g.t⌋₊+2), g.hat (x-i*g.t) = 1 := by
  have e (i : ℕ) : g.hat (x-i*g.t) =
      ramp (1+x/g.t-i) - ramp (1+x/g.t-↑(i+1 : ℕ)) := by
    rw [hat, ← abs_of_pos g.ht, ← abs_div, abs_of_pos g.ht,
      sub_div, mul_div_cancel_right₀ _ g.ht.ne', ramp_eq]
    push_cast
    ring_nf
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun i => ramp (1+x/g.t-i))]
  have h₀ := div_nonneg hx.1 g.ht.le
  have h₁ := (div_le_div_of_nonneg_right hx.2 g.ht.le).trans_lt (Nat.lt_floor_add_one _)
  push_cast
  rw [sub_zero, ramp, ramp, min_eq_left (le_max_of_le_right (by linarith)),
    max_eq_left (by linarith), min_eq_right zero_le_one, sub_zero]

/-- Product hat at u, cut outside the left half-plane. -/
def soft (z u : ℂ) : ℝ :=
  if z.re ≤ 0 then g.hat (z.re-u.re) * g.hat (z.im-u.im) else 0

lemma soft_nonneg (z u) : 0 ≤ g.soft z u := by
  unfold soft; split; exact mul_nonneg (g.hat_nonneg _) (g.hat_nonneg _); exact le_rfl

lemma soft_le (z u) : g.soft z u ≤ 1 := by
  unfold soft; split
  · exact _root_.le_trans (_root_.mul_le_of_le_one_left (g.hat_nonneg _) (g.hat_le _)) (g.hat_le _)
  · exact zero_le_one

lemma partition_soft {z} (hz : z ∈ g.W) : ∑ u ∈ g.nodes, g.soft z u = 1 := by
  have e (i j : ℕ) : g.soft z (g.vertex (i,j)) =
      g.hat (-z.re-i*g.t) * g.hat (z.im-(g.y-g.w)-j*g.t) := by
    rw [soft, _root_.ite_eq_left hz.1.2]
    simp only [vertex]
    rw [show z.re - -(i*g.t) = -(-z.re-i*g.t) by ring, hat_neg, ← sub_sub]
  rw [nodes, Finset.sum_image g.injective.injOn, indices, Finset.sum_product]
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  obtain ⟨hr,hi⟩ := g.coords hz
  rw [col, row, g.partition_hat hr, g.partition_hat hi, mul_one]

def rect (u : ℂ) (s r : ℝ) : Set ℂ :=
  {z | z.re ≤ 0 ∧ |z.re-u.re| ≤ s ∧ |z.im-u.im| ≤ r}

abbrev patch (u : ℂ) := rect u g.t g.t

lemma rectangle {u : ℂ} (hu : u.re ≤ 0) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) : Rectangle (rect u s r) := by
  refine ⟨u.re-s, min 0 (u.re+s), u.im-r, u.im+r, lt_min (by linarith) (by linarith),
    by linarith, ?_⟩
  ext z
  simp only [rect, _root_.Set.mem_ofPred_eq, mem_Icc, le_min_iff, abs_sub_le_iff]
  grind

lemma soft_supp {z u} (h : g.soft z u ≠ 0) : z ∈ g.patch u := by
  unfold soft at h
  split at h
  next hz => exact ⟨hz, g.hat_ne (left_ne_zero_of_mul h), g.hat_ne (right_ne_zero_of_mul h)⟩
  contradiction

lemma patch_dist {z u} (hz : z ∈ g.patch u) : dist z u ≤ 2*g.t := by
  rw [two_mul]
  exact dist_le hz.2.1 hz.2.2

private lemma prod_lip (x y z w : ℝ) :
    |g.hat x * g.hat y - g.hat z * g.hat w| ≤ |x-z|/g.t + |y-w|/g.t := by
  refine (abs_sub_le _ (g.hat z * g.hat y) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (g.hat_nonneg y),
    abs_of_nonneg (g.hat_nonneg z)]
  exact add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (g.hat_le _)).trans (g.hat_lip ..))
    ((mul_le_of_le_one_left (abs_nonneg _) (g.hat_le _)).trans (g.hat_lip ..))

lemma test (u : ℂ) : Test (g.patch u) 1 (2/g.t) (fun z => g.soft z u) where
  zero z hz := by
    rw [show g.soft z u = 0 from by_contra fun h => hz (g.soft_supp h), Complex.ofReal_zero]
  bound z := by simpa [abs_of_nonneg (g.soft_nonneg z u)] using g.soft_le z u
  lip z w hz hw := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, soft, _root_.ite_eq_left hz,
      soft, _root_.ite_eq_left hw]
    refine (g.prod_lip ..).trans ?_
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, div_mul_eq_mul_div, two_mul, add_div]
    exact add_le_add
      (div_le_div_of_nonneg_right (Complex.abs_re_le_norm (z-w)) g.ht.le)
      (div_le_div_of_nonneg_right (Complex.abs_im_le_norm (z-w)) g.ht.le)

/-! ### Layer-cake: extraction by averaging indicators of intervals -/

private lemma integral_hat (x : ℝ) (c : ℂ) :
    ∫ s in Ioc 0 g.t, (Ici |x|).indicator (fun _ => c) s =
      g.t • (c * g.hat x) := by
  have e : Ici |x| ∩ Icc 0 g.t = Icc |x| g.t := by
    ext s; simp only [mem_inter_iff, mem_Ici, mem_Icc]; exact
      ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,(abs_nonneg _).trans h.1,h.2⟩⟩
  have e' : g.t * g.hat x = max (g.t - |x|) 0 := by
    rw [hat, mul_max_of_nonneg _ _ g.ht.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ _ g.ht.ne', max_comm]
  rw [← integral_Icc_eq_integral_Ioc, integral_indicator_const _ measurableSet_Ici,
    Measure.real, Measure.restrict_apply measurableSet_Ici, e,
    ← Measure.real, Real.volume_real_Icc, ← e', mul_smul]
  congr 1
  rw [Complex.real_smul, mul_comm]

private lemma extract {S : Finset ℂ} (f : ℂ → ℝ) (p : ℂ → ℂ) {τ : ℝ}
    (h : τ < ‖∑ z ∈ S, p z * g.hat (f z)‖) :
    ∃ s ∈ Ioc 0 g.t, τ < ‖∑ z ∈ S, if |f z| ≤ s then p z else 0‖ := by
  by_contra! hc
  have b : ‖∫ s in Ioc 0 g.t, ∑ z ∈ S, (Ici |f z|).indicator (fun _ => p z) s‖ ≤
      τ * volume.real (Ioc 0 g.t) :=
    norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
      (fun s hs => by simpa [indicator] using hc s hs)
  rw [integral_finsetSum _ (fun _ _ => (integrable_const _).indicator measurableSet_Ici)] at b
  simp_rw [integral_hat, ← Finset.smul_sum] at b
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos g.ht, Real.volume_real_Ioc_of_le g.ht.le,
    sub_zero, mul_comm τ] at b
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_left h g.ht)

lemma subrectangle {S : Finset ℂ} (hS : ∀ z ∈ S, z.re ≤ 0) {u : ℂ}
    (hu : u.re ≤ 0) {p : ℂ → ℂ} {τ : ℝ}
    (h : τ < ‖∑ z ∈ S, p z * g.soft z u‖) :
    ∃ V, Rectangle V ∧ V ⊆ g.patch u ∧ τ < ‖∑ z ∈ S, V.indicator p z‖ := by
  let f (z : ℂ) := z.re-u.re
  let f' (z : ℂ) := z.im-u.im
  obtain ⟨r,hr,h'⟩ := g.extract (S := S) f' (fun z => p z * g.hat (f z)) (τ := τ) (by
    refine h.trans_eq (congrArg _ (Finset.sum_congr rfl (fun z hz => ?_)))
    rw [soft, _root_.ite_eq_left (hS z hz), Complex.ofReal_mul, ← mul_assoc])
  obtain ⟨s,hs,h''⟩ := g.extract (S := S) f (fun z => if |f' z| ≤ r then p z else 0)
    (τ := τ) (by simpa only [ite_mul, zero_mul] using h')
  refine ⟨_, rectangle hu hs.1 hr.1,
    fun z hz => ⟨hz.1,hz.2.1.trans hs.2, hz.2.2.trans hr.2⟩, ?_⟩
  refine h''.trans_eq (congrArg _ (Finset.sum_congr rfl (fun z hz => ?_)))
  simp [indicator, rect, hS z hz, f, f', ite_and]

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
