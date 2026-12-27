module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Number
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prize

@[expose] public noncomputable section

/-!
# Numerical room for the comparisons

Among others: the small shapes have tiny boxes; tests on zone intervals
of height 1/N satisfy smallness requirements; an auxiliary band of
mass W(1−1/N) fits at the same time.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict

open Real SharedCat P2 Primary

variable {ι : Type} [Fintype ι] {r : Round ι}

namespace Round.Ready

variable (hr : r.Ready)
include hr

lemma four_L : 4 ≤ r.L := (by norm_num : (4:ℝ) ≤ 1000).trans hr.thousand_L

lemma D_L : (r.D:ℝ) ≤ r.L := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2)).trans hr.D_up

lemma floor_pos : 0 < 1 / (r.N:ℝ) := one_div_pos.mpr hr.N_pos

lemma floor_small : 1 / (r.N:ℝ) ≤ (1000:ℝ)⁻¹ :=
  hr.one_div_fee.trans (hr.fee_le.trans hr.ε_small)

lemma floor_W : 1 / (r.N:ℝ) ≤ r.W :=
  (one_div_le_one_div_of_le hr.L_pos hr.L_N').trans hr.W_lo

lemma wide_floor : 1/(r.N:ℝ)^4 ≤ 1/r.N :=
  one_div_le_one_div_of_le hr.N_pos (le_self_pow₀ hr.one_le_N (by decide))

lemma wide_half : 1/(r.N:ℝ)^4 ≤ (1/r.N)/2 := by
  round_pos hr.toOk
  have a := hr.two_le_L
  have b := hr.L_N'
  have c := hr.one_le_N
  powerlog a b c ⊢
  linear_combination a+b+2*c

lemma room : r.L^10 / r.N ≤ r.fee := by
  round_pos hr.toOk
  have := hr.fee_pos
  have a := hr.asym
  have b := hr.L_N
  have c := hr.one_le_L
  powerlog a b c ⊢
  linarith only [a,b,c]

lemma slope_small : r.L * (1/(r.N:ℝ)) ≤ 1 / √r.N := by
  round_pos hr.toOk
  have a := hr.L_N
  have b := hr.one_le_L
  powerlog a b ⊢
  linarith only [a,b]

lemma quarter : r.L / r.N ≤ r.fee/4 := by
  round_pos hr.toOk
  have := hr.fee_pos
  have a := hr.four_L
  have b := hr.room
  have c := hr.one_le_L
  powerlog a b c ⊢
  linarith only [a,b,c]

lemma quarter_floor : 1/(r.N:ℝ) ≤ r.fee/4 :=
  (div_le_div_of_nonneg_right hr.one_le_L hr.N_pos.le).trans hr.quarter

lemma qpos : 0 < 1 - r.fee/4 := by linarith only [hr.less_fee]

variable (s : Stage r)

lemma zone_len : 2*s.ℓ ≤ 1/r.N := by
  stage_pos hr.toOk s
  have a := hr.ℓ_hi s
  have b := hr.L_N
  have c := hr.one_le_L
  have d := hr.two_le_L
  powerlog a b c d ⊢
  linarith only [a,b,c,d]

lemma zone_loss : 4*s.ℓ ≤ (r.fee/4)*(1/r.N) := by
  stage_pos hr.toOk s
  have := hr.fee_pos
  have a := hr.ℓ_hi s
  have b := hr.room
  have d := hr.four_L
  have e := hr.one_le_L
  have f := hr.L_N
  have g := hr.asym
  powerlog a b d e f g ⊢
  linarith only [a,b,d,e,f,g]

lemma age_floor : s.h ≤ 1/r.N := by
  stage_pos hr.toOk s
  have a := hr.h_hi s
  have b := hr.L_N
  have c := hr.one_le_L
  powerlog a b c ⊢
  linarith only [a,b,c]

lemma box_thin : s.h ≤ s.ℓ / √r.N := hr.thin s

lemma wide_age : 1/(r.N:ℝ)^4 ≤ s.h := by
  stage_pos hr.toOk s
  have a := hr.h_lo s
  have b := hr.one_le_N
  powerlog a b ⊢
  linarith only [a,b]

lemma wide_len : 1/(r.N:ℝ)^4 ≤ s.ℓ := by
  stage_pos hr.toOk s
  have a := hr.ℓ_lo s
  have b := hr.one_le_N
  powerlog a b ⊢
  linarith only [a,b]

lemma steep (i : ι) : √r.N ≤ (s.v i)⁻¹ := by
  stage_pos hr.toOk s
  have := hr.v_pos s i
  have a := hr.v_coe_hi s i
  have b := hr.L_N
  have c := hr.one_le_L
  powerlog a b c ⊢
  linarith only [a,b,c]

lemma small (i : ι) : (s.v i)⁻¹ * s.h ≤ 1 / √r.N := by
  stage_pos hr.toOk s
  have := hr.v_pos s i
  have a := hr.v_coe_lo s i
  have b := hr.h_hi s
  have c := hr.one_le_N
  powerlog a b c ⊢
  linear_combination a + b + c/2

lemma v_tiny (i : ι) : s.v i ≤ r.fee/4 := (hr.v_coe_hi s i).trans hr.quarter

lemma zone_width : s.ℓ ≤ 1/r.N :=
  (le_mul_of_one_le_left s.ℓ_pos.le (by norm_num : (1:ℝ) ≤ 2)).trans (hr.zone_len s)

lemma fits : 2*s.ℓ ≤ 0.54 :=
  (hr.zone_len s).trans (hr.floor_small.trans (by norm_num))

lemma period : s.ℓ ≤ 0.54 :=
  (hr.zone_width s).trans (hr.floor_small.trans (by norm_num))

lemma zone_usable : (1/(r.N:ℝ)) * (2*s.ℓ) ≤ r.W :=
  (mul_le_of_le_one_right hr.floor_pos.le ((hr.fits s).trans (by norm_num))).trans hr.floor_W

/-- Cost in score of reaching depth s.h and apertures s.v. -/
lemma width_fee {k : ι → ℝ} (hk : ∀ i, k i ≤ r.L) :
    s.h / (1/r.N) + ∑ i, k i * s.v i ≤ r.fee := by
  calc
    _ ≤ (r.L * (r.L / r.N)) + ∑ _i : ι, r.L * (r.L / r.N) := by
      apply add_le_add
      · stage_pos hr.toOk s
        have a := hr.h_hi s
        have b := hr.one_le_L
        powerlog a b ⊢
        linear_combination a + 2*b
      · exact Finset.sum_le_sum fun i _ => mul_le_mul (hk i) (hr.v_coe_hi s i)
          (hr.v_pos s i).le hr.L_pos.le
    _ = r.D * (r.L * (r.L / r.N)) := by
      simp [D, Nat.card_eq_fintype_card, add_mul, add_comm]
    _ ≤ _ := by
      apply le_trans _ hr.room
      round_pos hr.toOk
      have : (0:ℝ) < r.D := by exact_mod_cast hr.D_lo
      have a := hr.D_L
      have b := hr.one_le_L
      powerlog a b ⊢
      linear_combination a+7*b

lemma window_len : 1 / (r.N:ℝ)^4 ≤ (1-r.ε) * s.ℓ := by
  stage_pos hr.toOk s
  have h : 1/2 ≤ 1-r.ε := by linarith only [r.ε_le]
  apply le_trans _ (mul_le_mul_of_nonneg_right h s.ℓ_pos.le)
  have b := hr.two_le_L
  have c := hr.ℓ_lo s
  have d := hr.L_N'
  have e := hr.one_le_N
  powerlog b c d e ⊢
  linear_combination b+c+d+e

lemma q_prize : s.q * r.L ≤ s.prize := by
  apply le_trans _ (hr.prize_lb s)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (hr.q_pos s).le
  stage_pos hr.toOk s
  have a := hr.T_ten s
  have b := hr.thousand_L
  have c := hr.L_N'
  have d := hr.one_le_N
  powerlog a b c d ⊢
  linarith only [a,b,c,d]

/-! ### Launch positions -/

lemma range_big : 1000 ≤ Showcase.range ι r.N :=
  hr.thousand_N.trans (le_self_pow₀ hr.one_le_N (by change 500*r.D ≠ 0; have := hr.D_lo; omega))

lemma band_small : 8 * (r.A ⊥ : ℝ) ≤ Showcase.range ι r.N := by
  change 8 * ((r.N ^ (200*r.D+4) : ℕ):ℝ) ≤ (r.N:ℝ)^(500*r.D)
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right (le_trans (by norm_num) hr.thousand_N)
    (pow_nonneg hr.N_pos.le _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr.one_le_N (by have := hr.D_lo; omega)

lemma night_bounds (a : r.Band) (y : ℝ) (hy : |y| ≤ s.ℓ) :
    let x := r.nominal a + y
    |x| ≤ Showcase.range ι r.N ∧ x ≤ -(Showcase.range ι r.N/2) := by
  have ha : (a:ℝ) ≤ r.A ⊥ := by exact_mod_cast a.isLt.le
  rw [nominal, show (r.N:ℝ)^(500*r.D) = Showcase.range ι r.N from rfl]
  dsimp only
  rw [abs_le]
  constructor
  · constructor <;>
      linarith only [ha, show (0:ℝ) ≤ a by positivity, abs_le.mp hy, s.ℓ_pos,
        hr.period s, hr.range_big, hr.band_small]
  · linarith only [ha,abs_le.mp hy,s.ℓ_pos,hr.period s,hr.range_big,hr.band_small]

end Round.Ready
end BSD.H.Restrict

/-!
# The witness banks

For the remaining-axes set S, take all small blob witnesses on the
center grid. On axes in S we have large lists; away from S we have
a fixed base and fixed paints.
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

/-- One round of layout/showcase inputs. -/
structure Court (r : Round ι) (g : Layout I X) (w : Showcase I)
    (e : Effects X V) (η : ℝ) : Prop extends r.Ready where
  layout : g.Good r.W
  mass : size (⊤:X) = r.W
  tint : I.frac w.star = r.tint
  good : w.Good g e r.W r.N η
  rel : Showcase.rel r.N η ≤ r.fee/4

namespace Court

variable (hp : Court r g w e η) (s : Stage r)

/-- Reference zone band and age. -/
def zoneBox (hp : Court r g w e η) (s : Stage r) : FreqBox :=
  .ofLen (w.zone - s.ℓ) (2*s.ℓ) (1/r.N)
    (mul_pos (by norm_num) s.ℓ_pos) (hp.fits s) hp.floor_pos

@[simp] lemma zone_x : (hp.zoneBox s).x = w.zone - s.ℓ := rfl
@[simp] lemma zone_len : (hp.zoneBox s).len = 2*s.ℓ := by simp [zoneBox]
@[simp] lemma zone_h : (hp.zoneBox s).h = 1/r.N := rfl
@[simp] lemma zone_y : (hp.zoneBox s).y = w.zone + s.ℓ := by simp [zoneBox]; ring
lemma zone_fit : (hp.zoneBox s).μ ≤ r.W := by
  rw [FreqBox.μ,zone_len,zone_h]; exact hp.zone_usable s

open scoped Classical

def bases (r : Round ι) (w : Showcase I) (S : Finset (Axis ι)) : Finset ℝ :=
  if ⊥ ∈ S then univ.image (fun b => r.nominal b) else {w.zone}

def colors (w : Showcase I) (S : Finset (Axis ι)) (i : ι) : Finset (I.Paint i) :=
  if (i : Axis ι) ∈ S then w.low i else {w.high i}

def seed (hp : Court r g w e η) (s : Stage r) (p : I.Pattern) (x : ℝ)
    (b : r.Bin) (c : r.Cell) : Blob I where
  B := .ofLen (x + (r.center b c - 1/2) * s.ℓ) s.ℓ s.h s.ℓ_pos (hp.period s) s.h_pos
  tint := w.star
  paint := p
  k := fun i => (s.v i)⁻¹

def bank (hp : Court r g w e η) (s : Stage r) (S : Finset (Axis ι)) : Bank X where
  set :=
    ((bases r w S ×ˢ Fintype.piFinset (colors w S)) ×ˢ (univ ×ˢ univ)).image
      fun ((x,p),b,c) => g.simplex (hp.seed s p x b c)
  target := s.prize * ∏ i ∈ S, s.K i

/-- Which blobs are used by the bank. -/
structure Member (hp : Court r g w e η) (s : Stage r)
    (S : Finset (Axis ι)) (a : Blob I) : Prop extends s.Shape a where
  star : a.tint = w.star
  color : ∀ i, a.paint i ∈ colors w S i
  center : ∃ x ∈ bases r w S, ∃ b c, a.B.x = x + (r.center b c - 1/2) * s.ℓ

lemma seed_shape (p x b c) : s.Shape (hp.seed s p x b c) :=
  ⟨rfl, by simp [seed], hp.tint, rfl⟩

variable {S : Finset (Axis ι)} {a : Blob I}

lemma seed_eq (ha : s.Shape a) (ht : a.tint = w.star) {x b c}
    (hc : a.B.x = x + (r.center b c - 1/2) * s.ℓ) :
    hp.seed s a.paint x b c = a := by
  refine Blob.ext ?_ ht.symm rfl ha.slope.symm
  refine FreqBox.ext hc.symm ?_ ha.height.symm
  simp only [seed, FreqBox.ofLen_y, ← hc]
  rw [← ha.len, FreqBox.len, add_sub_cancel]

lemma of_mem {F} (h : F ∈ (hp.bank s S).set) :
    ∃ a, hp.Member s S a ∧ g.simplex a = F := by
  obtain ⟨⟨⟨x,p⟩,b,c⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hp'⟩ := mem_product.mp (mem_product.mp hm).1
  exact ⟨hp.seed s p x b c, ⟨hp.seed_shape .., rfl, Fintype.mem_piFinset.mp hp',
    x,hx,b,c,rfl⟩, rfl⟩

lemma Member.mem {hp : Court r g w e η} {s : Stage r}
    (ha : hp.Member s S a) : g.simplex a ∈ (hp.bank s S).set := by
  obtain ⟨x,hx,b,c,hc⟩ := ha.center
  exact mem_image.mpr ⟨((x,a.paint),b,c), mem_product.mpr
    ⟨mem_product.mpr ⟨hx,Fintype.mem_piFinset.mpr ha.color⟩,
     mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,
    congrArg g.simplex (hp.seed_eq s ha.toShape ha.star hc)⟩

/-! ### Counting -/

lemma target_eq (S) :
    (hp.bank s S).target = s.prize * ∏ i ∈ S, s.K i := rfl

lemma target_lo (S) : s.q * r.L ≤ (hp.bank s S).target := by
  rw [target_eq]
  apply (hp.q_prize s).trans
  exact le_mul_of_one_le_right ((mul_pos (hp.q_pos s) hp.L_pos).le.trans (hp.q_prize s))
    (one_le_prod₀ (fun i _ => hp.K_one s i))

lemma target_pos (S) : 0 < (hp.bank s S).target :=
  (mul_pos (hp.q_pos s) hp.L_pos).trans_le (hp.target_lo s S)

lemma target_start : (hp.bank s univ).target = s.advance := by
  rw [target_eq,Stage.advance]

lemma target_ratio {i} (hi : i ∈ S) :
    (hp.bank s S).target = s.K i * (hp.bank s (S.erase i)).target := by
  rw [target_eq,target_eq,← mul_prod_erase S _ hi,mul_left_comm]

include hp in
lemma count_lists (S) :
    ((bases r w S).card:ℝ) * ∏ i, ((colors w S i).card:ℝ) ≤
      (r.L^23)^r.D * ∏ i ∈ S, s.K i := by
  let f (i : Axis ι) : ℝ := r.L^23 * (if i ∈ S then s.K i else 1)
  have yes (i) (h : i ∈ S) : 2 * (r.A i:ℝ) ≤ f i := by
    simp only [f,h,_root_.ite_true]
    have h1 : (r.A i:ℝ) ≤ r.L^22 * s.K i :=
      (div_le_iff₀' (pow_pos hp.L_pos _)).mp (hp.K_lo s i)
    rw [pow_succ', mul_assoc]
    exact mul_le_mul hp.two_le_L h1 (by positivity) hp.L_pos.le
  have no (i) (h : i ∉ S) : 1 ≤ f i := by
    simpa [f,h] using one_le_pow₀ (n:=23) hp.one_le_L
  have base : ((bases r w S).card:ℝ) ≤ f ⊥ := by
    rw [bases]
    split
    · rename_i h
      apply le_trans _ (yes ⊥ h)
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
      norm_cast
      exact card_image_le.trans (by simp [Round.Band])
    · rename_i h; simpa using no ⊥ h
  have color (i : ι) : ((colors w S i).card:ℝ) ≤ f i := by
    rw [colors]
    split
    · rename_i h
      apply le_trans _ (yes i h)
      change _ ≤ 2 * (Showcase.qty ι r.N : ℝ)
      exact_mod_cast hp.good.qty_hi i
    · rename_i h; simpa using no i h
  have card : Fintype.card (Axis ι) = r.D := by
    change Fintype.card (Option ι) = _
    simp [Round.D, Nat.card_eq_fintype_card]
  calc
    _ ≤ f ⊥ * ∏ i : ι, f i :=
      mul_le_mul base (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => color i))
        (prod_nonneg (fun _ _ => by positivity)) (le_trans (by positivity) base)
    _ = ∏ i, f i := (Fintype.prod_option (α:=ι) f).symm
    _ = _ := by simp only [f, prod_mul_distrib, prod_const, card_univ, card,
      prod_ite_mem, univ_inter]

lemma count (S) :
    (hp.bank s S).reserve s ≤ r.overhead * (hp.bank s S).target := by
  let t := 23*r.D + 28
  have tar := hp.target_pos s S
  have pos := mul_pos (hp.q_pos s) hp.L_pos
  have one : s.q * r.L ≤ r.L^t * (hp.bank s S).target :=
    (hp.target_lo s S).trans (le_mul_of_one_le_left tar.le (one_le_pow₀ hp.one_le_L))
  have count' : (hp.bank s S).set.card * (s.q * r.L) ≤ r.L^t * (hp.bank s S).target := by
    rw [target_eq]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) pos.le).trans
    rw [card_product, card_product, Fintype.card_piFinset, card_product, card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [mul_assoc, mul_assoc (r.k:ℝ), ← mul_assoc _ s.q]
    have hL := hp.L_pos
    have hq := hp.q_pos s
    have grid := mul_le_mul hp.k_L
      (mul_le_mul_of_nonneg_right (hp.M_le_prize s) hL.le) (by positivity) hL.le
    have lists := hp.count_lists s S
    apply (mul_le_mul lists grid (by positivity)
      ((mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))).trans lists)).trans
    dsimp only [t]
    rw [pow_add, pow_mul]
    exact le_of_eq (by ring)
  rw [Bank.reserve,add_mul,one_mul]
  apply (add_le_add count' one).trans
  rw [← two_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ tar.le
  apply (mul_le_mul_of_nonneg_right hp.two_le_L (pow_nonneg hp.L_pos.le _)).trans
  rw [← pow_succ', Round.overhead]
  exact pow_le_pow_right₀ hp.one_le_L (by dsimp only [t]; omega)

attribute [irreducible] bank

include hp in
lemma standard [CompleteSpace X] (ha : s.Shape a) :
    s.Standard (g.simplex a) := by
  refine ⟨g.simplex_nonneg a, g.simplex_le_one a, ?_, ?_⟩
  · rw [ha.trace hp.toOk hp.layout, hp.mass]
  · rw [ha.inner_self hp.toOk hp.layout, hp.mass]

lemma bank_good [CompleteSpace X] (S) : (hp.bank s S).Good s := by
  refine ⟨hp.target_pos s S, ?_, hp.count s S⟩
  intro F hF
  obtain ⟨a,ha,rfl⟩ := hp.of_mem s hF
  exact hp.standard s ha.toShape

/-! ### Witnesses -/

include hp in
lemma tinyBox (ha : s.Shape a) : a.TinyBox r.W r.N where
  toOK := ha.ok hp.toOk
  height := ha.height.symm ▸ hp.wide_age s
  length := ha.len.symm ▸ hp.wide_len s
  short := ha.len.symm ▸ hp.zone_width s
  thin := by rw [ha.height,ha.len]; exact hp.box_thin s
  steep := by rw [ha.slope]; exact hp.steep s

omit [Fintype ι] [LinearOrder ι] in
lemma center_abs (b c) : |(r.center b c - 1/2) * s.ℓ| ≤ s.ℓ := by
  rw [abs_mul,abs_of_pos s.ℓ_pos]
  exact mul_le_of_le_one_left s.ℓ_pos.le
    (abs_le.mpr (by constructor <;> linarith only [r.ε_pos, abs_le.mp (r.center_bound b c)]))

namespace Member

variable {hp s} (ha : hp.Member s S a)
include ha

lemma tinyBox : a.TinyBox r.W r.N := hp.tinyBox s ha.toShape

lemma low {i : ι} (hi : (i : Axis ι) ∈ S) : a.paint i ∈ w.low i := by
  simpa [colors,hi] using ha.color i

lemma high {i : ι} (hi : (i : Axis ι) ∉ S) : a.paint i = w.high i := by
  simpa [colors,hi] using ha.color i

lemma all_low (h : ∀ i : ι, (i : Axis ι) ∈ S) : w.Low a :=
  ⟨ha.star, fun i => ha.low (h i)⟩

lemma night (h : ⊥ ∈ S) :
    Showcase.Launch r.N a ∧ a.B.x ≤ -(Showcase.range ι r.N/2) := by
  obtain ⟨x,hx,b,c,hc⟩ := ha.center
  rw [bases,_root_.ite_eq_left h] at hx
  obtain ⟨a',_,rfl⟩ := mem_image.mp hx
  rw [Showcase.Launch,hc]
  exact hp.night_bounds s a' _ (center_abs s b c)

lemma zone_center (h : ⊥ ∉ S) :
    ∃ b c, a.B.x = w.zone + (r.center b c - 1/2) * s.ℓ := by
  obtain ⟨x,hx,b,c,hc⟩ := ha.center
  have : x = w.zone := by simpa [bases,h] using hx
  exact ⟨b,c,this ▸ hc⟩

lemma zone_dist (h : ⊥ ∉ S) : |a.B.x - w.zone| ≤ s.ℓ := by
  obtain ⟨b,c,hc⟩ := ha.zone_center h
  rw [hc, add_sub_cancel_left]
  exact center_abs s b c

lemma zone (h : ⊥ ∉ S) : w.AtZone r.N a :=
  (ha.zone_dist h).trans (hp.zone_width s)

lemma in_zone (h : ⊥ ∉ S) : a.B ≤ hp.zoneBox s := by
  rw [FreqBox.le_iff, FreqBox.band_subset, zone_x, zone_y, zone_h, ha.height]
  refine ⟨?_, hp.age_floor s⟩
  have len : a.B.y - a.B.x = s.ℓ := ha.len
  obtain ⟨b,c,hc⟩ := ha.zone_center h
  have hm : (r.center b c - 1/2) * s.ℓ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [abs_le.mp (r.center_bound b c), r.ε_pos]) s.ℓ_pos.le
  constructor <;> linarith only [abs_le.mp (ha.zone_dist h), len, hc, hm]

end Member

lemma midnight {F} (h : F ∈ (hp.bank s univ).set) : e.cheap F r.tiny := by
  obtain ⟨a,ha,rfl⟩ := hp.of_mem s h
  rw [Round.tiny]
  exact hp.good.midnight ha.tinyBox (ha.night (mem_univ _)).2
    (ha.all_low (fun _ => mem_univ _))

lemma start {a : Blob I} (d b c)
    (ha : s.Shape a) (hl : w.Low a)
    (hx : a.B.x = r.nominal d + (r.center b c - 1/2) * s.ℓ) :
    g.simplex a ∈ (hp.bank s univ).set := by
  apply Member.mem
  refine ⟨ha,hl.tint,?_, (r.nominal d), ?_, b,c,?_⟩
  · simpa [colors] using hl.labels
  · rw [bases,_root_.ite_eq_left (mem_univ _)]
    exact mem_image_of_mem _ (mem_univ d)
  · exact hx

/-- At the end only the center grid. -/
def finish (hp : Court r g w e η) (s : Stage r) :=
  hp.seed s w.high w.zone

lemma end_mem {F} (h : F ∈ (hp.bank s ∅).set) :
    ∃ b c, g.simplex (hp.finish s b c) = F := by
  obtain ⟨a,ha,rfl⟩ := hp.of_mem s h
  obtain ⟨b,c,hc⟩ := ha.zone_center (by simp)
  have hp' : a.paint = w.high := funext fun _ => ha.high (by simp)
  exact ⟨b,c,congrArg g.simplex (by rw [finish,← hp',hp.seed_eq s ha.toShape ha.star hc])⟩

end Court
end BSD.H.Restrict.Move

end OAI.NumberTheory.BirchSwinnertonDyer
