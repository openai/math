module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Race
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Menu

/-!
# Cells, masks, game numbers

For a round (`Round.Ok`, geometry slack ≤ 1), fix an arbitrarily
fine common mesh respecting all shapes at all stages. We specify
the basic combinatorics of the geometry games.

* `Mesh`: mesh denominator with alignment conditions.
* `Mesh.Site`: one axis cell; `Pixel` groups one site per axis.
  The sample score ξ uses upper age endpoints.
* `Mesh.center` would conflict with round centers; we use
  `Mesh.central` for the set of central sites on an axis.
* Game numbers: prices defined from probe energy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}


abbrev Label (r : Round ι) (i : WithBot ι) := Fin (r.A i)

/-! ## Column ranges

Arithmetic horizontal coordinates are offsets from nominal
band midpoint in units of final width. -/

structure Span where
  lo : ℝ
  hi : ℝ

def Span.len (S : Span) := S.hi - S.lo

instance : LE Span where
  le S T := T.lo ≤ S.lo ∧ S.hi ≤ T.hi

instance : Min Span where
  min S T := ⟨max S.lo T.lo, min S.hi T.hi⟩

def strip (r : Round ι) (b : r.Bin) (c : r.Cell) : Span :=
  ⟨r.center b c - 1/2, r.center b c + 1/2⟩

def window (r : Round ι) (b : r.Bin) : Span :=
  ⟨r.mid b - (1-r.ε)/2, r.mid b + (1-r.ε)/2⟩

def mini (s : Stage r) (a : Entry r) : Span :=
  ⟨(window r a.bin).lo * (a.width / s.ℓ),
   (window r a.bin).hi * (a.width / s.ℓ)⟩

/-- Right part used for the pilot. -/
def right (r : Round ι) : Span := ⟨r.ε / 2, 1⟩

def probeDepth (s : Stage r) (i : WithBot ι) (a : Entry r) (t : Fin (seats r)) : ℝ :=
  a.depth i t / s.depth i

def Aligned (n : ℕ) (x : ℝ) := ∃ z : ℤ, (z : ℝ) = x * n
def AlignedSpan (n : ℕ) (S : Span) := Aligned n S.lo ∧ Aligned n S.hi

structure Mesh [LinearOrder ι] [Fintype ι] (r : Round ι) where
  ok : r.Ok
  slack : r.slack ≤ 1
  n : ℕ
  large : r.k ≤ n
  align : Aligned n r.ε
  probe_aligned (s : Stage r) (i) (a) (t) : Aligned n (probeDepth s i a t)
  right_aligned : AlignedSpan n (right r)
  strip_aligned (b c) : AlignedSpan n (strip r b c)
  window_aligned (b) : AlignedSpan n (window r b)
  mini_aligned (s : Stage r) (a) : AlignedSpan n (mini s a)

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r)

/-! ## Sites and scores -/

instance : NeZero M.n := ⟨(r.k_pos.trans_le M.large).ne'⟩

def step : ℝ := 1 / M.n

def columns (i : WithBot ι) : ℕ :=
  WithBot.recBotCoe (2*M.n) (fun _ ↦ 1) i

instance (i : WithBot ι) : NeZero (M.columns i) := by
  cases i with
  | bot => exact inferInstanceAs (NeZero (2*M.n))
  | coe i => exact inferInstanceAs (NeZero 1)

abbrev Col (i : WithBot ι) := Fin (M.columns i)
abbrev Age := Fin M.n
abbrev Ages := WithBot ι → M.Age
abbrev Pixel := M.Ages × M.Col ⊥
abbrev Site (i : WithBot ι) := M.Col i × M.Age

instance (i : ι) : Unique (M.Col i) := inferInstanceAs (Unique (Fin 1))

def lower (a : M.Age) : ℝ := a * M.step
def upper (a : M.Age) : ℝ := M.lower a + M.step

def slot (c : M.Col ⊥) : Span :=
  let L := c * M.step - 1
  ⟨L,L + M.step⟩

def site (x : M.Pixel) (i : WithBot ι) : M.Site i :=
  ⟨WithBot.recBotCoe x.2 (fun _ ↦ default) i, x.1 i⟩

def ξ (x : M.Ages) : ℝ :=
  max (1 - ∑ i, M.upper (x i)) 0

/-- Mean of the sample over ages. -/
def μ : ℝ := 𝔼 x : M.Ages, M.ξ x

/-- Mean square over ages. -/
def ν : ℝ := 𝔼 x : M.Ages, (M.ξ x)^2

/-! ## Masks -/

def cols (i : WithBot ι) (S : Span) : Finset (M.Col i) :=
  WithBot.recBotCoe
    {c | M.slot c ≤ S} (fun _ ↦ univ) i

def young (y : ℝ) : Finset M.Age := {a | M.upper a ≤ y}

def initial (i : WithBot ι) : Finset (M.Site i) := univ ×ˢ M.young r.ε

def central (i : WithBot ι) (b : r.Bin) : Finset (M.Site i) :=
  M.cols i (window r b) ×ˢ (M.young r.ε)ᶜ

def fresh (i : WithBot ι) (b : r.Bin) (y : ℝ) : Finset (M.Site i) :=
  M.cols i (window r b) ×ˢ M.young y

def pilot : Finset (M.Site ⊥) :=
  M.cols ⊥ (right r) ×ˢ M.young r.ε

def probe (s : Stage r) (i : WithBot ι) (a : Entry r) (t : Fin (seats r)) : Finset (M.Site i) :=
  M.cols i (mini s a) ×ˢ M.young (probeDepth s i a t)

/-- In a band's columns. -/
def Band (b : r.Bin) (c : r.Cell) (x : M.Pixel) : Prop :=
  x.2 ∈ M.cols ⊥ (strip r b c)

def Pilot (x : M.Pixel) : Prop := M.site x ⊥ ∈ M.pilot

def Central (b : r.Bin) (x : M.Pixel) : Prop :=
  ∀ i, M.site x i ∈ M.central i b

def Active (b : r.Bin) (x : M.Pixel) (i : WithBot ι) : Prop :=
  ∀ l < i, M.site x l ∈ M.central l b

structure Scheme (s : Stage r) where
  pick : WithBot ι → M.Ages → r.Bin → Entry r
  small (i y j) : (pick i y j).time < s.turn i
  predict (i) {y z} : (∀ l < i, y l = z l) → pick i y = pick i z

def Probe (s : Stage r) (P : M.Scheme s) (b : r.Bin) (i : WithBot ι)
    (c : Chair r) (x : M.Pixel) : Prop :=
  M.Active b x i ∧ M.site x i ∈ M.probe s i (P.pick i x.1 c.1) c.2

/-! ## Weights and game numbers -/

variable (s : Stage r)

/-- Area per site on an axis. -/
def area (i : WithBot ι) : ℝ :=
  (if i = ⊥ then M.step else 1) * M.step * s.v i

/-- Fraction of volume per pixel. -/
def vol : ℝ := ∏ i, M.area s i

/-- Sampled mean and standardized divisor. -/
def m : ℝ := s.V * M.μ

def σ : ℝ := √(s.V * M.ν)

def slope : ℝ := M.m s / M.σ s

def glow : ℝ :=
  𝔼 x : M.Ages, if x ⊥ ∈ M.young r.ε then (M.ξ x)^2 else 0

def gain : ℝ := (s.T * s.V / M.σ s) * M.glow

/-- Energy over pixels of a probe signal (in one factor). -/
def power (P : M.Scheme s) (b : r.Bin) (i : WithBot ι) (c : Chair r) : ℝ :=
  𝔼 x : M.Pixel, if M.Probe s P b i c x then (M.ξ x.1)^2 else 0

def game (P : M.Scheme s) (i : WithBot ι) : Game r.k where
  seats _ := seats r
  price c := s.T^2 * M.power s P 0 i c / M.ν

/-- Sharp sampling hypotheses, achieved by taking a fine mesh. -/
class Sharp : Prop where
  mean (s : Stage r) : M.m s ∈ Set.Icc ((1-r.ε)*s.m) s.m
  square (s : Stage r) : (M.σ s)^2 ∈ Set.Icc ((1-r.ε)*s.σ^2) (s.σ^2)

attribute [irreducible] μ ν σ m slope glow gain power

end Mesh

/-! ## Common refinements -/

open Filter

lemma eventually_aligned {x : ℝ} (hx : InRat x) :
    ∀ᶠ n : ℕ in atTop, Aligned n.factorial x := by
  obtain ⟨q,rfl⟩ := hx
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  refine ⟨q.num * k, ?_⟩
  rw [hk]
  push_cast
  rw [← mul_assoc, show (q : ℝ) * q.den = (q.num : ℝ) by exact_mod_cast q.mul_den_eq_num]

lemma mesh_exists [LinearOrder ι] [Fintype ι] (ok : r.Ok) (slack : r.slack ≤ 1) (n : ℕ) :
    ∃ M : Mesh r, n ≤ M.n := by
  have two : InRat 2 := .ofNat _
  have whalf : InRat ((1 - r.ε)/2) := .div (.sub .one r.ε_rat) two
  have wl (b) : InRat (window r b).lo := .sub (r.mid_rat b) whalf
  have wh (b) : InRat (window r b).hi := .add (r.mid_rat b) whalf
  have hp : ∀ᶠ m : ℕ in atTop, ∀ s : Stage r, ∀ i a t, Aligned m.factorial (probeDepth s i a t) := by
    simp only [eventually_all]
    exact fun s i a t ↦ eventually_aligned (.div (a.depth_rat i t) (r.depth_rat i _))
  have hr : ∀ᶠ m : ℕ in atTop, AlignedSpan m.factorial (right r) :=
    (eventually_aligned (r.ε_rat.div two)).and (eventually_aligned .one)
  have hs : ∀ᶠ m : ℕ in atTop, ∀ b c, AlignedSpan m.factorial (strip r b c) := by
    simp only [eventually_all]
    exact fun b c ↦ (eventually_aligned ((r.center_rat b c).sub (.div .one two))).and
      (eventually_aligned ((r.center_rat b c).add (.div .one two)))
  have hw : ∀ᶠ m : ℕ in atTop, ∀ b, AlignedSpan m.factorial (window r b) :=
    eventually_all.mpr fun b ↦ (eventually_aligned (wl b)).and (eventually_aligned (wh b))
  have hm : ∀ᶠ m : ℕ in atTop, ∀ s : Stage r, ∀ a, AlignedSpan m.factorial (mini s a) := by
    simp only [eventually_all]
    intro s a
    have hr : InRat (a.width / s.ℓ) :=
      .div (r.sweep_rat _) (r.sweep_rat _)
    exact (eventually_aligned ((wl _).mul hr)).and (eventually_aligned ((wh _).mul hr))
  obtain ⟨m,hmn,hk,hε,hp,hr,hs,hw,hm⟩ := ((eventually_ge_atTop n).and
    ((eventually_ge_atTop r.k).and ((eventually_aligned r.ε_rat).and
      (hp.and (hr.and (hs.and (hw.and hm))))))).exists
  exact ⟨⟨ok, slack, m.factorial, hk.trans m.self_le_factorial, hε, hp, hr, hs, hw, hm⟩,
    hmn.trans m.self_le_factorial⟩

end BSD.H.Restrict.Geo

/-!
# Mesh preliminaries: numerical bounds and resampling
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-! ## Error allowances -/

/-- Large constant. -/
def FACT (r : Round ι) : ℝ := (r.D+2).factorial

lemma slack_eq (r : Round ι) : r.slack = 10000 * FACT r ^ 2 * r.ε := rfl

lemma D_fact (r : Round ι) : (r.D : ℝ) + 2 ≤ FACT r := by
  unfold FACT
  exact_mod_cast Nat.self_le_factorial (r.D+2)

lemma one_fact (r : Round ι) : (1 : ℝ) ≤ FACT r :=
  le_trans (by linarith) (D_fact r)

lemma fac_le (r : Round ι) : ((r.D + 1).factorial : ℝ) ≤ FACT r := by
  unfold FACT
  exact_mod_cast Nat.factorial_le (show r.D+1 ≤ r.D+2 by omega)

lemma big_slack (r : Round ι) : 10000 * r.ε ≤ r.slack := by
  rw [slack_eq]
  gcongr
  · exact r.ε_pos.le
  · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_fact r))

/-! ## Averaging helpers -/

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_yes {P : Prop} (h : P) : ind P = 1 := _root_.ite_eq_left h
lemma ind_no {P : Prop} (h : ¬P) : ind P = 0 := _root_.ite_eq_right h
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [ind,h]

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_yes hp, ind_yes (h hp)]
  · rw [ind_no hp]; exact ind_nonneg _

section
variable {α β : Type} [Fintype α] [Fintype β]

lemma e_prod (f : α × β → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma e_ind (s : Finset α) : 𝔼 x, ind (x ∈ s) = (s.card : ℝ) / Fintype.card α := by
  have h (i : α) : ind (i ∈ s) = if i ∈ s then 1 else 0 := by by_cases hi : i ∈ s <;> simp [hi,ind]
  simp only [h]
  rw [expect_eq_sum_div_card, ← sum_filter (· ∈ s) (fun _ ↦ (1:ℝ))]
  simp

lemma e_resample [Nonempty β] (f : α → ℝ)
    (get : α → β) (plug : α → β → α)
    (h : ∀ a b, plug (plug a b) (get a) = a ∧ get (plug a b) = b) :
    𝔼 a, 𝔼 b, f (plug a b) = 𝔼 a, f a := by
  let g (x : α × β) := (plug x.1 x.2, get x.1)
  have hg : Function.Involutive g := fun x ↦ Prod.ext (h x.1 x.2).1 (h x.1 x.2).2
  have : 𝔼 x : α × β, f (plug x.1 x.2) = 𝔼 x : α × β, f x.1 :=
    Fintype.expect_equiv hg.toPerm _ _ (fun _ ↦ rfl)
  simpa only [e_prod,Fintype.expect_const] using this

end

lemma e_update {α : Type} [DecidableEq α] [Fintype α]
    {β : α → Type} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (f : ((i : α) → β i) → ℝ) (i : α) :
    𝔼 x, 𝔼 y, f (Function.update x i y) = 𝔼 x, f x :=
  e_resample f (· i) _ (by simp)

lemma card_ax [Fintype ι] (r : Round ι) : Fintype.card (WithBot ι) = r.D := by
  rw [Round.D,Nat.card_eq_fintype_card]
  exact Fintype.card_option

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)

include M in
lemma ε_bound : r.ε ≤ 1/10000 := by linarith [(big_slack r).trans M.slack]

lemma n_pos : (0:ℝ) < M.n := Nat.cast_pos.mpr (NeZero.pos _)

lemma step_pos : 0 < M.step := one_div_pos.mpr M.n_pos

lemma step_le : M.step ≤ r.ε :=
  one_div_le_one_div_of_le (by exact_mod_cast r.k_pos) (by exact_mod_cast M.large)

lemma step_mul : M.step * M.n = 1 := by
  rw [step, one_div, inv_mul_cancel₀ M.n_pos.ne']

lemma area_pos (i) : 0 < M.area s i :=
  mul_pos (mul_pos (by split; exact M.step_pos; exact zero_lt_one) M.step_pos) (M.ok.v_pos s i)

lemma vol_pos : 0 < M.vol s := prod_pos (fun i _ ↦ M.area_pos s i)

lemma lower_nonneg (a) : 0 ≤ M.lower a := mul_nonneg (by positivity) M.step_pos.le

lemma lower_lt (a) : M.lower a < M.upper a := lt_add_of_pos_right _ M.step_pos

lemma upper_pos (a) : 0 < M.upper a := (M.lower_nonneg a).trans_lt (M.lower_lt a)

lemma upper_le (a) : M.upper a ≤ 1 := by
  rw [upper, lower, ← add_one_mul]
  exact (mul_le_mul_of_nonneg_right
    (show (a.val:ℝ) + 1 ≤ M.n by exact_mod_cast a.isLt) M.step_pos.le).trans
      (by rw [mul_comm,M.step_mul])

lemma upper_le_lower {a b} (h : a < b) : M.upper a ≤ M.lower b := by
  rw [upper, lower, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.val < b.val from h)) M.step_pos.le

lemma upper_mono : StrictMono M.upper :=
  fun _ _ h ↦ (M.upper_le_lower h).trans_lt (M.lower_lt _)

lemma ξ_nonneg (x) : 0 ≤ M.ξ x := le_max_right ..

lemma ξ_le (x) : M.ξ x ≤ 1 :=
  max_le (sub_le_self _ (sum_nonneg fun _ _ ↦ (M.upper_pos _).le)) zero_le_one

lemma ν_nonneg : 0 ≤ M.ν := by
  rw [ν]
  exact expect_nonneg (fun _ _ ↦ sq_nonneg _)

lemma σ_sq : (M.σ s)^2 = s.V * M.ν := by
  rw [σ, Real.sq_sqrt (mul_nonneg (M.ok.V_pos s).le M.ν_nonneg)]

/-! ## Factors -/

lemma area_bot : M.area s ⊥ = M.step * M.step * s.v ⊥ := by simp [area]
lemma area_coe (i : ι) : M.area s i = M.step * s.v i := by simp [area]

lemma card_age : Fintype.card M.Age = M.n := Fintype.card_fin _

lemma card_col : Fintype.card (M.Col ⊥) = 2 * M.n := Fintype.card_fin _

lemma card_ages : Fintype.card M.Ages = M.n ^ r.D := by
  unfold Ages
  rw [Fintype.card_fun, M.card_age, card_ax r]

lemma card_pixel : Fintype.card M.Pixel = 2 * M.n ^ (r.D + 1) := by
  unfold Pixel
  rw [Fintype.card_prod, M.card_ages, M.card_col, pow_succ]
  ring

lemma vol_eq : M.vol s = s.V * M.step ^ (r.D + 1) := by
  rw [vol, Stage.V]
  simp only [area, prod_mul_distrib, prod_ite_eq', prod_const, card_univ, card_ax r, mem_univ,
    ↓reduceIte, pow_succ]
  ring

lemma vol_mul : M.vol s * Fintype.card M.Pixel = 2 * s.V := by
  rw [M.vol_eq, M.card_pixel]
  push_cast
  calc
    _ = 2 * s.V * (M.step * M.n) ^ (r.D + 1) := by rw [mul_pow]; ring
    _ = _ := by rw [M.step_mul, one_pow, mul_one]

lemma vol_sum (f : M.Pixel → ℝ) :
    M.vol s * ∑ x, f x = 2 * s.V * 𝔼 x, f x := by
  rw [← M.vol_mul, mul_assoc, expect_eq_sum_div_card, card_univ,
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- Area of all sites on an axis. -/
def areaAll (s : Stage r) (i : WithBot ι) := (if i = ⊥ then (2 : ℝ) else 1) * s.v i

lemma area_mul (i) :
    M.area s i * Fintype.card (M.Site i) = areaAll s i := by
  unfold areaAll Site
  rw [Fintype.card_prod,M.card_age]
  cases i with
  | bot =>
    rw [M.area_bot,M.card_col,_root_.ite_eq_left rfl]
    push_cast
    calc
      _ = 2 * s.v ⊥ * (M.step * M.n)^2 := by ring
      _ = _ := by rw [M.step_mul, one_pow,mul_one]
  | coe i =>
    rw [M.area_coe,Fintype.card_unique,one_mul,_root_.ite_eq_right (WithBot.coe_ne_bot (a := i)),one_mul]
    rw [mul_right_comm,M.step_mul,one_mul]

include M in
lemma areaAll_lower (i) : s.v i ≤ areaAll s i :=
  le_mul_of_one_le_left (M.ok.v_pos s i).le (by split <;> norm_num)

include M in
lemma areaAll_pos (i) : 0 < areaAll s i :=
  (M.ok.v_pos s i).trans_le (M.areaAll_lower s i)

include M in
lemma areaAll_upper (i) : areaAll s i ≤ 2 * s.v i :=
  mul_le_mul_of_nonneg_right (by split <;> norm_num) (M.ok.v_pos s i).le

lemma area_card (i) (F : Finset (M.Site i)) :
    M.area s i * F.card = areaAll s i * 𝔼 z, ind (z ∈ F) := by
  rw [← M.area_mul, e_ind, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-! ## Resampling -/

lemma pixel_ext {x y : M.Pixel} (h : ∀ i, M.site x i = M.site y i) : x = y := by
  apply Prod.ext
  · exact funext fun i ↦ congrArg Prod.snd (h i)
  · exact congrArg Prod.fst (h ⊥)

/-- Change one site in a pixel. -/
def plug (x : M.Pixel) (i) (y : M.Site i) : M.Pixel :=
  (Function.update x.1 i y.2,
   (Function.update (fun l ↦ (M.site x l).1) i y.1) ⊥)

lemma plug_site_fn (x i y) :
    M.site (M.plug x i y) = Function.update (M.site x) i y := by
  funext l
  apply Prod.ext
  · cases l with
    | bot =>
      change Function.update (fun t ↦ (M.site x t).1) i y.1 ⊥ = _
      by_cases h : ⊥ = i
      · subst i; simp
      · simp [h]
    | coe _ => exact Subsingleton.elim _ _
  · change Function.update x.1 i y.2 l = _
    obtain rfl | h := eq_or_ne l i
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      rfl

lemma plug_site (x i y) : M.site (M.plug x i y) i = y := by
  rw [M.plug_site_fn, Function.update_self]

lemma plug_off (x) {i l} (y) (hl : l ≠ i) :
    M.site (M.plug x i y) l = M.site x l := by
  rw [M.plug_site_fn, Function.update_of_ne hl]

lemma e_plug (f : M.Pixel → ℝ) (i) :
    𝔼 x, 𝔼 y, f (M.plug x i y) = 𝔼 x, f x := by
  refine e_resample f (fun x ↦ M.site x i) _ fun x y ↦ ⟨M.pixel_ext ?_, M.plug_site ..⟩
  simp [M.plug_site_fn]

lemma e_site (i) (f : M.Site i → ℝ) : 𝔼 x, f (M.site x i) = 𝔼 y, f y := by
  rw [← M.e_plug _ i]
  simp only [M.plug_site, Fintype.expect_const]

lemma e_age (i) (f : M.Age → ℝ) : 𝔼 x : M.Ages, f (x i) = 𝔼 y, f y := by
  rw [← e_update _ i]
  simp only [Function.update_self, Fintype.expect_const]

/-! ## Sharp moments -/

omit [LinearOrder ι] [Fintype ι] in
lemma FACT_eq (r : Round ι) :
    FACT r = ((r.D + 1).factorial : ℝ) * (r.D + 2) := by
  rw [FACT,Nat.factorial_succ]
  push_cast
  ring

variable [M.Sharp]

lemma mean : M.m s ∈ Set.Icc ((1-r.ε)*s.m) s.m := Sharp.mean s
lemma square : (M.σ s)^2 ∈ Set.Icc ((1-r.ε)*s.σ^2) (s.σ^2) := Sharp.square s

lemma μ_scaled :
    ((r.D+1).factorial : ℝ) * M.μ ∈ Set.Icc (1-r.ε) 1 := by
  let s : Stage r := Classical.ofNonempty
  have hm := M.ok.m_pos s
  have he : s.m * (((r.D+1).factorial : ℝ) * M.μ) = M.m s := by
    rw [Stage.m, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos _).ne'), m]
  constructor
  · apply le_of_mul_le_mul_right _ hm
    rw [mul_comm _ s.m, mul_comm _ s.m, he, mul_comm]
    exact (M.mean s).1
  · apply le_of_mul_le_mul_left _ hm
    rw [he, mul_one]
    exact (M.mean s).2

lemma ν_scaled : FACT r * M.ν ∈ Set.Icc (2*(1-r.ε)) 2 := by
  let s : Stage r := Classical.ofNonempty
  have hs := pow_pos (M.ok.σ_pos s) 2
  have hf : (0:ℝ) < (r.D+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : s.σ^2 * (FACT r * M.ν) = 2 * (M.σ s)^2 := by
    rw [M.ok.σ_sq s, FACT_eq, Stage.m, M.σ_sq]
    field_simp
  constructor
  · apply le_of_mul_le_mul_left _ hs
    rw [he, mul_comm (s.σ^2), mul_assoc]
    gcongr
    exact (M.square s).1
  · apply le_of_mul_le_mul_left _ hs
    rw [he, mul_comm _ 2]
    gcongr 1
    exact (M.square s).2

lemma μ_pos : 0 < M.μ :=
  pos_of_mul_pos_right ((r.one_sub_pos).trans_le M.μ_scaled.1) (by positivity)

lemma ν_pos : 0 < M.ν :=
  pos_of_mul_pos_right ((mul_pos (by norm_num) r.one_sub_pos).trans_le M.ν_scaled.1)
    (by linarith [one_fact r])

lemma m_pos : 0 < M.m s := by
  rw [m]
  exact mul_pos (M.ok.V_pos s) M.μ_pos

lemma σ_pos : 0 < M.σ s := by
  rw [σ]
  exact Real.sqrt_pos_of_pos (mul_pos (M.ok.V_pos s) M.ν_pos)

lemma slope_pos : 0 < M.slope s := by
  rw [slope]
  exact div_pos (M.m_pos s) (M.σ_pos s)

lemma one_μ : 1 ≤ 2 * FACT r * M.μ := by
  nlinarith [M.μ_scaled.1, M.ε_bound, fac_le r, M.μ_pos]

lemma σ_le : M.σ s ≤ s.σ :=
  le_of_sq_le_sq (M.square s).2 (M.ok.σ_pos s).le

lemma σ_lower : (1-r.ε)*s.σ ≤ M.σ s := by
  apply le_of_sq_le_sq _ (M.σ_pos s).le
  rw [mul_pow]
  refine le_trans ?_ (M.square s).1
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [r.ε_pos,r.ε_lt]) (sq_nonneg _)

lemma slope_lower : (1-r.ε)*s.Λ ≤ s.T * M.slope s := by
  rw [slope, ← mul_div_assoc]
  apply (le_div_iff₀ (M.σ_pos s)).mpr
  calc
    _ ≤ (1-r.ε)*s.Λ * s.σ := mul_le_mul_of_nonneg_left (M.σ_le s)
      (mul_nonneg r.one_sub_pos.le (M.ok.Λ_pos s).le)
    _ = s.T * ((1-r.ε)*s.m) := by rw [Stage.T]; field_simp [(M.ok.m_pos s).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (M.mean s).1 (M.ok.T_pos s).le

lemma slope_rate : |s.T * M.slope s - s.Λ| ≤ r.slack * s.Λ := by
  have e : 1 ≤ (1+r.slack)*(1-r.ε) := by
    nlinarith [big_slack r,M.ε_bound,r.slack_pos,r.ε_pos]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, slope, ← mul_div_assoc]
    apply (div_le_iff₀ (M.σ_pos s)).mpr
    calc
      _ ≤ s.T*s.m := mul_le_mul_of_nonneg_left (M.mean s).2 (M.ok.T_pos s).le
      _ = s.Λ*s.σ := by rw [Stage.T, div_mul_cancel₀ _ (M.ok.m_pos s).ne']
      _ ≤ (1+r.slack)*(1-r.ε)*(s.Λ*s.σ) :=
        le_mul_of_one_le_left (mul_nonneg (M.ok.Λ_pos s).le (M.ok.σ_pos s).le) e
      _ = (r.slack*s.Λ+s.Λ) * ((1-r.ε)*s.σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.σ_lower s)
        (add_nonneg (mul_nonneg r.slack_pos.le (M.ok.Λ_pos s).le) (M.ok.Λ_pos s).le)
  · have := mul_le_mul_of_nonneg_right
      (show r.ε ≤ r.slack by linarith [big_slack r,r.ε_pos]) (M.ok.Λ_pos s).le
    linarith [M.slope_lower s]

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
