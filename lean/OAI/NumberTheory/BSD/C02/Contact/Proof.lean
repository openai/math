module
public import OAI.NumberTheory.BSD.C02.Contact.Spec
import OAI.NumberTheory.BSD.C02.Contact.Frames
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open BSD.Sep Real Filter Topology

variable {A B D : Slot} {H ε : ℝ} {R : Room}

section Accounts

def rent (h δ : ℝ) : ℝ := 10 * h * (1 - log δ)

def excess (R : Room) (M : Model D) (x : CT A D) : ℝ := M.v x - price R x

def Covers (R : Room) (M : Model D) : Prop := ∀ {B} (x : CT B D), 0 ≤ excess R M x

def stepSize (M : Model D) (x : CT A D) (S : A ≃ A) : ℝ :=
  M.d x (x.reix S (.refl D)) ^ 2

lemma step_nn (M : Model D) (x : CT A D) (S : A ≃ A) : 0 ≤ stepSize M x S :=
  sq_nonneg _

lemma step_window {x : CT A D} {c : ℝ} (h : Window x c)
    (M : Model D) (S : A ≃ A) : stepSize M x S ≤ c^2 :=
  let low : ∀ i j, x.score i + -c ≤ x.score j := fun i j => by cash only [(h i).2,(h j).1]
  M.d_sq_le _ _ c h.nn (CT.le_of_score low) (CT.le_of_score low)

variable {δ : ℝ}

lemma by_ratio (r : Ratio A B δ) {u v w : ℝ}
    (e : size (A+B) * w = size A * u + size B * v) :
    w = (1-δ)*u + δ*v := by
  rw [r.left, r.right] at e
  exact mul_left_cancel₀ (size_pos (A+B)).ne' (e.trans (by ring))

lemma step_sum (r : Ratio A B δ) (M : Model D) (x : CT A D) (y : CT B D)
    (S : A ≃ A) (T : B ≃ B) :
    stepSize M (x.sum y) (Equiv.sumCongr S T) =
      (1-δ) * stepSize M x S + δ * stepSize M y T := by
  rw [stepSize, CT.reix_sum]
  exact by_ratio r (M.d_sum ..)

lemma step_reps (M : Model D) (x : CT A D) (S : A ≃ A) (B : Slot) :
    stepSize M (x.reps B) (Equiv.prodCongr (.refl _) S) = stepSize M x S := by
  rw [stepSize, CT.reix_reps, M.d_reps]
  rfl

lemma price_weighted (R : Room) (r : Ratio A B δ) (x : CT A D) (y : CT B D) :
    price R (x.sum y) ≤ (1-δ) * price R x + δ * (price R y + rent R.h δ) :=
  (price_sum R x y r).trans_eq (by unfold rent; ring)

lemma excess_sum (r : Ratio A B δ) (R : Room) (M : Model D) (x : CT A D) (y : CT B D) :
    (1-δ) * excess R M x + δ * excess R M y ≤ excess R M (x.sum y) + δ * rent R.h δ := by
  unfold excess
  cash only [by_ratio r (M.v_sum x y), price_weighted R r x y]

lemma excess_reps (R : Room) (M : Model D) (x : CT A D) (B : Slot) :
    excess R M (x.reps B) = excess R M x := by
  rw [excess, M.v_reps, price_reps]
  rfl

end Accounts

/-! ## Balanced assembly of the tests -/

abbrev Grid (H ε : ℝ) :=
  Option (Fin 6) × Fin (⌊4*H/ε⌋₊ + 1)

def gate (gates : Fin 6 → Gate D) (i : Grid H ε) :=
  i.1.elim (Gate.swap D) gates

def strike (i : Grid H ε) := (i.2.val : ℝ) * ε

lemma strike_bounds (hH : 0 ≤ H) (he : 0 < ε) (i : Grid H ε) :
    strike i ∈ Set.Icc 0 (4*H) := by
  unfold strike
  refine ⟨by positivity, (le_div_iff₀ he).mp ?_⟩
  exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2.isLt)).trans (Nat.floor_le (by positivity))

lemma nearby (gates : Fin 6 → Gate D) (he : 0 < ε) (g : Gate D)
    (hg : g = Gate.swap D ∨ g ∈ Set.range gates)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4*H) :
    ∃ i : Grid H ε, g = gate gates i ∧ strike i ≤ s ∧ s ≤ strike i + ε := by
  have : ∃ a : Option (Fin 6), g = a.elim (Gate.swap D) gates := by
    rcases hg with rfl | ⟨a,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some a,rfl⟩
  obtain ⟨a,ha⟩ := this
  refine ⟨(a, ⟨⌊s/ε⌋₊, Nat.lt_succ_iff.mpr (Nat.floor_mono (by gcongr))⟩), ha,
    (le_div_iff₀ he).mp (Nat.floor_le (by positivity)), ?_⟩
  change s ≤ (⌊s/ε⌋₊ : ℝ) * ε + ε
  rw [← add_one_mul, ← div_le_iff₀ he]
  exact (Nat.lt_floor_add_one _).le

def balance (x : CT A D) (y : CT B D) :=
  (x.reps B).sum (y.reps A)

/-- We can pass to either child at a factor two after adding a buffer. -/
def debit (R : Room) (M : Model D) (x : CT A D) :=
  excess R M x + 20 * R.h

lemma debit_nonneg {M : Model D} (h : Covers R M) (x : CT A D) : 0 ≤ debit R M x :=
  add_nonneg (h x) (mul_nonneg (by norm_num) R.nn)

lemma debit_balance {M : Model D} (h : Covers R M) (x : CT A D) (y : CT B D) :
    debit R M x ≤ 2 * debit R M (balance x y) ∧
    debit R M y ≤ 2 * debit R M (balance x y) := by
  have r : Ratio (B*A) (A*B) (1/2) :=
    ⟨by rw [size_sum, size_mul, size_mul]; ring⟩
  have e := excess_sum r R M (x.reps B) (y.reps A)
  rw [excess_reps, excess_reps] at e
  have low := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/2)
  unfold rent at e
  unfold debit balance
  constructor <;> cash only [e,h x,h y,R.nn,low]

def mainTest (D : Slot) (m H : ℝ) : CT (D*D) D :=
  test m (Gate.swap D) H

def mainFrame (D : Slot) (m H : ℝ) : Frame (mainTest D m H) :=
  testFrame m (Gate.swap D) H

variable {m : ℝ}

lemma mainWindow (D : Slot) (hH : 0 ≤ H) (hm : 4*H ≤ m) :
    Window (mainTest D m H) (2*m) :=
  window_test _ (by cash) hH (by cash)

lemma gather (gates : Fin 6 → Gate D) (hH : 0 ≤ H) (he : 0 < ε)
    (hm : 4*H ≤ m) (s : Finset (Grid H ε)) :
    ∃ (A : Slot) (x : CT A D), Nonempty (Frame x) ∧ Window x (2*m) ∧
      ∀ (R : Room) (M : Model D), Covers R M → ∀ i ∈ s,
        debit R M (test m (gate gates i) (strike i)) ≤ 2^s.card * debit R M x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,mainTest D m H,⟨mainFrame ..⟩,mainWindow D hH hm, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,x,⟨f⟩,wx,le⟩ := ih
    let y := test m (gate gates i) (strike i)
    have b := strike_bounds hH he i
    have wy : Window y (2*m) :=
      window_test _ (by cash only [hm,hH]) b.1 (by cash only [hm,b.2])
    refine ⟨_,balance x y,⟨(f.reps _).sum ((testFrame ..).reps _)⟩,
      (wx.reps _).sum (wy.reps _),fun R M h j hj => ?_⟩
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
    rcases Finset.mem_insert.mp hj with hji|hj
    · rw [hji]
      exact (debit_balance h x y).2.trans
        (le_mul_of_one_le_left (mul_nonneg (by norm_num) (debit_nonneg h _))
          (one_le_pow₀ (by norm_num)))
    · exact (le R M h j hj).trans
        (mul_le_mul_of_nonneg_left (debit_balance h x y).1 (by positivity))

def factor (H ε : ℝ) : ℝ := 2 ^ Fintype.card (Grid H ε)

lemma factor_ge (H ε : ℝ) : 1 ≤ factor H ε := one_le_pow₀ (by norm_num)

def share (m : ℝ) : ℝ := (m^6)⁻¹

/-- Conditions on the secondary test group. -/
structure Pool (gates : Fin 6 → Gate D) (m H ε : ℝ) where
  L : Slot
  B : Slot
  y : CT B D
  f : Frame y
  flip : ∃ S, f.u.Flip S
  window : Window y (2*m)
  ratio : Ratio (L * (D*D)) B (share m)
  included (R : Room) (M : Model D) (h : Covers R M) (i : Grid H ε) :
    excess R M (test m (gate gates i) (strike i)) ≤ factor H ε * debit R M y

lemma top_ratio (A D K : Slot) (hm : 0 < m) (sz : size K = m^6-1) :
    Ratio ((K*A) * (D*D)) (D*(D*A)) (share m) := by
  constructor
  rw [size_sum]
  simp only [size_mul, sz, share]
  field_simp
  ring

lemma pool_exists (gates : Fin 6 → Gate D) (hH : 0 ≤ H) (he : 0 < ε)
    (n : ℕ) (hn : 1 < n) (hm : 4*H ≤ n) :
    Nonempty (Pool gates n H ε) := by
  obtain ⟨A,x,⟨f⟩,wx,le⟩ := gather gates hH he hm Finset.univ
  have k : 1 < n^6 := one_lt_pow₀ hn (by decide)
  have : NeZero (n^6-1) := ⟨(Nat.sub_pos_of_lt k).ne'⟩
  let K := Slot.of (Fin (n^6-1))
  have sz : size K = (n:ℝ)^6-1 := by
    change (Fintype.card (Fin (n^6-1)) : ℝ) = _
    simp [Nat.cast_sub k.le]
  refine ⟨⟨K*A,_,(x.reps D).reps D,(f.reps D).reps D, ?_, (wx.reps D).reps D,
    top_ratio _ _ _ (by exact_mod_cast Nat.zero_lt_of_lt hn) sz, fun R M h i => ?_⟩⟩
  · exact Comb.flip_repeat (f.reps D).u
  · rw [debit, excess_reps, excess_reps]
    rw [Finset.card_univ] at le
    refine le_trans ?_ (le R M h i (Finset.mem_univ i))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) R.nn)

/-! ## Schedule

`High H` is absolute. `Scale` includes all large-cardinality
conditions for H,ε. No dependence on prices/gates.
-/

def target : ℝ := spark^2 / 8

lemma target_pos : 0 < target := div_pos (pow_pos spark_pos _) (by norm_num)

structure High (H : ℝ) : Prop where
  ge : 2 ≤ H
  decay (s : ℝ) (hs : H - 1 ≤ s) : envelope 1 s ≤ margin^2 / 4 / (s+2)^4

lemma eventually_high : ∀ᶠ H in atTop, High H := by
  have lin : Tendsto (fun s : ℝ => (s+2)/24) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_id).atTop_div_const (by norm_num)
  have lim : Tendsto (fun s : ℝ => envelope 1 s * (s+2)^4) atTop (𝓝 0) := by
    have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp lin).const_mul
      (72*24^4*exp (2/24))
    rw [mul_zero] at t
    refine t.congr fun s => ?_
    rw [Function.comp_apply, envelope, show -s / (24 * 1) = 2/24 + -((s+2)/24) by ring,
      exp_add]
    ring
  obtain ⟨w,hw⟩ := eventually_atTop.mp
    (lim.eventually (ge_mem_nhds (div_pos (pow_pos margin_pos 2) (by norm_num : (0:ℝ)<4))))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (w+1)] with H h hw'
  exact ⟨h,fun s hs => (le_div_iff₀ (pow_pos (by linarith) _)).mpr (hw s (by linarith))⟩

structure Scale (l h m H ε : ℝ) extends High H where
  he : 0 < ε
  small : ε ≤ 1
  pos : 0 < h
  thin : h ≤ margin
  normed : h * √l = 1
  long : 4*H ≤ m
  deep : 10 * √l ≤ m
  cheap : 36*h + factor H ε * (rent h (share m) + 20*h) ≤ ε
  tiny : share m * m * m^4 ≤ margin^2 / 2
  minor : share m * (2*m)^2 ≤ target

lemma share_le {m : ℝ} (hm : 1 ≤ m) : share m ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hm)

lemma rent_mono {m h k : ℝ} (hm : 1 ≤ m) (le : h ≤ k) :
    rent h (share m) ≤ rent k (share m) := by
  have nn : 0 ≤ share m := by unfold share; positivity
  exact mul_le_mul_of_nonneg_right (by gcongr) (by cash only [log_nonpos nn (share_le hm)])

lemma rent_lim :
    Tendsto (fun m => rent (11/m) (share m)) atTop (𝓝 0) := by
  have f : Tendsto (fun m : ℝ => log m / m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have g : Tendsto (fun m : ℝ => 110/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have t := g.add (f.const_mul 660)
  rw [mul_zero, add_zero] at t
  refine t.congr fun m => ?_
  rw [rent, share, log_inv, log_pow]
  push_cast
  ring

lemma eventually_depth (high : High H) (he : 0 < ε) (small : ε ≤ 1) :
    ∀ᶠ m : ℝ in atTop, ∀ l : ℝ, 1 ≤ √l → 10 * √l ≤ m → m ≤ 11 * √l →
      Scale l (√l)⁻¹ m H ε := by
  have hlim : Tendsto (fun m : ℝ => 11/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have tiny : Tendsto (fun m => share m * m * m^4) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold share
    field_simp
  have minor : Tendsto (fun m => share m * (2*m)^2) atTop (𝓝 0) := by
    have t : Tendsto (fun m : ℝ => 4/m^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold share
    field_simp
    ring
  have cheap := (hlim.const_mul 36).add
    ((rent_lim.add (hlim.const_mul 20)).const_mul (factor H ε))
  rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero] at cheap
  have pos := div_pos (pow_pos margin_pos 2) (by norm_num : (0:ℝ) < 2)
  filter_upwards [hlim.eventually (ge_mem_nhds margin_pos), eventually_ge_atTop (4*H),
    cheap.eventually (ge_mem_nhds he), tiny.eventually (ge_mem_nhds pos),
    minor.eventually (ge_mem_nhds target_pos), eventually_ge_atTop 1] with m thin long
      cheap tiny minor hm l hl deep upper
  have le : (√l)⁻¹ ≤ 11/m := by cash only [hm,hl,upper]
  refine ⟨high,he,small,by positivity,le.trans thin,inv_mul_cancel₀ (by positivity),
    long,deep, ?_,tiny,minor⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left le (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (rent_mono hm le)
      (mul_le_mul_of_nonneg_left le (by norm_num)))
      (zero_le_one.trans (factor_ge ..)))).trans cheap

lemma eventually_scale (high : High H) (he : 0 < ε) (small : ε ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∃ (h : ℝ) (n : ℕ), Scale (log d) h n H ε := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_depth high he small)
  have lim : Tendsto (fun d : ℕ => √(log d)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (eventually_ge_atTop b),
    lim.eventually (eventually_ge_atTop 1)] with d bd hd
  change b ≤ √(log d) at bd
  change 1 ≤ √(log d) at hd
  let n := ⌈10 * √(log d)⌉₊
  have le : 10 * √(log d) ≤ n := Nat.le_ceil _
  have lt : (n:ℝ) < 10 * √(log d) + 1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨_,n,hb n (by linarith only [bd,hd,le]) _ hd le (by linarith only [hd,lt])⟩

namespace Scale

variable {l h : ℝ} (s : Scale l h m H ε)

include s

lemma long' : 8 ≤ m := by cash only [s.ge,s.long]

lemma big : 1 < m := by cash only [s.long']

lemma nonneg : 0 ≤ H := by cash only [s.ge]

lemma log_pos : 0 < l := by cash only [s.normed]

lemma width : 2 * h * l ≤ m / 5 := by cash only [s.normed,s.deep]

lemma unit : h^2 * l = 1 := by cash only [s.normed]

lemma le_one : h ≤ 1 := s.thin.trans (min_le_right ..)

lemma rent_nonneg : 0 ≤ rent h (share m) := by
  simpa [rent] using rent_mono s.big.le s.pos.le

lemma rent_le : rent h (share m) ≤ 1 := by
  cash only [s.cheap,s.small,s.pos,s.rent_nonneg,factor_ge H ε]

lemma h_le : h ≤ ε := by
  cash only [s.cheap,s.pos,s.rent_nonneg,factor_ge H ε]

end Scale

namespace Scale

variable (s : Scale (log (size D)) R.h m H ε)
include s

lemma pad_small : padCost R.h m D ≤ 36 * R.h := by
  unfold padCost
  have le : -(m - 2 * R.h * log (size D)) / (12 * R.h) ≤ 0 := by
    cash only [s.width,s.pos,s.big]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) R.nn) (exp_le_one_iff.mpr le)

lemma pad_decay (a : ℝ) (ha : m-2 ≤ a) : padCost R.h a D ≤ margin^2 / 4 / (a+2)^4 := by
  refine le_trans ?_ (s.decay a (by cash only [s.ge,s.long,ha]))
  unfold padCost envelope
  apply mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by norm_num)
  · cash only [s.le_one]
  · cash only [s.width,s.long',s.pos,s.le_one,ha]

lemma main_decay (q : ℝ) (hq : -1 ≤ q) :
    price R ((mainFrame D m H).slide q) ≤ margin^2 / 2 / (q+2)^4 := by
  let g := Gate.swap D
  have u : R.h^2 * log (size g.k) ≤ 1^2 := by rw [one_pow]; exact s.unit.le
  apply (slide_test_le s.pos m g s.nonneg q s.le_one u).trans
  have dec (r : ℝ) (hr : q ≤ r) :
      margin^2 / 4 / (r+2)^4 ≤ margin^2 / 4 / (q+2)^4 := by
    have : 0 < q+2 := by linarith
    gcongr
  exact (add_le_add
    ((s.decay (H+q) (by linarith)).trans (dec _ (le_add_of_nonneg_left s.nonneg)))
    ((s.pad_decay (m+q) (by linarith)).trans (dec _ (by linarith only [s.big])))).trans_eq
      (by ring)

lemma test_small (g : Gate D) (a : ℝ) (ha : 0 ≤ a) :
    price R (test m g a) ≤ envelope (ε + g.err) a + 36 * R.h := by
  have e : 0 ≤ g.err := sqrt_nonneg _
  have u : R.h ^ 2 * log (size g.k) ≤ (ε + g.err)^2 := by
    refine Eq.trans_le ?_ (pow_le_pow_left₀ e (le_add_of_nonneg_left s.he.le) 2)
    change _ = √(log (size g.k) / log (size D)) ^ 2
    rw [sq_sqrt (div_nonneg (log_nonneg_size _) s.log_pos.le),
      eq_div_iff s.log_pos.ne', mul_right_comm, s.unit, one_mul]
  exact (test_le s.pos m g ha (s.h_le.trans (le_add_of_nonneg_right e)) u).trans
    (add_le_add le_rfl s.pad_small)

end Scale

lemma tail_bound (he : 0 < ε) (g : Gate D) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b + ε) :
    envelope (ε+g.err) b + ε ≤ tail 144 ε g a := by
  have hj : ε ≤ ε + g.err := le_add_of_nonneg_right (sqrt_nonneg _)
  have pos := he.trans_le hj
  have le : -b / (24 * (ε+g.err)) ≤ 1/2 + -a / (144 * (ε+g.err)) := by
    cash only [he,hj,ha,hb]
  have e := exp_le_exp.mpr le
  rw [exp_add] at e
  have k : exp (1/2) ≤ 2 := by
    have p := add_one_le_exp (-(1/2))
    rw [exp_neg] at p
    cash only [p]
  unfold envelope tail
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_right k (exp_pos _).le))
      (by positivity)).trans_eq (by ring)) le_rfl

/-! ## Final packet, tail and displacement -/

namespace Pool

variable {gates : Fin 6 → Gate D}
  (p : Pool gates m H ε)

abbrev packet := ((mainTest D m H).reps p.L).sum p.y

def frame : Frame p.packet :=
  ((mainFrame D m H).reps p.L).sum p.f

lemma decay (s : Scale (log (size D)) R.h m H ε) (q : ℝ) (hq : -1 ≤ q) :
    price R (p.frame.slide q) ≤ margin^2 / (q+2)^4 := by
  have pos : 0 < q+2 := by linarith
  rcases le_total (m-2) q with far|near
  · have w : Window p.packet (2*m) := ((mainWindow D s.nonneg s.long).reps p.L).sum p.window
    exact (p.frame.slide_tail s.pos w q).trans ((s.pad_decay q far).trans
      (div_le_div_of_nonneg_right (div_le_self (by positivity) (by norm_num)) (by positivity)))
  · have pool_le : price R (p.f.slide q) + rent R.h (share m) ≤ m := by
      cash only [p.f.slide_le R p.window hq, s.width, s.long', s.rent_le]
    have small : share m * (price R (p.f.slide q) + rent R.h (share m))
        ≤ margin^2 / 2 / (q+2)^4 := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_left pool_le p.ratio.pos.le)
        (pow_le_pow_left₀ pos.le (by linarith) _)
        (by positivity)
        (mul_nonneg p.ratio.pos.le (zero_le_one.trans s.big.le))).trans s.tiny
    rw [frame, Frame.slide_sum, Frame.slide_reps]
    apply (price_weighted R p.ratio ..).trans
    rw [price_reps]
    exact (add_le_add ((mul_le_mul_of_nonneg_left (s.main_decay q hq)
      p.ratio.complement.le).trans (mul_le_of_le_one_left (by positivity)
        (sub_le_self _ p.ratio.pos.le))) small).trans_eq (by ring)

variable (s : Scale (log (size D)) R.h m H ε)
    {M : Model D} (contact : ContactAt M R.p R.t p.packet)

include s contact in
lemma displacement :
    target ≤ stepSize M (mainTest D m H) (Equiv.prodComm D D) := by
  obtain ⟨T,flip⟩ := p.flip
  let S := Equiv.prodComm D D
  let W := Equiv.sumCongr (Equiv.prodCongr (.refl p.L) S) T
  have flip' : p.frame.u.Flip W := ((Comb.flip_std D).reps p.L).sum flip
  have d := p.frame.force flip' contact s.normed s.thin (p.decay s)
  have lower : 2 * target ≤ stepSize M p.packet W :=
    (show 2 * target = (spark/2)^2 by unfold target; ring).trans_le
      (pow_le_pow_left₀ (div_nonneg spark_pos.le (by norm_num)) d _)
  have small := (mul_le_mul_of_nonneg_left (step_window p.window M T)
    p.ratio.pos.le).trans s.minor
  rw [packet, step_sum p.ratio, step_reps] at lower
  have le : (1-share m) * stepSize M (mainTest D m H) S ≤ stepSize M (mainTest D m H) S :=
    mul_le_of_le_one_left (step_nn ..) (sub_le_self _ p.ratio.pos.le)
  cash only [le, small, lower]

include contact

lemma covers : Covers R M :=
  fun x => sub_nonneg.mpr (contact.vol_le x)

lemma low : excess R M p.y ≤ rent R.h (share m) := by
  let x := (mainTest D m H).reps p.L
  have h : excess R M (x.sum p.y) ≤ 0 := sub_nonpos.mpr contact.contact
  apply le_of_mul_le_mul_left _ p.ratio.pos
  calc
    _ ≤ (1-share m) * excess R M x + share m * excess R M p.y :=
      le_add_of_nonneg_left (mul_nonneg p.ratio.complement.le (p.covers contact x))
    _ ≤ _ := (excess_sum p.ratio R M x p.y).trans (add_le_of_nonpos_left h)

include s

lemma grid_bound (i : Grid H ε) :
    M.v (test m (gate gates i) (strike i)) ≤
      envelope (ε+(gate gates i).err) (strike i) + ε := by
  have h := s.test_small (gate gates i) (strike i) (strike_bounds s.nonneg s.he i).1
  have e := (p.included R M (p.covers contact) i).trans
    (mul_le_mul_of_nonneg_left (add_le_add (p.low contact) le_rfl)
      (zero_le_one.trans (factor_ge H ε)))
  unfold excess at e
  cash only [e,h,s.cheap]

lemma verdict : Verdict M (base D m) gates 144 target H ε where
  lower := p.displacement s contact
  upper g hg a ha ha' := by
    rw [M.v_reps]
    have z : 0 ≤ M.v (base D m) := (base_price R D m).trans (contact.vol_le _)
    obtain ⟨i,rfl,hi,hb⟩ := nearby gates s.he g hg a ha ha'
    exact (sub_le_self _ z).trans
      ((M.v_mono (test_mono m _ hi)).trans
        ((p.grid_bound s contact i).trans (tail_bound s.he _ ha hb)))

end Pool

public theorem contact : ContactAPI where
  exists_packet := by
    refine ⟨144,target,by norm_num,target_pos,?_⟩
    filter_upwards [eventually_high] with H high ε he small
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_scale high he small)
    refine ⟨N, fun D hD gates => ?_⟩
    obtain ⟨h,n,s⟩ := hN (Fintype.card D) hD
    obtain ⟨p⟩ := pool_exists gates s.nonneg he n (by exact_mod_cast s.big) s.long
    refine ⟨_,p.packet,base D n,h,s.pos,?_⟩
    rintro M P t rfl hit
    exact p.verdict (R := ⟨P,t⟩) s hit

end OAI.NumberTheory.BSD.C02.Contact
