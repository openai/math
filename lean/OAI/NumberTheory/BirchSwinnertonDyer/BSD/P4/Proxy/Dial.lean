module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge.BridgeMasks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Apply

/-!
# Dial — Setting proxy parameters

We want path covers of modulus m divisible by all requested prime powers.
We take the least multiple above the polynomial threshold for the
patch estimates; log m ≤ D n where D n is large compared with
exp(2 v) but still only exponential in v.
This puts us in the range of our geometry. The resulting estimates
in D n will suffice: rank/fee losses are O(1/D n), and the small weights
used for cheap masks will be polynomially bounded in D n.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Columns Hol _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

def error (q : Query) := (Real.exp (-q.v)) ^ 2 / 4

def toll (R : Realization) (n : ℕ) := slack n * (D n + 1) / R.b

structure Dial (R : Realization) (M : Log.Shape) (H : ℕ) (q : Query) where
  n : ℕ
  m : ℕ+
  k : ℕ
  deep : q.S.depth.width ≤ D n
  dvd : q.m ∣ (m : ℕ)
  bits : 2 * (m : ℕ)^H < 2^k
  little : 4 * slack n / R.b ≤ error q
  loss : 2 * (Fintype.card M * (Fintype.card M * (k * toll R n))) ≤ error q

variable {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}

/-- Choice of a suitable bridge, for one query. -/
structure Ink (R : Realization) (_s : Matrix.Splitting i.matrix j.matrix)
    (M : Log.Shape) (H : ℕ) (q : Query) (col : C.ι) extends Dial R M H q where
  U : Roll B M
  valid : U.Valid n n m H 0
  lam (σ a b) : (U.panel σ).lam a b ∈ lifts j (Pi.single col 1)


open Filter

namespace Dial

open Real

lemma step {n : ℕ} (h : 2 ≤ n) : D (n+1) ≤ D n ^ 16 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  have l : log (n+1) ≤ 2 * log n := by
    simpa using (Real.log_le_log (by positivity) (show (n:ℝ)+1 ≤ n^2 by nlinarith)).trans
      (log_pow _ _).le
  unfold D
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (log_nonneg (by linarith)) l 4).trans (le_of_eq ?_)
  push_cast; ring


lemma crossing {n₀ : ℕ} (h : 2 ≤ n₀) {x : ℝ} (hx : D n₀ ≤ x) :
    ∃ n ≥ n₀, x ≤ D n ∧ D n ≤ x^16 := by
  have h' : ∃ n ≥ n₀, x < D n := ((eventually_ge_atTop n₀).and
    (tendsto_D.eventually (eventually_gt_atTop x))).exists
  obtain ⟨hn, hn'⟩ := Nat.find_spec h'
  refine ⟨_, hn, hn'.le, ?_⟩
  have hlt : n₀ < Nat.find h' := hn.lt_of_ne fun e => (hx.trans_lt hn').ne (congrArg D e)
  have hs := step (n := Nat.find h' - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hs
  exact hs.trans (pow_le_pow_left₀ (D_pos _).le (le_of_not_gt fun g =>
    Nat.find_min h' (by omega) ⟨by omega, g⟩) _)

lemma modulus (L : ℕ) :
    ∀ᶠ n in atTop, ∀ q : Query, 2 * exp q.v ≤ D n →
      ∃ m, window n m ∧ D n ^ L ≤ m.val ∧ q.m ∣ m.val := by
  filter_upwards [dyad_bound 2 L, Hol.pow_le_D (2 * log 2) 2] with n hd hn q h
  have hq : 0 < q.m := Nat.zero_lt_of_lt q.large
  have v : (2 : ℝ) ≤ q.m := by exact_mod_cast q.large
  let k := ⌊D n ^ L / q.m⌋₊ + 1
  have hk : (1 : ℝ) ≤ k := by unfold k; push_cast; simp
  refine ⟨⟨k*q.m, by unfold k; positivity⟩, ⟨?_, ?_⟩, ?_, dvd_mul_left ..⟩
  · change 2 ≤ ((k*q.m : ℕ) : ℝ)
    push_cast; exact v.trans (le_mul_of_one_le_left (by positivity) hk)
  · have hkd : (k : ℝ) ≤ (dyad n).val := by
      have := one_le_pow₀ (one_le_D n) (n := L)
      refine le_trans ?_ hd
      unfold k
      push_cast
      refine (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans ?_
      linarith [div_le_self (show 0 ≤ D n ^ L by positivity) (show (1:ℝ) ≤ q.m by linarith)]
    have hc := Real.log_le_log (by positivity) hkd
    rw [dyad_val] at hc
    change log ((k*q.m : ℕ) : ℝ) ≤ _
    push_cast at hc ⊢
    rw [log_pow,Nat.cast_pow] at hc
    rw [log_mul (by positivity) (by positivity)]
    linarith [q.small]
  · change _ ≤ ((k*q.m : ℕ) : ℝ)
    push_cast
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < q.m)]
    unfold k; push_cast; exact (Nat.lt_floor_add_one _).le

lemma cover_bits {n m} (h : window n m) (H : ℕ) :
    ∃ k : ℕ, 2 * (m : ℕ)^H < 2^k ∧ (k : ℝ) ≤ (2 * H + 4 : ℝ) * D n := by
  have hm : (0:ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have half := log2
  have h₁ := one_le_D n
  let x : ℝ := 2 * H * D n + 3
  refine ⟨⌈x⌉₊, ?_, (Nat.ceil_lt_add_one (by unfold x; positivity)).le.trans ?_⟩
  · suffices 2 * ((m : ℕ) : ℝ)^H < (2:ℝ)^⌈x⌉₊ by exact_mod_cast this
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    refine lt_of_lt_of_le ?_ (mul_le_mul (Nat.le_ceil x) half (by norm_num) (by positivity))
    unfold x
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) H)]
  · unfold x; linarith

variable (R : Realization) (M : Log.Shape) (H : ℕ)

lemma loss_cond (q : Query) {n : ℕ} {C : ℝ}
    (h : 4 * C * exp q.v ^ 2 / R.b ≤ D n) :
    C / D n / R.b ≤ error q := by
  have := R.b_pos
  have := D_pos n
  rw [error, exp_neg]
  field_simp at *
  linarith


lemma loss_cost (n k : ℕ)
    (hk : (k : ℝ) ≤ (2 * H + 4) * D n) :
    2 * (Fintype.card M * (Fintype.card M * (k * toll R n))) ≤
      (4 * (Fintype.card M : ℝ)^2 * (2 * H + 4)) / D n / R.b := by
  have hb := R.b_pos
  have hd := one_le_D n
  unfold toll slack
  have hd' : D n + 1 ≤ 2 * D n := by linarith
  grw [hk, hd']
  exact le_of_eq (by field_simp; ring)

theorem calibrate (K n₀ : ℕ) :
    ∃ c : ℝ, ∃ e : ℕ, ∀ q : Query, ∃ t : Dial R M H q,
      n₀ ≤ t.n ∧ window t.n t.m ∧ D t.n ^ K ≤ t.m.val ∧ D t.n ≤ c * exp q.v ^ e := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (modulus K)
  let n₂ := n₀ + n₁ + 2
  let L := 4 * (Fintype.card M : ℝ)^2 * (2 * H + 4)
  let c := max (max 2 (D n₂)) (max (4 * 4 / R.b) (4 * L / R.b))
  obtain ⟨⟨hc,hd⟩,hb,hl⟩ :
      (2 ≤ c ∧ D n₂ ≤ c) ∧ 4*4/R.b ≤ c ∧ 4*L/R.b ≤ c := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  have c₁ : 1 ≤ c := by linarith

  refine ⟨c^16, 2*16, fun q => ?_⟩
  have hx : 1 ≤ exp q.v := one_le_exp (by linarith [q.one_le])
  have hx' : exp q.v ≤ exp q.v ^ 2 := le_self_pow₀ hx (by decide)
  obtain ⟨n, hone, hn, hn'⟩ := crossing (by omega : 2 ≤ n₂)
    (hd.trans (le_mul_of_one_le_right (by positivity) (hx.trans hx')))
  have hc' : c * exp q.v ≤ D n := (mul_le_mul_of_nonneg_left hx' (by positivity)).trans hn
  obtain ⟨m, hw, deep, hm⟩ := hn₁ n (by omega) q
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hc')
  obtain ⟨k, hbit, hk⟩ := cover_bits hw H
  have loss {G : ℝ} (h : 4*G/R.b ≤ c) : G / D n / R.b ≤ error q :=
    loss_cond R q (by
      rw [mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans hn)
  refine ⟨⟨n, m, k, q.deep.trans ((le_mul_of_one_le_left (by positivity) c₁).trans hc'),
    hm, hbit, ?_, (loss_cost R M H _ _ hk).trans (loss hl)⟩, by change n₀ ≤ n; omega,
    hw, deep, hn'.trans (le_of_eq (by rw [mul_pow,pow_mul]))⟩
  refine le_trans ?_ (loss hb)
  have := R.b_pos
  have := D_pos n
  unfold slack
  rw [← div_eq_mul_inv]
  gcongr
  exact le_self_pow₀ (one_le_D n) (by decide)
end Dial


open Real

lemma Prints.ink {v : B.ι → ℤ} {col : C.ι}
    (h : Prints B (lifts j (Pi.single col 1)) 0 v) (R : Realization)
    (s : Matrix.Splitting i.matrix j.matrix) :
    ∃ M H, ∃ c : ℝ, ∃ e : ℕ, ∀ q : Query, ∃ t : Ink R s M H q col,
      D t.n ≤ c * exp q.v ^ e := by
  obtain ⟨M,H,F,K,hn⟩ := h
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hn
  obtain ⟨c,e,hc⟩ := Dial.calibrate R M H K n₀
  refine ⟨M,H,c,e,fun q => ?_⟩
  obtain ⟨d,h₁,hw,deep,le⟩ := hc q
  obtain ⟨u,hu,hv,-⟩ := h₀ _ h₁ _ le_rfl _ hw deep
  exact ⟨⟨d,u,hu,hv⟩, le⟩

namespace Ink

variable {R : Realization} {s : Matrix.Splitting i.matrix j.matrix} {M : Log.Shape}
  {H : ℕ} {q : Query} {col : C.ι} (t : Ink R s M H q col)

abbrev L := t.U.L
abbrev fee := t.L.fee
abbrev price := t.fee + t.fee + t.fee + t.fee
abbrev T := translate q.S (-t.price)
abbrev Y := q.X - t.price

lemma fee_nonneg : 0 ≤ t.fee := t.L.fee_nonneg


lemma price_nonneg : 0 ≤ t.price :=
  let h := t.fee_nonneg
  add_nonneg (add_nonneg (add_nonneg h h) h) h

lemma fee_triple : t.fee + t.fee + t.fee ≤ t.price := le_add_of_nonneg_right t.fee_nonneg

lemma width : t.price.width ≤ 4 * slack t.n := by
  have h : t.fee.width ≤ slack t.n := t.valid.width
  simp only [price, Pole.width_add]
  linarith

lemma fee_le (x : PlaceOver arch) : t.fee x.lab ≤ 1 :=
  (t.valid.arch _ x.property).trans (slack_le _)

def player : t.L.Player R q.x := ⟨0⟩

abbrev FaceType (σ) := Face (t.U.panel σ) M

/-- Local state for one half of the bridge. -/
def view (σ : Bool) : Local arch (t.FaceType σ) :=
  (t.U.face σ).comap ⟨_, ArchSector.toPlace.symm.continuous⟩

lemma matches_view (σ x) :
    (t.view σ x).Matches t.n t.n t.m H 0 (ArchSector.toPlace.symm x) :=
  t.valid.meets _ _

lemma move : t.T.CanMove t.price q.S := by
  apply canMove_after
  rw [add_neg_cancel]
  exact .refl _

lemma below : t.T.Below t.Y := by
  rw [Y, sub_eq_add_neg]
  exact (canMove_translate _ _).below q.below

lemma depth (x : PlaceOver arch) : t.T.depth x.lab ≤ D t.n := by
  rw [T, translate_depth, q.level]
  simpa using t.deep

lemma le : t.Y ≤ q.X := sub_le_self _ t.price_nonneg

variable [R.World]

abbrev inc : (R.sWire q.x).obj t.Y ⟶ q.W R :=
  (R.sWire q.x).go t.le

abbrev lower : (R.sWire q.x).obj t.Y ⟶ t.T.obj (R.sWire q.x) :=
  t.T.read (R.sWire q.x) t.Y


open SharedCat Preadditive

lemma monic : Sat.Monic (R.sWire q.x) := by
  constructor
  intro a b f
  have : IsSplitMono ((R.sWire q.x).map f) := Lens.go_splitMono (R.binary_sWire _) f.le
  infer_instance

omit [R.World] in
lemma pad : q.X ≤ q.X + t.price := le_add_of_nonneg_right t.price_nonneg

def trims : SplitMono ((R.sWire q.x).go t.pad) :=
  (Lens.go_splitMono (R.binary_sWire _) t.pad).exists_splitMono.some

/-- Apply masks with fee paid on the target, then retract.
Only used to complete the operator away from the lowered source. -/
def press (f : Op (R.sWire q.x)) : q.W R ⟶ q.W R :=
  f.app q.X (q.X + t.price) ≫ t.trims.retraction

lemma press_sum {ι : Type*} [Fintype ι] (f : ι → Op (R.sWire q.x))
    (h : ∀ i, (f i).Admits t.price) (e : ∑ i, f i = 1) :
    ∑ i, t.press (f i) = 𝟙 _ := by
  have := monic (q := q) (R := R)
  unfold press
  rw [← sum_comp, ← Motion.app_sum (by intros; simpa using h _), e, Motion.app_one t.pad]
  exact t.trims.id

lemma inc_press (f : Op (R.sWire q.x)) (h : f.Admits t.price) :
    t.inc ≫ t.press f = f.app t.Y q.X := by
  have := monic (q := q) (R := R)
  have hm : f.Admits (q.X + t.price - q.X) := by simpa using h
  have hn : f.Admits (q.X - t.Y) := by simpa [Y] using h
  unfold inc Functor.go press
  rw [Motion.app_pre_assoc hm, ← Motion.app_post hn (homOfLE t.pad), Category.assoc,
    ←Functor.go, t.trims.id, Category.comp_id]

lemma read_press (f : Op (R.sWire q.x)) (h : f.Admits t.price) :
    t.lower ≫ t.T.transport q.S (fixed arch f) = t.inc ≫ t.press f ≫ q.read R := by
  have := monic (q := q) (R := R)
  let b := f.repr h
  have hw := R.binary_sWire q.x
  have e : fixed arch f = LocallyConstant.const _ b.motion := by simp [b]
  rw [e, Pane.transport_const hw t.move, ← Category.assoc, t.inc_press _ h,
    Motion.app_repr _ h (by simp [Y])]
  exact Sat.read_onPane hw hw b t.move t.below _ q.below.fits

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Ink
