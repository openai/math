module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Conditional sign synthesis (D6): scale selection and descent

See `synthesize` at the end, `Play` for the exact D6 identities, and
`Frost` for the separate tag-polynomial condition.

* Saturate to work with all standard degrees at once: `k` unbounded
  sufficiently slow that both the row and transcript-stamping budgets work
  (since the number of bits in each tag integer has Price zero). Palette N
  has exact price −2p. `Snow` and `winter` collect these parameters.
* A `Bed` lets us present any tablet as a family of finite types; here
  we use actual interval digits to represent the tag tablet.
* `Snow.project`: given liftable coefficients satisfying `Frost`, project
  in bits (at the representative level). Still represents the same function,
  by the projection error estimate in Bits. Likewise if we approximate the
  projection through the table loss (flat now).
* Apply Bus to representatives. In the raw identities use projections as
  test kernels. Thus while we do need to lift the eventual test kernels,
  the manufactured data needn't anticipate which tests will be used.
  `Snow.session` does this descent. The public variable needs only discrete
  representatives, so can even be restricted to an external domain.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs

set_option autoImplicit false
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

open ZoomCalc Ultra Filter
variable [Zoom]

def fee (p : ℝ) (n : ℕ) : ℝ := p * (100 + n) ^ 4

namespace Cooling

variable {x y : Hy ℝ} {p q : ℝ}

def Cost (p : ℝ) (x : Hy ℝ) := x ≲[thin] stepR p

def Large (p : ℝ) (x : Hy ℝ) := stepR p ≲[thin] x

lemma Cost.const (c : ℝ) : Cost 0 c := by
  simp only [Cost, stepR_zero]
  exact .const _

lemma Cost.mono (h : Cost p x) (g : q ≤ p) : Cost q x :=
  Budget.Bound.trans h (stepR_thin_iff.mpr g)

lemma Cost.of_le (h : Cost p y) (g : Ev (0 ≤ x)) (a : Ev (x ≤ y)) : Cost p x :=
  (Budget.Bound.of_le g a).trans h

lemma Cost.eq (h : Cost p y) (e : Ev (x = y)) : Cost p x :=
  (Budget.Bound.of_ev_eq e).trans h

lemma Cost.mul (h : Cost p x) (g : Cost q y) : Cost (p + q) (x * y) := by
  simp only [Cost, stepR_add]
  exact Budget.Bound.mul h g

lemma Cost.pow (h : Cost p x) (n : ℕ) : Cost (n * p) (x ^ n) := by
  induction n with
  | zero => simpa using Cost.const 1
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

lemma Cost.step (p : ℝ) : Cost p (stepR p) := Budget.Bound.rfl
lemma Large.step (p : ℝ) : Large p (stepR p) := Budget.Bound.rfl

lemma Cost.lt (h : Cost p x) (k : Large q y) (g : q < p) (hy : Ev (0 ≤ y)) : Ev (x < y) := by
  by_contra a
  have e : Ev (y ≤ x) := (ev_not.mpr a).mono (fun hn => le_of_not_gt hn)
  exact g.not_ge (stepR_thin_iff.mp (Budget.Bound.trans k (h.of_le hy e)))

lemma Cost.small_pow (hp : ∀ n : ℕ, Cost p (x ^ n)) : Cost 0 x := by
  apply thin_close
  intro q hq
  obtain ⟨n, hn⟩ := exists_nat_gt ((-p) / (-q))
  have lt : (n : ℝ) * q < p := by
    have : -p < (n : ℝ) * (-q) := (div_lt_iff₀ (by linarith : 0 < -q)).mp hn
    linarith
  have a := thin_lt (hp n) lt
  apply Budget.Bound.of_abs_le
  filter_upwards [a] with i h
  have pow (m : ℕ) : stepR (m * q) = (stepR q) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, stepR_add, ih, pow_succ]
  rw [abs_pow, pow] at h
  by_contra! k
  exact h.not_ge (pow_le_pow_left₀ (stepR_pos q).le ((le_abs_self _).trans k.le) n)

lemma Cost.pow_zero (h : Cost 0 x) (n : ℕ) : Cost 0 (x ^ n) := by simpa using h.pow n

lemma choose_N (hp : 0 < p) :
    ∃ N : Hy ℕ, Cost (-2 * p) (↑N) ∧
      Ev (stepR (-2 * p) ≤ N) ∧ Ev (∃ n : ℕ, N = 2 ^ n) := by
  let q := -2 * p
  have h := (Cost.const 1).lt (Large.step q) (by unfold q; linarith)
    (.of_forall fun {_} => (stepR_pos _).le)
  have hex : Ev (∃ n : ℕ, (2 : ℝ) ^ n ≤ stepR q ∧ stepR q < 2 ^ (n + 1)) := by
    filter_upwards [h] with i hi using exists_nat_pow_near hi.le (by norm_num)
  obtain ⟨k, hk⟩ := ev_exists.mp hex
  refine ⟨2 ^ (k + 1), ?_, ?_, ?_⟩
  · have hq : Cost q (stepR q * 2) := by simpa using (Cost.step q).mul (Cost.const 2)
    apply hq.of_le (.of_forall (by intro; positivity))
    filter_upwards [hk.left] with i hi
    push_cast
    rw [pow_succ]
    gcongr
  · filter_upwards [hk.right] with i hi
    push_cast
    exact hi.le
  · exact .of_forall (by intro; exact ⟨_, rfl⟩)

variable {N : Hy ℕ}

lemma large_N (e : Ev (stepR (-2 * p) ≤ N)) : Large (-2 * p) (↑N) :=
  Budget.Bound.of_le (.of_forall (by intro; exact (stepR_pos _).le)) e

lemma error (hp : 0 < p) (h : Cost (-2 * p) (↑N))
    (e : Ev (stepR (-2 * p) ≤ N)) {k : Hy ℕ} (hk : Near atTop k) (q : ℝ) :
    Cost q (Raw.loss N k) := by
  have r : Cost (2 * p) (8 / (N : ℝ)) := by
    have a : Cost (2 * p) (8 * stepR (2 * p)) := by
      simpa using (Cost.const 8).mul (Cost.step (2 * p))
    apply a.of_le (.of_forall (by intro; positivity))
    filter_upwards [e] with i hi
    rw [div_eq_mul_inv, show stepR (2 * p) = (stepR (-2 * p))⁻¹ by rw [← stepR_neg]; ring_nf]
    gcongr
    exact stepR_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt ((q + 4 * p) / (2 * p))
  have lt := r.lt (Large.step 0) (by linarith) (.of_forall (by intro; simp))
  have b : Cost (n * (2 * p)) ((8 / (N : ℝ)) ^ k) := by
    apply (r.pow n).of_le (.of_forall (by intro; positivity))
    filter_upwards [near_atTop.mp hk n, lt] with i hi hlo
    rw [stepR_zero] at hlo
    exact pow_le_pow_of_le_one (by positivity) hlo.le hi
  apply (h.mul ((Cost.const 2).mul (h.mul b))).mono
  have := (div_lt_iff₀ (by positivity : 0 < 2 * p)).mp hn
  linarith

variable {I T E L : Type} [Fintype I] [Fintype T] [Finite E]
  {P : I → T → Prop} {part : L → I} {hit : E → I → L}

omit [Zoom] in
lemma fees (n : ℕ) (hp : 0 < p) : -fee p n < (Raw.wires n : ℝ) * (-2 * p) := by
  rw [← sub_pos]
  unfold fee Raw.wires
  push_cast
  ring_nf
  positivity

omit [Zoom] [Fintype T] in
lemma addr_ev (g : Geometry P part hit) (hN : Near atTop N) :
    Ev (Injective (fun e => (g.addr e : ZMod N))) := by
  change Ev (∀ i j : E, (g.addr i : ZMod N) = g.addr j → i = j)
  change ∀ᶠ _ : UIdx in uf, ∀ i j : E, (g.addr i : ZMod N) = g.addr j → i = j
  simp only [eventually_all]
  intro i j
  filter_upwards [near_atTop.mp hN ((g.addr i - g.addr j).natAbs + 1)] with u hu
  intro h
  have hz : ((g.addr i - g.addr j : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, h, sub_self]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have e : N ∣ (g.addr i - g.addr j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
  apply g.injective
  by_contra h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr h)) e
  omega

lemma logCost (m : Hy ℕ) (h : Near atTop m) (c : Cost p (2 ^ m)) : Cost 0 ((m : ℝ) + 3) := by
  suffices a : Cost 0 (↑m) from Budget.Bound.add a (Cost.const _)
  apply Cost.small_pow (p := p)
  intro n
  apply c.of_le (.of_forall (by intro; positivity))
  have t := tendsto_pow_const_div_const_pow_of_one_lt n (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.ev (t.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with i hi
  exact ((div_lt_one (by positivity : 0 < (2 : ℝ) ^ m)).mp hi).le

lemma bits {x : Hy ℤ} (lo : Large q (↑x)) (hi : Cost p (↑x)) (hq : q < 0)
    (hx : ∀ [UIdx], 0 < x)
    (m : Hy ℕ) (hm : ∀ [UIdx], (2 : ℤ) ^ m ≤ x ∧ x < 2 ^ m * 2) :
    Large q (2 ^ m) ∧ Cost p (2 ^ m) ∧ Cost 0 ((m : ℝ) + 3) := by
  have a : Cost p (2 ^ m) := hi.of_le (.of_forall (by intro; positivity))
    (.of_forall (by intro; exact_mod_cast hm.1))
  have b : Large q (2 ^ m) := by
    refine Budget.Bound.trans lo ((Budget.Bound.of_le (x := ↑x) (y := 2 ^ m * 2) ?_ ?_).trans ?_)
    · exact .of_forall (by intro; exact_mod_cast hx.le)
    · exact .of_forall (by intro; exact_mod_cast hm.2.le)
    · exact Budget.Bound.rfl.mul_right (.const 2)
  refine ⟨b, a, logCost _ (near_atTop.mpr ?_) a⟩
  intro n
  filter_upwards [(Cost.const (2 ^ n)).lt b hq (.of_forall (by intro; positivity))] with i h
  exact ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h).le

lemma capacity (g : Geometry P part hit)
    (hp : 0 < p) (h : Cost (-2 * p) (↑N)) (lo : Large (-2 * p) (↑N))
    (eq : Ev (∃ r : ℕ, N = 2 ^ r))
    (m : Hy ℕ) (cm : Cost 0 ((m : ℝ) + 3)) (lm : Large (-fee p (Fintype.card I)) (2 ^ m))
    (k : ℕ) :
    Ev (Raw.Capacity g m k N) := by
  have nn : Ev (0 ≤ (N : ℝ)) := .of_forall (by intro; positivity)
  have nq : -2 * p < 0 := by linarith
  have hN : Near atTop N := near_atTop.mpr fun n =>
    ((Cost.const n).lt lo nq nn).mono (by intro _ hi; exact_mod_cast hi.le)
  have rows := ((cm.pow_zero k).pow_zero (Fintype.card T)).lt lo nq nn
  let K := Fintype.card I * k + k
  have room := (((h.pow (Raw.wires (Fintype.card I))).mul (cm.pow_zero K)).mul
    (cm.pow_zero K)).lt lm (by simpa using fees _ hp) (.of_forall (by intro; positivity))
  filter_upwards [eq, addr_ev g hN, near_atTop.mp hN (2 * 4 ^ k), rows, room, near_atTop.mp hN 4]
    with i eq add budget rows room four
  refine ⟨eq, ?_, add, budget, by exact_mod_cast rows.le, ?_⟩
  · obtain ⟨r, e⟩ := eq
    rw [e] at four ⊢
    change 2 ^ 2 ∣ 2 ^ r
    exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp four)
  · dsimp only
    exact_mod_cast room

end Cooling

section

variable {A R : Type} [Reps A R]

/-- An alternative presentation of an inhabited table by a family of finite types. -/
structure Bed (A : Type) {R : Type} [Reps A R] where
  ty : Hy Type
  [ne : ∀ [UIdx], Nonempty ty]
  [fin : ∀ [UIdx], Fintype ty]
  val : ∀ [UIdx], ty → R
  inj : ∀ [UIdx], Injective val
  sound : ∀ x : Family ty, ∃ a : A, Reads a (val x)
  range : ∀ (a : A) (y : Hy R), Reads a y → Ev (y ∈ Set.range val)

attribute [instance] Bed.ne Bed.fin

namespace Bed

variable (b : Bed A)
section
omit [Zoom]

abbrev Run := Family b.ty

abbrev Read (a : A) (x : b.Run) := Reads a (b.val x)

def grab [UIdx] : R → b.ty := invFun b.val

lemma grab_val [UIdx] (x : b.ty) : b.grab (b.val x) = x :=
  leftInverse_invFun b.inj x

lemma read_grab {a : A} {y : Hy R} (h : Reads a y) : b.Read a (b.grab y) :=
  h.congr ((b.range a y h).mono (by
    intro i hi
    obtain ⟨z, e⟩ := hi
    change y = b.val (b.grab y)
    rw [← e, grab_val]))

lemma start (a : A) : b.Read a (b.grab (rep a)) := b.read_grab (.rep a)

lemma ev_eq [DiscreteZ A] {a a' : A} {x y : b.Run} (hx : b.Read a x) (hy : b.Read a' y) :
    a = a' ↔ Ev (x = y) :=
  (hx.eq_iff hy).trans ⟨fun h => h.mono (by intro _ h; exact b.inj h),
    fun h => h.mono (by intro; exact congrArg _)⟩

@[instance_reducible] def pi (I : Type) [Fintype I] [DecidableEq I] : Bed (I → A) where
  ty := I → b.ty
  val x := b.val ∘ x
  inj := by intro _ x y h; exact funext fun i => b.inj (congrFun h i)
  sound x := by
    choose a ha using fun i => b.sound (x i)
    exact ⟨a, reads_pi_iff.mpr ha⟩
  range a y h := by
    have e : Ev (∀ i, y i ∈ Set.range b.val) :=
      eventually_all.mpr (fun i => b.range _ _ (h.apply i))
    exact e.mono (by
      intro _ h
      choose x hx using h
      exact ⟨x, funext hx⟩)

def ofTable (s : Hy (Finset R)) (ne : ∀ [UIdx], s.Nonempty) (h : Tabulates A s) : Bed A where
  ty := ↥s
  ne := by intro; exact ne.to_subtype
  val := Subtype.val
  inj := by intro; exact Subtype.val_injective
  sound x := h.sound (.of_forall (by intro; exact x.property))
  range a y hy := (h.complete hy).mono (by intro _ h; exact ⟨⟨_, h⟩, rfl⟩)

end

variable [Tabular A]

lemma inhabited [Nonempty A] : Nonempty (Bed A) := by
  let a : A := Classical.ofNonempty
  let s : Hy (Finset R) := insert (rep a) (tableZ A)
  have e : Ev (s = tableZ A) := by
    filter_upwards [(Reads.rep a).mem_tableZ] with i hi using insert_eq_of_mem hi
  refine ⟨ofTable s (by intro; exact insert_nonempty ..) ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    apply (tabulates A).sound
    filter_upwards [e, hx] with _ h hx
    rwa [← h]
  · intro x y h
    exact h.mem_tableZ.mono (by intro _ h; exact mem_insert_of_mem h)
  · exact (tabulates A).moderate.congr (by filter_upwards [e] with _ h; rw [h])

lemma table : Ev (univ.image b.val = tableZ A) := by
  have h : Ev (∀ x, b.val x ∈ tableZ A) := ev_forall'.mpr fun x =>
    (b.sound x).choose_spec.mem_tableZ
  have r : Ev (∀ y ∈ tableZ A, y ∈ Set.range b.val) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      let z := (tabulates A).sound hy; b.range _ y z.choose_spec
  filter_upwards [h, r] with i h r
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨x, rfl⟩; exact h x, r y⟩

lemma card : Reads (tabCard A) (↑(Fintype.card b.ty)) := by
  apply (reads_tabCard A).congr
  filter_upwards [b.table] with i hi
  rw [← hi, card_image_of_injective _ b.inj, card_univ]

lemma integral [GenericTheory] {f : A → KC} (g : Family (b.ty → ℂ))
    (h : ∀ a (x : b.Run), b.Read a x → Reads (f a) (g x)) :
    Reads (∫ᶻ a, f a ∂tabZ A) (∑ x, g x) := by
  have hm : Models f (fun y => g (b.grab y)) :=
    fun a _ _ hy => h _ _ (b.read_grab hy)
  apply hm.reads_tabInt.congr
  filter_upwards [b.table] with i hi
  rw [← hi, sum_image b.inj.injOn]
  simp only [grab_val]

end Bed
end

open Cooling
open scoped ZoomCalc.Tablet

variable {I T E L : Type} [Fintype I] [Fintype T]
  {P : I → T → Prop} {part : L → I} {hit : E → I → L}

structure Snow (g : Geometry P part hit) (p : ℝ) (b : J.Zed) [Zero b.set] where
  d : Bed b.set
  [z : ∀ [UIdx], Zero d.ty]
  zero : d.Read 0 0
  m : Hy ℕ
  code : Family (Raw.Code m d.ty)
  good : ∀ [UIdx], ∃ w : Raw.Index m → ℂ, ∀ x,
    (d.val (code.dec x) : ℂ) = ∑ i, w i * (1 - Raw.wh (Raw.spike i) x)
  cost : ∃ q, Cost q (2 ^ m)
  N : Hy ℕ
  k : Hy ℕ
  pos : 0 < p
  hi : Cost (-2 * p) (↑N)
  lo : Large (-2 * p) (↑N)
  slow : Near atTop k
  cap : Ev (Raw.Capacity g m k N)
  error : ∀ q, Cost q (Raw.loss N k)

attribute [instance] Snow.z

lemma winter [Finite E] (g : Geometry P part hit) {p : ℝ} (hp : 0 < p)
    {b : J.Zed} [Zero b.set] (h0 : ((0 : b.set) : J.Zed) = 0)
    (hb : Low (-fee p (Fintype.card I)) b.val) :
    Nonempty (Snow g p b) := by
  have hni : 0 ≤ b := by
    have h := J.Zed.mem_set.mp (0 : b.set).property
    rwa [h0, abs_zero] at h
  have hpos : 0 < b := lt_of_le_of_ne hni (by rintro rfl; exact hb.ne_zero rfl)
  let x : Hy ℤ := max 1 (rep b)
  have hx : ∀ [UIdx], 0 < x := by intro; exact zero_lt_one.trans_le (le_max_left ..)
  have hr : Reads b x := by
    apply (Reads.rep b).congr
    filter_upwards [(J.Zed.lt_iff .zero (.rep b)).mp hpos] with i hi
    exact (max_eq_right (by omega : 1 ≤ rep b)).symm
  have hr' := J.Zed.reads.mp hr
  obtain ⟨q, hq⟩ := exists_price b.val
  have neg : -fee p (Fintype.card I) < 0 := neg_lt_zero.mpr (by unfold fee; positivity)
  have hm : ∀ [UIdx], ∃ m : ℕ, (2 : ℤ) ^ m ≤ x ∧ x < 2 ^ m * 2 := by
    intro
    simp_rw [← pow_succ]
    exact exists_nat_pow_near (by have := hx; omega) (by decide)
  let m : Hy ℕ := hm.choose
  obtain ⟨lm, cm, log⟩ := bits (x := @x) ((hr'.low_iff).mp hb) ((hr'.price_iff).mp hq)
    neg hx m (by intro; exact hm.choose_spec)
  have hi : ∀ [UIdx], (0 : ℤ) ∈ Icc (-x) x := by
    intro
    simp [hx.le]
  let d := Bed.ofTable _ (by intro; exact ⟨0, hi⟩) (J.Zed.tabulates_set hr)
  let z : ∀ [UIdx], Zero d.ty := by intro; exact ⟨⟨0, hi⟩⟩
  have hc : ∀ [UIdx], ∃ (c : Raw.Code m d.ty) (w : Raw.Index m → ℂ), ∀ y,
      (d.val (c.dec y) : ℂ) = ∑ i, w i * (1 - Raw.wh (Raw.spike i) y) := by
    intro
    refine Raw.mkCode d.val x d.inj rfl ?_ hm.choose_spec.1 hm.choose_spec.2
    ext n
    exact ⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact mem_Icc.mp h, fun h => ⟨⟨n, mem_Icc.mpr h⟩, rfl⟩⟩
  obtain ⟨N, h, e, eq⟩ := choose_N hp
  have lo := large_N e
  obtain ⟨k, hk, cap⟩ := overspill (fun k => Raw.Capacity g m k N)
    (capacity g hp h lo eq m log lm)
  have zero : d.Read 0 0 := by
    change Reads ((0 : b.set) : J.Zed) 0
    rw [h0]
    exact .zero
  exact ⟨⟨d, zero, m, hc.choose, by intro; exact hc.choose_spec, ⟨_, cm⟩,
    N, k, hp, h, lo, hk, cap, error hp h e hk⟩⟩

/-- Polynomial approximation (through arbitrary price) separately in each tag. -/
def Frost {T : Type} [DecidableEq T] {b : J.Zed} (f : (T → b.set) → KC) : Prop :=
  ∀ (t : T) (d : T → b.set) (q : ℝ), ∃ (n : ℕ) (c : ℕ → KC), ∀ x : b.set,
    Price q (f (update d t x) - ∑ i ∈ range n, c i * (x.val.val : KC) ^ i)

namespace Cooling
variable {p : ℝ} {x : Hy ℝ} {z : KC} {u v : Hy ℂ}

lemma cost (h : Reads z u) (hz : Price p z) : Cost p ‖u‖ :=
  h.norm.price_iff.mp hz.norm

lemma Cost.result (h : Cost p x) : ∃ a : K, Reads a x ∧ Price p a := by
  obtain ⟨a, r⟩ := ((moderate_stepR p).of_bound (Budget.Bound.mono h thin_le_wide)).exists_value
  exact ⟨a, r, r.price_iff.mpr h⟩

lemma Cost.resultC (h : Cost p ‖u‖) : ∃ z : KC, Reads z u ∧ Price p z := by
  have re : Cost p u.re := Budget.Bound.trans
    (Budget.Bound.of_abs_le (.of_forall (by
      intro; rw [abs_norm]; exact Complex.abs_re_le_norm _))) h
  have im : Cost p u.im := Budget.Bound.trans
    (Budget.Bound.of_abs_le (.of_forall (by
      intro; rw [abs_norm]; exact Complex.abs_im_le_norm _))) h
  obtain ⟨a, h, g⟩ := re.result
  obtain ⟨b, r, s⟩ := im.result
  exact ⟨_, h.mk r, g.mk s⟩

lemma warm (r : Reads z u) (h : ∀ q, Cost q ‖v - u‖) : Reads z v := by
  obtain ⟨e, g, _⟩ := (h 0).resultC
  have he : e = 0 := zero_of_price (fun q => price_norm_iff.mp (g.norm.price_iff.mpr (h q)))
  simpa only [he, zero_add, sub_add_cancel] using g.add r
end Cooling

namespace Snow

variable [DecidableEq T] {g : Geometry P part hit} {p : ℝ} {b : J.Zed} [Zero b.set]
  (s : Snow g p b)

/-- Presentation of all tags together. -/
abbrev tags := s.d.pi T

lemma tags_iff {d : T → b.set} {x : Family (T → s.d.ty)} :
    s.tags.Read d x ↔ ∀ t, s.d.Read (d t) (x t) := reads_pi_iff

lemma tags_zero : s.tags.Read 0 (fun _ => 0) :=
  s.tags_iff.mpr fun _ => s.zero

lemma replace {d : T → b.set} {a : b.set} {x : Family (T → s.d.ty)} {y : s.d.Run}
    (h : s.tags.Read d x) (k : s.d.Read a y) (t : T) :
    s.tags.Read (update d t a) (update x t y) := by
  apply s.tags_iff.mpr
  intro u
  by_cases g : u = t
  · subst u; simpa only [update_self]
  simpa only [update_of_ne g] using s.tags_iff.mp h u

def coord [UIdx] (a : s.d.ty) : ℂ := s.d.val a

omit [DecidableEq T] in
lemma read_coord {a : b.set} {x : s.d.Run} (h : s.d.Read a x) :
    Reads (a.val.val : KC) (s.coord x) := by
  simpa only [coord, Complex.ofReal_intCast] using (J.Zed.reads.mp h.val).ofK

variable {f : (T → b.set) → KC} {u : Family ((T → s.d.ty) → ℂ)}

def Sync (f : (T → b.set) → KC) (u : Family ((T → s.d.ty) → ℂ)) :=
  ∀ (d : T → b.set) (x : Family (T → s.d.ty)), s.tags.Read d x → Reads (f d) (u x)

lemma slices (h : s.Sync f u) (hf : Frost f) (q : ℝ) :
    Ev (∀ t x, Raw.Code.sliceOK s.coord s.k (stepR q)
      (fun y => u (update x t y))) := by
  refine eventually_all.mpr fun t => ev_forall'.mpr fun x => ?_
  obtain ⟨d, r⟩ := s.tags.sound x
  obtain ⟨n, c, hc⟩ := hf t d (q + 1)
  let v : Hy (ℕ → ℂ) := fun i => rep (c i)
  have e : Ev (∀ y, ‖u (update x t y) - ∑ i ∈ range n, v i * s.coord y ^ i‖ ≤ stepR q) := by
    refine ev_forall'.mpr fun y => ?_
    obtain ⟨a, w⟩ := s.d.sound y
    have hy := s.read_coord w
    have rd : Reads (∑ i ∈ range n, c i * (a.val.val : KC) ^ i)
        (∑ i ∈ range n, v i * s.coord y ^ i) :=
      Reads.sum (g := fun i => v i * s.coord y ^ i) (fun i _ => (Reads.rep _).mul (hy.pow i))
    have sub := Cooling.cost ((h _ _ (s.replace r w t)).sub rd) (hc a)
    exact (sub.lt (Large.step q) (by linarith)
      (.of_forall (by intro; exact (stepR_pos _).le))).mono (by intro _ e; exact e.le)
  filter_upwards [e, near_atTop.mp s.slow n] with i e le
  exact ⟨n, v, le, e⟩

lemma project (h : s.Sync f u) (hf : Frost f) :
    s.Sync f (s.code.proj s.k u) := by
  intro d x r
  apply warm (h d x r)
  intro q
  obtain ⟨a, c⟩ := s.cost
  have c' : Cost a (2 ^ (s.m + 2)) := by
    simpa only [pow_add, add_zero] using c.mul (Cost.const (2 ^ 2))
  let b := q - Fintype.card T * a
  have c'' := (c'.pow (Fintype.card T)).mul (Cost.step b)
  rw [show Fintype.card T * a + b = q by unfold b; ring] at c''
  refine c''.of_le (.of_forall (by intro; positivity)) ?_
  filter_upwards [s.slices h hf b] with i hi
  obtain ⟨w, hw⟩ := s.good
  exact s.code.proj_err s.coord w hw (stepR_pos b).le hi x

lemma close (h : s.Sync f u) (hf : Frost f) {v : Family ((T → s.d.ty) → ℂ)}
    (he : Ev (∀ x, ‖v x - s.code.proj s.k u x‖ ≤ Raw.loss s.N s.k)) :
    s.Sync f v :=
  fun d x r => warm (s.project h hf d x r) (fun q => (s.error q).of_le
    (.of_forall (by intro; positivity)) (he.all x))

lemma small (h : s.Sync f u) (hf : ∀ d, Price (-p) (f d)) :
    Ev (∀ x, ‖u x‖ ≤ s.N) := by
  refine ev_forall'.mpr fun x => ?_
  obtain ⟨d, r⟩ := s.tags.sound x
  exact ((Cooling.cost (h d x r) (hf d)).lt s.lo (by linarith [s.pos])
    (.of_forall (by intro; positivity))).mono (by intro _ h; exact h.le)

lemma descend (hs : Ev (∀ x, ‖u x‖ ≤ 2 * (s.N : ℝ) ^ Raw.wires (Fintype.card I))) :
    ∃ f, s.Sync f u ∧ ∀ d, Price (-fee p (Fintype.card I)) (f d) := by
  have per (d : T → b.set) :
      ∃ z : KC, Reads z (u (s.tags.grab (rep d))) ∧ Price (-fee p (Fintype.card I)) z := by
    apply Cost.resultC
    refine (((Cost.const 2).mul (s.hi.pow (Raw.wires (Fintype.card I)))).mono
      (by simpa using (fees (Fintype.card I) s.pos).le)).of_le
      (.of_forall (by intro; positivity)) (hs.all _)
  choose f r c using per
  refine ⟨f, ?_, c⟩
  intro d x hx
  have e := (s.tags.ev_eq (s.tags.start d) hx).mp rfl
  apply (r d).congr
  filter_upwards [e] with _ he using congrArg u he

lemma agree {d w : T → b.set} {x y : Family (T → s.d.ty)}
    (Q : T → Prop) (hx : s.tags.Read d x) (hy : s.tags.Read w y) :
    Agree Q d w ↔ Ev (Agree Q x y) := by
  have h (t : T) := s.d.ev_eq (s.tags_iff.mp hx t) (s.tags_iff.mp hy t)
  constructor
  · intro r
    refine eventually_all.mpr fun t => ev_imp.mpr fun g => (h t).mp (r t (ev_const.mp g))
  · intro r t q
    exact (h t).mpr (r.mono (by intro _ hi; exact hi t q))

lemma visible {d : T → b.set} {x : Family (T → s.d.ty)}
    (Q : T → Prop) (hx : s.tags.Read d x) :
    Visible Q d ↔ Ev (Visible Q x) := s.agree (fun t => ¬Q t) hx s.tags_zero

end Snow

def test (p : Prop) : KC := if p then 1 else 0

lemma readTest {p : Prop} {q : Hy Prop} (h : p ↔ Ev q) : Reads (test p) (Raw.ind q) := by
  unfold test
  split
  · apply Reads.one.congr
    exact (h.mp ‹_›).mono (by intro _ hi; exact (Raw.yes hi).symm)
  · apply Reads.zero.congr
    exact (ev_not.mpr (h.not.mp ‹_›)).mono (by intro _ hi; exact (Raw.no hi).symm)

lemma readProd {ι : Type} {f : ι → KC} (g : Hy (ι → ℂ)) (h : ∀ i, Reads (f i) (g i))
    (s : Finset ι) :
    Reads (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Reads.one (A := KC)
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

variable [DecidableEq I] [DecidableEq T]
  {A R : Type} [Reps A R] [Tabular A]

/-- Kernels are jointly liftable with angle-free tag dependence in each variable.
The order here is profiles first, tags second. -/
def Smooth {A R T : Type} [Reps A R] [DecidableEq T] {b : J.Zed}
    (f : A → (T → b.set) → KC) : Prop :=
  Lifts (uncurry f) ∧ ∀ a, Frost (f a)

/-- Synthesis laws of D6 at one public assignment, with profiles summed. -/
structure Play (P : I → T → Prop) (part : L → I) (hit : E → I → L)
    (p : ℝ) (b : J.Zed) [Zero b.set] (W : E → (I → A) → (T → b.set) → KC) where
  a : L → (T → b.set) → KC
  exit : L → (T → b.set) → KC
  σ : (T → b.set) → I → A
  a_price : ∀ l d, Price (-fee p (Fintype.card I)) (a l d)
  exit_price : ∀ l d, Price (-fee p (Fintype.card I)) (exit l d)
  a_dep : ∀ l d y, Agree (P (part l)) d y → a l d = a l y
  exit_dep : ∀ l d y, Agree (P (part l)) d y → exit l d = exit l y
  σ_dep : ∀ i d y, Agree (P i) d y → σ d i = σ y i
  full (e) (f : (I → A) → (T → b.set) → KC) (hf : Smooth f) :
    ∫ᶻ d, (∏ i, a (hit e i) d) * f (σ d) d ∂tabZ _ =
    ∫ᶻ j, W e j 0 * f j 0 ∂tabZ _
  missing (e i y) (hy : Visible (P i) y)
      (f : (I → A) → (T → b.set) → KC) (hf : Smooth f) :
    ∫ᶻ d, test (Agree (P i) d y) *
        ((∏ i' ∈ univ.erase i, a (hit e i') d) * f (σ d) d) ∂tabZ _ =
    exit (hit e i) y *
      (∫ᶻ j, test (j i = σ y i) * (W e j y * f j y) ∂tabZ _)
  trace (l) (f : A → (T → b.set) → KC) (hf : Smooth f) :
    ∫ᶻ d, test (Visible (P (part l)) d) *
        (a l d * exit l d * f (σ d (part l)) d) ∂tabZ _ =
    ∫ᶻ j, f j 0 ∂tabZ _

namespace Snow
variable {g : Geometry P part hit} {p : ℝ} {b : J.Zed} [Zero b.set]
  (s : Snow g p b) (B : Bed A)

omit [DecidableEq I] [Tabular A] in
lemma kernel {f : A → (T → b.set) → KC} (hf : Smooth f) :
    ∃ u : Family (B.ty → (T → s.d.ty) → ℂ),
      (∀ [UIdx] j, Raw.Low s.code s.k (u j)) ∧
      (∀ (j : A) (z : B.Run), B.Read j z → s.Sync (f j) (u z)) := by
  obtain ⟨v, h⟩ := hf.1
  refine ⟨fun z => s.code.proj s.k (fun x => v (B.val z, s.tags.val x)),
    by intro _ z; exact Raw.low_proj _ _ _, ?_⟩
  intro j z r
  apply s.project _ (hf.2 j)
  intro d x hx
  exact h.reads_univ (r.pair hx)

omit [DecidableEq I] [Tabular A] in
lemma chooseIds (u : Family ((T → s.d.ty) → I → B.ty)) :
    ∃ σ : (T → b.set) → I → A, ∀ (d : T → b.set) (x : s.tags.Run),
      s.tags.Read d x → ∀ i, B.Read (σ d i) (u x i) := by
  choose σ h using fun (d : T → b.set) i => B.sound (u (s.tags.grab (rep d)) i)
  refine ⟨σ, fun d x hx i => (h d i).congr ?_⟩
  filter_upwards [(s.tags.ev_eq (s.tags.start d) hx).mp rfl] with _ he
  rw [he]

variable [GenericTheory]

lemma session (W : E → (I → A) → (T → b.set) → KC)
    (u : Family (E → (I → B.ty) → (T → s.d.ty) → ℂ))
    (wu : ∀ e j (z : Family (I → B.ty)), (B.pi I).Read j z → s.Sync (W e j) (u e z))
    (fr : ∀ e j, Frost (W e j))
    (r : Family (Raw.Attempt I T E L B.ty s.d.ty))
    (hr : Ev (Raw.Solves P part hit s.code s.k s.N u r)) :
    ∃ v : Play P part hit p b W,
      (∀ l, s.Sync (v.a l) (r.a l)) ∧
      (∀ l, s.Sync (v.exit l) (r.b l)) ∧
      (∀ (d : T → b.set) (x : s.tags.Run), s.tags.Read d x → ∀ i, B.Read (v.σ d i) (r.σ x i)) := by
  have w (e j) (z : Family (I → B.ty)) (rz : (B.pi I).Read j z) :
      s.Sync (W e j) (r.w e z) :=
    s.close (wu e j z rz) (fr e j) (hr.mono (by intro _ h; exact h.approx e z))
  choose a ha ca using fun (l : L) =>
    s.descend (u := r.a l) (hr.mono (by intro _ h; exact h.bound_a l))
  choose b' hb cb using fun (l : L) =>
    s.descend (u := r.b l) (hr.mono (by intro _ h; exact h.bound_b l))
  obtain ⟨σ, hσ⟩ := s.chooseIds B r.σ
  refine ⟨⟨a, b', σ, ca, cb, ?_, ?_, ?_, ?_, ?_, ?_⟩, ha, hb, hσ⟩
  · intro l d y h
    apply (ha l _ _ (s.tags.start d)).eq (ha l _ _ (s.tags.start y))
    filter_upwards [hr, (s.agree _ (s.tags.start d) (s.tags.start y)).mp h] with _ r hd
    exact r.a_dep l _ _ hd
  · intro l d y h
    apply (hb l _ _ (s.tags.start d)).eq (hb l _ _ (s.tags.start y))
    filter_upwards [hr, (s.agree _ (s.tags.start d) (s.tags.start y)).mp h] with _ r hd
    exact r.b_dep l _ _ hd
  · intro i d y h
    apply (B.ev_eq (hσ _ _ (s.tags.start d) i) (hσ _ _ (s.tags.start y) i)).mpr
    filter_upwards [hr, (s.agree _ (s.tags.start d) (s.tags.start y)).mp h] with _ r hd
    exact r.σ_dep i _ _ hd
  · intro e f hf
    obtain ⟨F, low, rd⟩ := s.kernel (B.pi I) hf
    refine (s.tags.integral (fun x => (∏ i, r.a (hit e i) x) * F (r.σ x) x) ?_).eq
      ((B.pi I).integral (fun z => r.w e z 0 * F z 0) ?_)
      (hr.mono (by intro _ h; exact h.full e F low))
    · intro d x hx
      exact (readProd (fun i => r.a (hit e i) x) (fun _ => ha _ _ _ hx) _).mul
        (rd _ (r.σ x) (reads_pi_iff.mpr (hσ d x hx)) d x hx)
    · intro j z rz
      exact (w e j z rz _ _ s.tags_zero).mul (rd j z rz _ _ s.tags_zero)
  · intro e i y hy f hf
    obtain ⟨F, low, rd⟩ := s.kernel (B.pi I) hf
    let t : Family (T → s.d.ty) := s.tags.grab (rep y)
    have rt : s.tags.Read y t := s.tags.start _
    have ht := (s.visible _ rt).mp hy
    refine (s.tags.integral (fun x => Raw.ind (Agree (P i) x t) *
      ((∏ i' ∈ univ.erase i, r.a (hit e i') x) * F (r.σ x) x)) ?_).eq
      ((hb (hit e i) y t rt).mul
        ((B.pi I).integral (fun z => Raw.ind (z i = r.σ t i) * (r.w e z t * F z t)) ?_))
      (by filter_upwards [hr, ht] with _ h ht using h.missing e i t ht F low)
    · intro d x hx
      exact (readTest (s.agree _ hx rt)).mul
        ((readProd (fun i => r.a (hit e i) x) (fun _ => ha _ _ _ hx) _).mul
          (rd _ (r.σ x) (reads_pi_iff.mpr (hσ d x hx)) d x hx))
    · intro j z rz
      have eq := B.ev_eq (x := z i) (rz.apply i) (hσ y t rt i)
      exact (readTest eq).mul ((w e j z rz y t rt).mul (rd j z rz y t rt))
  · intro l f hf
    obtain ⟨F, low, rd⟩ := s.kernel B hf
    refine (s.tags.integral (fun x => Raw.ind (Visible (P (part l)) x) *
      (r.a l x * r.b l x * F (r.σ x (part l)) x)) ?_).eq
      (B.integral (fun z => F z 0) ?_)
      (hr.mono (by intro _ h; exact h.trace l F low))
    · intro d x hx
      exact (readTest (s.visible _ hx)).mul (((ha l d x hx).mul (hb l d x hx)).mul
        (rd _ _ (hσ d x hx _) d x hx))
    · intro j z rz
      exact rd j z rz _ _ s.tags_zero

end Snow

variable {X S : Type} [Reps X S]

theorem synthesize [GenericTheory] [DiscreteZ X] [Nonempty A] [Finite E]
    (g : Geometry P part hit) {p : ℝ} (hp : 0 < p)
    {b : J.Zed} [Zero b.set] (h0 : ((0 : b.set) : J.Zed) = 0)
    (hb : Low (-fee p (Fintype.card I)) b.val)
    (size : Price (-p) (tabCard A))
    (W : X → E → (I → A) → (T → b.set) → KC)
    (hW : ∀ e, Lifts (fun x : X × (I → A) × (T → b.set) => W x.1 e x.2.1 x.2.2))
    (cost : ∀ x e j d, Price (-p) (W x e j d))
    (fr : ∀ x e j, Frost (W x e j)) :
    ∃ v : ∀ x, Play P part hit p b (W x),
      (∀ l, Lifts (fun y : X × (T → b.set) => (v y.1).a l y.2)) ∧
      (∀ l, Lifts (fun y : X × (T → b.set) => (v y.1).exit l y.2)) ∧
      Lifts (fun y : X × (T → b.set) => (v y.1).σ y.2) := by
  obtain ⟨s⟩ := winter g hp h0 hb
  obtain ⟨B⟩ := Bed.inhabited (A := A)
  choose lift model using hW
  let u : Family (S → E → (I → B.ty) → (T → s.d.ty) → ℂ) :=
    fun y e z d => lift e (y, (B.pi I).val z, s.tags.val d)
  have ru (x e j) (z : Family (I → B.ty)) (h : (B.pi I).Read j z) :
      s.Sync (W x e j) (u (rep x) e z) :=
    fun _ _ k => (model e).reads_univ ((Reads.rep x).pair (h.pair k))
  let r : Family (S → Raw.Attempt I T E L B.ty s.d.ty) := fun y =>
    Classical.epsilon (Raw.Solves P part hit s.code s.k s.N (u y))
  have small : Cost (-p) (↑(Fintype.card B.ty)) := B.card.price_iff.mp size
  have count : Ev (Fintype.card B.ty ≤ s.N) := by
    filter_upwards [small.lt s.lo (by linarith) (.of_forall (by intro; positivity))]
      with i h using by exact_mod_cast h.le
  have solve (x : X) :
      Ev (Raw.Solves P part hit s.code s.k s.N (u (rep x)) (r (rep x))) := by
    have c : Ev (∀ e z d, ‖u (rep x) e z d‖ ≤ s.N) := by
      refine eventually_all.mpr fun e => ev_forall'.mpr fun z => ?_
      obtain ⟨j, h⟩ := (B.pi I).sound z
      exact s.small (ru x e j z h) (cost x e j)
    filter_upwards [c, s.cap, count] with i c cap cnt
    exact Classical.epsilon_spec (Raw.realize g s.code cap cnt _ c)
  choose v a e σ using fun x =>
    s.session B _ _ (ru x) (fr x) (r (rep x)) (solve x)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro l
    refine ⟨fun y => (r y.1).a l (s.tags.grab y.2), fun _ _ _ h => ?_⟩
    apply (a _ l _ _ (s.tags.read_grab h.snd)).congr
    filter_upwards [h.fst.ev_eq (.rep _)] with _ he
    rw [he]
  · intro l
    refine ⟨fun y => (r y.1).b l (s.tags.grab y.2), fun _ _ _ h => ?_⟩
    apply (e _ l _ _ (s.tags.read_grab h.snd)).congr
    filter_upwards [h.fst.ev_eq (.rep _)] with _ he
    rw [he]
  · refine ⟨fun y i => B.val ((r y.1).σ (s.tags.grab y.2) i), fun _ _ _ h =>
      reads_pi_iff.mpr fun i => ?_⟩
    apply (σ _ _ _ (s.tags.read_grab h.snd) i).congr
    filter_upwards [h.fst.ev_eq (.rep _)] with _ he
    rw [he]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs
