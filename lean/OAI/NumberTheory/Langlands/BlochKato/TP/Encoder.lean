module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Actual vectors encode naturally into temperature.
The construction uses geometric-series sums with universal donor digits.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Function Scale
open scoped NNReal ENNReal Topology

variable {E : Point}

/-- Natural encoding of actual vectors in temperature.
Generation covers all of temperature when warm vectors are already in the unit floe. -/
public structure Encoder (T : Zoom E) where
  shift : E.M → T.target.M
  encode {X : Type} [AddCommGroup X] [Module E.R X]
    (A : ACloud E X) : A.tame →+ A.Temp T
  inj {X : Type} [AddCommGroup X] [Module E.R X]
    (A : ACloud E X) : Injective (encode A)
  intertwined {X : Type} [AddCommGroup X] [Module E.R X]
    (A : ACloud E X) (m : E.M) (x : A.tame) :
    encode A (m • x) = shift m • encode A x
  natural {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    (A : ACloud E X) (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame) (x : A.tame) :
    A.tmap T B f (encode A x) = encode B (f x)
  generates {X : Type} [AddCommGroup X] [Module E.R X]
    (A : ACloud E X) : ∃ x : A.tame, x.val ∈ A.ball 1 ∧
      ∀ y : A.warm T, y.val ∈ T.floe (fun _ => A) 1 →
        ∃ n : T.target.M, n • encode A x = A.pack T y

namespace Encoding

/-! ### Ground digit evaluation -/

local instance digit : MulAction E.M (Option E.M) where
  smul m := Option.map (m * ·)
  one_smul := by rintro (_ | _); exact rfl; exact congrArg some (one_mul _)
  mul_smul := by rintro _ _ (_ | _); exact rfl; exact congrArg some (mul_assoc ..)

abbrev Donor (E : Point) (k : ℕ) := Fin k → Option E.M

open Cardinal in
theorem donor_card (k : ℕ) : Cardinal.mk (Donor E k) ≤ Cardinal.mk (ℚ × E.M) := by
  rw [Donor, mk_arrow, lift_id, lift_id, mk_fin]
  refine power_nat_le_max.trans <| max_le ?_ (aleph0_le_mk _)
  refine mk_le_of_injective (f := fun o => Option.elim o ((0 : ℚ), 1) (Prod.mk 1)) ?_
  rintro (_ | _) (_ | _) <;> simp

variable {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]
  (A : ACloud E X) (B : ACloud E Y)

def head (x : A.tame) : Option E.M → A.tame
  | none => 0
  | some m => m • x

def base : ℝ≥0 := 8⁻¹

def eval (x : A.tame) : {k : ℕ} → Donor E k → A.tame
  | 0, _ => 0
  | k + 1, d => head A x (d 0) + A.action base (eval x (k := k) (Fin.tail d))

theorem eval_add (x y : A.tame) {k : ℕ} (d : Donor E k) :
    eval A (x + y) d = eval A x d + eval A y d := by
  induction k with
  | zero => simp [eval]
  | succ k ih =>
    simp only [eval, ih, map_add]
    rw [add_add_add_comm (head A x _)]
    cases d 0 <;> simp [head, smul_add]

theorem action_equivar : E.Equivar (A.action base) :=
  E.equivar_linearMap _

theorem head_equivar (x : A.tame) : E.Equivar (head A x) := by
  rintro m (_ | _)
  · exact (smul_zero m).symm
  · exact mul_smul ..

variable {k : ℕ}

theorem eval_equivar (x : A.tame) : E.Equivar (eval A x (k := k)) := by
  induction k with
  | zero => intro m d; simp [eval]
  | succ k ih =>
    intro m d
    simp only [eval]
    rw [Pi.smul_apply, head_equivar A x m, smul_add,
      ← action_equivar A m, ← ih m]
    rfl

theorem eval_map (f : A.tame →ₗ[E.R] B.tame) (x : A.tame) (d : Donor E k) :
    f (eval A x d) = eval B (f x) d := by
  induction k with
  | zero => simp [eval]
  | succ k ih =>
    simp only [eval]
    rw [map_add, ← ih]
    refine congrArg₂ (· + ·) ?_ (A.map_act B f _ _)
    cases d 0
    · exact map_zero f
    · exact E.equivar_linearMap _ _ _

def pre (m : E.M) (d : Donor E k) : Donor E k :=
  fun i => Option.map (· * m) (d i)

theorem pre_equivar (m : E.M) : E.Equivar (pre (k := k) m) := by
  intro n d
  funext i
  simp only [pre, Pi.smul_apply]
  cases d i
  · rfl
  · exact congrArg some (mul_assoc ..)

theorem eval_pre (x : A.tame) (m : E.M) (d : Donor E k) :
    eval A (m • x) d = eval A x (pre m d) := by
  induction k with
  | zero => simp [eval]
  | succ k ih =>
    simp only [eval]
    rw [ih]
    apply congrArg (· + _)
    simp only [pre]
    cases d 0
    · rfl
    · exact (mul_smul ..).symm

theorem eval_cons (x : A.tame) (o : Option E.M) (d : Donor E k) :
    eval A x (Fin.cons o d : Donor E (k + 1)) = head A x o + A.action base (eval A x d) := by
  rw [eval, Fin.cons_zero, Fin.tail_cons]

theorem eval_none (x : A.tame) (k : ℕ) :
    eval A x (fun _ : Fin k => none) = 0 := by
  induction k with
  | zero => simp [eval]
  | succ k ih =>
    simp only [eval, head, zero_add]
    change A.action _ (eval A x (fun _ : Fin k => none)) = _
    rw [ih, map_zero]

theorem eval_single (x : A.tame) (o : Option E.M) :
    eval A x (Fin.cons o (fun _ => none) : Donor E (k + 1)) = head A x o := by
  rw [eval_cons, eval_none, map_zero, add_zero]

/-! ### Cost estimates -/

def success (x : A.tame) (k : ℕ) (r : ℝ≥0) : Set (Donor E k) :=
  {d | (eval A x d).val ∈ A.ball r}

def cost (x : A.tame) (k : ℕ) (r : ℝ≥0) :=
  E.h univ (success A x k r)

theorem stable (x : A.tame) (k : ℕ) (r : ℝ≥0) :
    E.Stable (success A x k r) := by
  intro m d hd
  change _ ∈ A.ball r
  rw [eval_equivar A x m]
  exact A.stable r m hd

theorem act_iff (y : A.tame) (r : ℝ≥0) :
    (A.action base y).val ∈ A.ball (base * r) ↔ y.val ∈ A.ball r :=
  A.act_mem_iff (show 0 < base by unfold base; positivity) y r

theorem fee_act (y : A.tame) (r : ℝ≥0) :
    A.fee (A.action base y).val (base * r) ≤ A.fee y.val r := by
  apply E.valid.anti
  intro m h
  change ((m • A.action base y) : A.tame).val ∈ A.ball _
  rw [← action_equivar A m, act_iff]
  exact h

theorem eval_fee (x : A.tame) (d : Donor E k) (r : ℝ≥0) :
    A.fee (eval A x d).val (2 * r) ≤ k * A.fee x.val r := by
  induction k with
  | zero => simpa [eval] using (A.fee_free (A.zero (2 * r))).le
  | succ k ih =>
    rw [eval, Submodule.coe_add, Nat.cast_succ, add_comm (↑k : ℝ≥0∞), add_mul, one_mul]
    refine (A.fee_anti _ (show r + base * (2 * r) ≤ 2 * r by
      unfold base
      have hr : 0 ≤ r := zero_le
      linear_combination (3 / 4) * hr)).trans <|
      (A.fee_add ..).trans <| add_le_add ?_ ((fee_act ..).trans (ih _))
    cases d 0 with
    | none => exact (A.fee_free (A.zero r)).le.trans zero_le
    | some m => exact A.fee_smul m _ _

theorem eval_mem {x : A.tame} {R : ℝ≥0} (hx : x.val ∈ A.ball R) (d : Donor E k) :
    (eval A x d).val ∈ A.ball (2 * R) := by
  have h := eval_fee A x d R
  rwa [A.fee_free hx, mul_zero, nonpos_iff_eq_zero, A.fee_zero_iff] at h

theorem upper (x : A.tame) (k : ℕ) (r : ℝ≥0) :
    cost A x k (2 * r) ≤ k * A.fee x.val r := by
  refine E.h_le.mpr fun d _ => le_trans (E.valid.anti ?_) (eval_fee A x d r)
  intro m h
  change (eval A x _).val ∈ A.ball _
  rw [eval_equivar A x m]
  exact h

def good (x : A.tame) (r : ℝ≥0) : Set (Option E.M) :=
  {o | (head A x o).val ∈ A.ball r}

theorem good_hi (x : A.tame) (r : ℝ≥0) (k : ℕ) :
    E.h univ (good A x r) ≤ cost A x (k + 1) r := by
  refine E.h_le.mpr fun o _ => le_trans (E.valid.anti ?_) <|
    E.le_h (mem_univ (Fin.cons o (fun _ => none) : Donor E (k + 1))) _
  intro m h
  change (eval A x _).val ∈ A.ball _ at h
  rwa [eval_equivar A x m, eval_single, ← head_equivar A x m] at h

theorem good_lo (x : A.tame) (r : ℝ≥0) :
    A.fee x.val r ≤ E.h univ (good A x r) := by
  refine le_trans (E.valid.anti ?_) (E.le_h (mem_univ (some 1)) _)
  intro m h
  change ((m * 1) • x.val ∈ A.ball _) at h
  rwa [mul_one] at h

theorem lower_step {x : A.tame} {R : ℝ≥0} (hx : x.val ∈ A.ball R)
    {r : ℝ≥0} (hr : r ≤ R / 4) (k : ℕ) :
    A.fee x.val (R / 2) + cost A x k (16 * r) ≤ cost A x (k + 1) r := by
  by_cases inf : cost A x (k + 1) r = ⊤
  · rw [inf]; exact le_top
  let U : Set (Option E.M × Donor E k) :=
    {z | ((head A x z.1 + A.action base (eval A x z.2) : A.tame).val) ∈ A.ball r}
  have hu : E.h (univ ×ˢ univ) U ≤ cost A x (k + 1) r := by
    refine E.h_le.mpr ?_
    rintro ⟨o, d⟩ -
    refine le_trans (E.valid.anti ?_) (E.le_h (mem_univ (Fin.cons o d : Donor E (k + 1))) _)
    intro m h
    change (eval A x _).val ∈ A.ball _ at h
    rwa [eval_equivar A x m, eval_cons, smul_add, ← head_equivar A x m,
      ← action_equivar A m, ← eval_equivar A x m] at h
  refine (add_le_add ?_ ?_).trans <| (Point.stable_univ.h_chain Point.stable_univ
    univ_nonempty univ_nonempty U (ne_top_of_le_ne_top inf (good_hi ..))).trans hu
  · refine (good_lo ..).trans (E.h_mono Subset.rfl ?_)
    rintro _ ⟨⟨o, d⟩, h, rfl⟩
    refine A.mono (show r + base * (2 * R) ≤ R / 2 by
      unfold base; linear_combination hr) ?_
    have v := A.sub h ((act_iff ..).mpr (eval_mem A hx d))
    rwa [Submodule.coe_add, add_sub_cancel_right] at v
  · refine E.h_mono Subset.rfl ?_
    rintro _ ⟨⟨o, d⟩, ⟨h, h'⟩, rfl⟩
    refine (act_iff A (eval A x d) _).mp ?_
    have v := A.sub h h'
    rwa [Submodule.coe_add, add_sub_cancel_left, show r + r = base * (16 * r) by
      unfold base; ring] at v

theorem lower {x : A.tame} {R : ℝ≥0} (hx : x.val ∈ A.ball R)
    (k : ℕ) {r : ℝ≥0} (hr : 16 ^ k * r ≤ R / 4) :
    k * A.fee x.val (R / 2) ≤ cost A x k r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, add_mul, one_mul]
    refine (add_le_add le_rfl (ih (r := 16 * r) ?_)).trans <| lower_step A hx ?_ k
    · rwa [← mul_assoc, ← pow_succ]
    · exact (le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))).trans hr

/-! ### Parameters -/

def len (i : ℕ) : ℕ := i / 8 + 1

def hi : ℝ≥0∞ := ENNReal.ofReal (1 / Real.log 2)

def lo : ℝ≥0∞ := ENNReal.ofReal (1 / (Real.log 2 * 8))

theorem weights (i : ℕ) :
    lo ≤ weight i * len i ∧ weight i * len i ≤ hi := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : (i : ℝ) + 1 ≤ 8 * len i := by
    exact_mod_cast show i + 1 ≤ 8 * len i by unfold len; omega
  have h₂ : (len i : ℝ) ≤ i + 1 := by
    exact_mod_cast show len i ≤ i + 1 by unfold len; omega
  rw [weight, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
    exact inv_nonneg.mpr (unit_pos i).le), unit_eq]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> field_simp
  · exact h₁
  · exact h₂

theorem lo_pos : 0 < lo :=
  ENNReal.ofReal_pos.mpr (one_div_pos.mpr (mul_pos (Real.log_pos (by norm_num)) (by norm_num)))

theorem small {b : HR} (hp : 0 < b) (h : QP b) {r : ℝ} (hr : 0 < r) :
    b * Q.intReal⁻¹ ≤ uf.cls (fun i => r / 16 ^ len i) := by
  let w := uf.cls fun i => (16 : ℝ) ^ len i
  have wp : 0 < w := by
    unfold w
    ultra
    exact Eventually.of_forall fun _ => by positivity
  have wsq : w ^ 2 ≤ 256 * Q.intReal := by
    unfold w Q
    ultra
    apply Eventually.of_forall
    intro i
    simp [q]
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold len
    omega
  have : 0 < uf.std r := by ultra; simp [hr]
  rw [show uf.cls (fun i => r / 16 ^ len i) = uf.std r / w by unfold w; ultra; simp]
  clear_value w
  growth +allPairs unfold [q] [huge_N, hp, h, wp, wsq, this]

/-! ### Transfer -/

abbrev donors (E : Point) (i : ℕ) := Donor E (len i)

variable (T : Zoom E)

def Generates (u : T.Obj (donors E)) : Prop :=
  ∀ d, ∃ n : T.target.M, n • u = d

theorem generator : ∃ u, Generates T u := by
  have h := T.stone (donors E) (Eventually.of_forall fun _ => donor_card _)
  rcases h.compact with e | ⟨u, hu⟩
  · exact (univ_nonempty.ne_empty e).elim
  · exact ⟨u, fun d => hu.symm.subset (mem_univ d)⟩

def pointwise (x : A.tame) (i : ℕ) (d : donors E i) : X :=
  (eval A x d).val

theorem pointwise_equivar (x : A.tame) :
    ∀ᶠ i in uf.f, E.Equivar (pointwise A x i) :=
  Eventually.of_forall fun _ m d => congrArg Subtype.val (eval_equivar A x m d)

def value (x : A.tame) : T.Obj (donors E) → T.Obj (fun _ => X) :=
  T.map (pointwise A x)

theorem value_equivar (x : A.tame) : T.target.Equivar (value A T x) :=
  T.equivar_map (pointwise_equivar A x)

theorem rep_value (x : A.tame) (d : T.Obj (donors E)) :
    ∀ᶠ ω in T.env, T.rep (value A T x d) ω = (eval A x (T.rep d ω)).val :=
  T.rep_map (pointwise_equivar A x) d

theorem criterion (x : A.tame) (r : ℕ → ℝ) :
    (∀ d, value A T x d ∈ T.floe (fun _ => A) (uf.cls r)) ↔
      Tendsto (fun i => weight i * cost A x (len i) (r i).toNNReal) uf.f (𝓝 0) := by
  rw [T.floe_cls]
  calc
    _ ↔ univ ⊆ value A T x ⁻¹' T.set (fun n => A.ball (r n).toNNReal) :=
      ⟨fun h d _ => h d, fun h d => h (mem_univ d)⟩
    _ ↔ _ := ?_
  rw [value, ← T.set_preimage (pointwise_equivar A x), ← T.set_univ]
  exact T.set_subset_iff_tendsto (Eventually.of_forall fun _ => Point.stable_univ)
    (Eventually.of_forall fun _ => stable A x _ _)

theorem warm (x : A.tame) (d : T.Obj (donors E)) :
    value A T x d ∈ A.warm T := by
  refine ⟨2 * N, by growth [huge_N], by growth [huge_N], ?_⟩
  rw [mul_one, show 2 * N = uf.cls (fun i => (2 : ℝ) * i) by unfold N; ultra; simp]
  refine (criterion ..).mpr ?_ d
  have f : Tendsto (fun i : ℕ => A.fee x.val i) uf.f (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro c hc
    obtain ⟨r, hr⟩ := A.mem_tame.mp x.property c hc
    exact ((tendsto_natCast_atTop_atTop.mono_left uf_le).eventually
      (eventually_ge_atTop r)).mono fun _ h => (A.fee_anti _ h).trans hr
  have g := ENNReal.Tendsto.const_mul (a := hi) f (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun _ => zero_le) fun i => ?_
  simp only [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.toNNReal_ofNat, Real.toNNReal_natCast]
  refine (mul_le_mul' le_rfl (upper ..)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' (weights i).2 le_rfl

variable {u : T.Obj (donors E)}

theorem halve (hu : Generates T u) {x : A.tame} (hz : value A T x u ∈ A.cold T)
    {R : ℝ≥0} (hr : 0 < R) (hx : x.val ∈ A.ball R) :
    x.val ∈ A.ball (R / 2) := by
  obtain ⟨b, hp, h, hz⟩ := hz
  have bound : lo * A.fee x.val (R / 2) ≤ 0 := by
    refine ge_of_tendsto ((criterion A T x (fun i => (R : ℝ) / 4 / 16 ^ len i)).mp ?_) ?_
    · intro d
      obtain ⟨n, rfl⟩ := hu d
      rw [value_equivar A T x n]
      exact T.floe_mono _ (small hp h (by positivity)) (T.floe_stable _ _ n hz)
    · apply Eventually.of_forall
      intro i
      refine (mul_le_mul' (weights i).1 le_rfl).trans ?_
      rw [mul_assoc]
      refine mul_le_mul' le_rfl (lower A hx _ ?_)
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      apply le_of_eq
      field_simp
  rwa [nonpos_iff_eq_zero, mul_eq_zero, or_iff_right lo_pos.ne', A.fee_zero_iff] at bound

/-! ### The encoder -/

def lift (u : T.Obj (donors E)) (x : A.tame) : A.warm T :=
  ⟨_, warm A T x u⟩

def encode (u : T.Obj (donors E)) : A.tame →+ A.Temp T :=
  AddMonoidHom.mk' (fun x => A.pack T (lift A T u x)) fun x y => by
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change value A T _ _ = value A T x u + value A T y u
    apply T.ext
    filter_upwards [rep_value A T (x + y) u, rep_value A T x u,
      rep_value A T y u, T.rep_add (value A T x u) (value A T y u)] with ω e f g h
    rw [h, e, f, g, eval_add]
    rfl

def twist (m : E.M) : T.Obj (donors E) → T.Obj (donors E) :=
  T.map fun _ => pre m

theorem value_twist (m : E.M) (x : A.tame) :
    value A T (m • x) u = value A T x (twist T m u) := by
  apply T.ext
  have h : ∀ᶠ ω in T.env, T.rep (twist T m u) ω = pre m (T.rep u ω) :=
    T.rep_map (Eventually.of_forall fun _ => pre_equivar m) u
  filter_upwards [h, rep_value A T (m • x) u,
    rep_value A T x (twist T m u)] with ω e f g
  rw [f, g, e, eval_pre]

def shift (hu : Generates T u) (m : E.M) : T.target.M :=
  (hu (twist T m u)).choose

theorem intertwined (hu : Generates T u) (m : E.M) (x : A.tame) :
    encode A T u (m • x) = shift T hu m • encode A T u x := by
  change A.pack T _ = _ • A.pack T _
  rw [← T.target.equivar_linearMap (A.pack T) _]
  refine congrArg _ (Subtype.ext ?_)
  change value A T (m • x) u = shift T hu m • value A T x u
  rw [value_twist, ← value_equivar A T x _]
  exact congrArg _ (hu (twist T m u)).choose_spec.symm

theorem natural (f : A.tame →ₗ[E.R] B.tame) (x : A.tame) :
    A.tmap T B f (encode A T u x) = encode B T u (f x) := by
  change A.tmap T B f (A.pack T _) = B.pack T _
  rw [A.tmap_pack]
  refine congrArg _ (Subtype.ext (T.ext ?_))
  filter_upwards [A.rep_wmap T B f (lift A T u x), rep_value A T x u,
    rep_value B T (f x) u] with ω ⟨m, h⟩ p q
  rw [h]
  change _ = T.rep (value B T (f x) u) ω
  rw [q, ← eval_map]
  exact congrArg Subtype.val (congrArg f (Subtype.ext p))

theorem inj (hu : Generates T u) : Injective (encode A T u) := by
  rw [injective_iff_map_eq_zero]
  intro x hz
  have step (R : ℝ≥0) (hr : 0 < R) : A.fee x.val (R / 2) ≤ A.fee x.val R := by
    apply E.valid.anti
    intro m h
    have : encode A T u (m • x) = 0 := by rw [intertwined A T hu, hz, smul_zero]
    exact halve A T hu (x := m • x) ((A.pack_eq_zero ..).mp this) hr h
  have bound : x.val ∈ A.ball 0 := by
    refine A.right fun r hr => A.fee_zero_iff.mp <| nonpos_iff_eq_zero.mp <|
      le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have iter (n : ℕ) : A.fee x.val r ≤ A.fee x.val (2 ^ n * r) := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine le_trans ih ?_
        have h := step (2 ^ (n + 1) * r) (by positivity)
        rwa [show 2 ^ (n + 1) * r / 2 = 2 ^ n * r by ring] at h
    obtain ⟨s, hs⟩ := A.mem_tame.mp x.property c hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / r) (show (1 : ℝ≥0) < 2 by norm_num)
    exact (iter n).trans ((A.fee_anti _ ((div_lt_iff₀ hr).mp hn).le).trans hs)
  rw [A.sep] at bound
  exact Subtype.ext bound

theorem generates (hu : Generates T u) :
    ∃ x : A.tame, x.val ∈ A.ball 1 ∧
      ∀ y : A.warm T, y.val ∈ T.floe (fun _ => A) 1 →
        ∃ n : T.target.M, n • encode A T u x = A.pack T y := by
  rcases A.compact 1 with e | ⟨a, ha⟩
  · exact (show False from e.subset (A.zero _)).elim
  have mem := ha.subset (MulAction.mem_orbit_self a)
  let x : A.tame := ⟨a, A.bounded mem⟩
  refine ⟨x, mem, fun y hy => ?_⟩
  have : T.floe (fun _ => A) 1 ⊆ range (value A T x) := by
    rw [value, ← T.set_range (pointwise_equivar A x),
      T.floe_as _ (show uf.cls (fun _ => (1 : ℝ)) = 1 by ultra; simp)]
    simp_rw [Real.toNNReal_one]
    refine T.set_mono (Eventually.of_forall fun i z hz => ?_)
    obtain ⟨m, rfl⟩ := ha.symm.subset hz
    exact ⟨_, congrArg Subtype.val (eval_single A x (k := i / 8) (some m))⟩
  obtain ⟨d, hd⟩ := this hy
  obtain ⟨n, rfl⟩ := hu d
  rw [value_equivar A T x n] at hd
  refine ⟨n, ?_⟩
  change n • A.pack T (lift A T u x) = _
  rw [← T.target.equivar_linearMap (A.pack T) n]
  exact congrArg _ (Subtype.ext hd)

end Encoding

public theorem encoder_exists (T : Zoom E) : Nonempty (Encoder T) := by
  obtain ⟨u, hu⟩ := Encoding.generator T
  exact ⟨{
    shift := Encoding.shift T hu
    encode := fun A => Encoding.encode A T u
    inj := fun A => Encoding.inj A T hu
    intertwined := fun A => Encoding.intertwined A T hu
    natural := fun A B => Encoding.natural A B T
    generates := fun A => Encoding.generates A T hu
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
