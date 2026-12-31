module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name

/-!
# Normed algebras of names

Lift ring operations on signals to names via their representatives;
assign a value using the raw valuation of representatives in free
extensions, and define the norm as its (negative) exponential.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

instance : Zero (d.Name w t) := ⟨val w t 0⟩

instance : One (d.Name w t) := ⟨val w t 1⟩

lemma rep_zero (h : w ≤ u) : (0 : d.Name w t).Rep u 0 :=
  (rep_val live_zero).extend h

lemma rep_one (h : w ≤ u) : (1 : d.Name w t).Rep u 1 :=
  (rep_val live_one).extend h

lemma neg_proto (X : d.Name w t) : Proto w t (fun u x => X.Rep u (-x)) where
  valid h := ⟨h.le, by simpa using h.live.neg⟩
  extend h k := h.extend k
  rename h f := by rw [← map_neg]; exact h.rename f
  realize := by
    obtain ⟨_, c, x, hx⟩ := X.realize
    exact ⟨_, c, -x, by simpa⟩
  unique h k := by simpa [sub_eq_add_neg, add_comm] using k.unique h

instance : Neg (d.Name w t) := ⟨fun X => X.neg_proto.name⟩

lemma Rep.neg (hx : X.Rep u x) : (-X).Rep u (-x) :=
  X.neg_proto.rep (by simpa)

lemma add_proto (X Y : d.Name w t) : Proto w t
    (fun u z => ∃ x y, X.Rep u x ∧ Y.Rep u y ∧ z = x+y) where
  valid := by
    rintro _ _ ⟨_, _, hx, hy, rfl⟩
    exact ⟨hx.le, hx.live.add hy.live⟩
  extend := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩ k
    exact ⟨_, _, hx.extend k, hy.extend k, rfl⟩
  rename := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩ f
    exact ⟨_, _, hx.rename f, hy.rename f, map_add ..⟩
  realize := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ X Y
    exact ⟨_, c, _, _, _, hx, hy, rfl⟩
  unique := by
    rintro _ _ _ ⟨x, y, hx, hy, rfl⟩ ⟨x', y', hx', hy', rfl⟩
    rw [add_sub_add_comm]
    exact (hx.unique hx').add (hy.unique hy')

instance : Add (d.Name w t) := ⟨fun X Y => (add_proto X Y).name⟩

lemma mul_proto (X Y : d.Name w t) : Proto w t
    (fun u z => ∃ x y, X.Rep u x ∧ Y.Rep u y ∧ z = x*y) where
  valid := by
    rintro _ _ ⟨_, _, hx, hy, rfl⟩
    exact ⟨hx.le, hx.live.mul hy.live⟩
  extend := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩ k
    exact ⟨_, _, hx.extend k, hy.extend k, rfl⟩
  rename := by
    rintro _ _ _ ⟨_, _, hx, hy, rfl⟩ f
    exact ⟨_, _, hx.rename f, hy.rename f, map_mul ..⟩
  realize := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ X Y
    exact ⟨_, c, _, _, _, hx, hy, rfl⟩
  unique := by
    rintro _ _ _ ⟨x, y, hx, hy, rfl⟩ ⟨x', y', hx', hy', rfl⟩
    rw [show x*y-x'*y' = (x-x')*y + (y-y')*x' by ring]
    exact ((hx.unique hx').mul hy.live).add ((hy.unique hy').mul hx'.live)

instance : Mul (d.Name w t) := ⟨fun X Y => (mul_proto X Y).name⟩

lemma Rep.add (hx : X.Rep u x) (hy : Y.Rep u y) : (X+Y).Rep u (x+y) :=
  (add_proto X Y).rep ⟨_, _, hx, hy, rfl⟩

lemma Rep.mul (hx : X.Rep u x) (hy : Y.Rep u y) : (X*Y).Rep u (x*y) :=
  (mul_proto X Y).rep ⟨_, _, hx, hy, rfl⟩

instance : CommRing (d.Name w t) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc X Y Z := by
    obtain ⟨_, c, ⟨_, hx⟩, ⟨_, hy⟩, _, hz⟩ := realize₃ X Y Z
    exact eq_of_rep_eq c ((hx.add hy).add hz) (hx.add (hy.add hz)) (add_assoc ..)
  add_comm X Y := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ X Y
    exact eq_of_rep_eq c (hx.add hy) (hy.add hx) (add_comm ..)
  zero_add X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c ((rep_zero c.le).add hx) hx (zero_add ..)
  add_zero X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c (hx.add (rep_zero c.le)) hx (add_zero ..)
  neg_add_cancel X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c (hx.neg.add hx) (rep_zero c.le) (neg_add_cancel ..)
  mul_assoc X Y Z := by
    obtain ⟨_, c, ⟨_, hx⟩, ⟨_, hy⟩, _, hz⟩ := realize₃ X Y Z
    exact eq_of_rep_eq c ((hx.mul hy).mul hz) (hx.mul (hy.mul hz)) (mul_assoc ..)
  mul_comm X Y := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ X Y
    exact eq_of_rep_eq c (hx.mul hy) (hy.mul hx) (mul_comm ..)
  one_mul X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c ((rep_one c.le).mul hx) hx (one_mul ..)
  mul_one X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c (hx.mul (rep_one c.le)) hx (mul_one ..)
  zero_mul X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c ((rep_zero c.le).mul hx) (rep_zero c.le) (zero_mul ..)
  mul_zero X := by
    obtain ⟨_, c, _, hx⟩ := realize X
    exact eq_of_rep_eq c (hx.mul (rep_zero c.le)) (rep_zero c.le) (mul_zero ..)
  left_distrib X Y Z := by
    obtain ⟨_, c, ⟨_, hx⟩, ⟨_, hy⟩, _, hz⟩ := realize₃ X Y Z
    exact eq_of_rep_eq c (hx.mul (hy.add hz)) ((hx.mul hy).add (hx.mul hz)) (left_distrib ..)
  right_distrib X Y Z := by
    obtain ⟨_, c, ⟨_, hx⟩, ⟨_, hy⟩, _, hz⟩ := realize₃ X Y Z
    exact eq_of_rep_eq c ((hx.add hy).mul hz) ((hx.mul hz).add (hy.mul hz)) (right_distrib ..)

lemma Rep.sub (hx : X.Rep u x) (hy : Y.Rep u y) : (X-Y).Rep u (x-y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

lemma Rep.pow (hx : X.Rep u x) (n : ℕ) : (X^n).Rep u (x^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact rep_one hx.le
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul hx

@[simp] lemma val_zero (w : d.W) (t : ℝ) : val w t 0 = 0 := rfl

@[simp] lemma val_one (w : d.W) (t : ℝ) : val w t 1 = 1 := rfl

lemma val_add (hx : d.Live w t x) (hy : d.Live w t y) :
    val w t (x+y) = val w t x + val w t y :=
  eq_of_rep cost_refl (rep_val (hx.add hy)) ((rep_val hx).add (rep_val hy))

lemma val_sub (hx : d.Live w t x) (hy : d.Live w t y) :
    val w t (x-y) = val w t x - val w t y :=
  eq_of_rep cost_refl (rep_val (hx.sub hy)) ((rep_val hx).sub (rep_val hy))

lemma val_mul (hx : d.Live w t x) (hy : d.Live w t y) :
    val w t (x*y) = val w t x * val w t y :=
  eq_of_rep cost_refl (rep_val (hx.mul hy)) ((rep_val hx).mul (rep_val hy))

lemma val_neg (hx : d.Live w t x) :
    val w t (-x) = -val w t x :=
  eq_of_rep cost_refl (rep_val hx.neg) (rep_val hx).neg

lemma val_pow (hx : d.Live w t x) (n : ℕ) :
    val w t (x^n) = val w t x ^ n :=
  eq_of_rep cost_refl (rep_val (hx.pow n)) ((rep_val hx).pow n)

/-- Constants. -/
def scalar (w : d.W) (t : ℝ) : Cp p →+* d.Name w t where
  toFun r := val w t (d.sc r)
  map_zero' := by rw [sc_zero, val_zero]
  map_one' := by rw [sc_one, val_one]
  map_add' r s := by
    rw [← val_add live_sc live_sc, val_eq_iff live_sc (live_sc.add live_sc)]
    exact sc_add w t r s
  map_mul' r s := by
    rw [← val_mul live_sc live_sc, val_eq_iff live_sc (live_sc.mul live_sc)]
    exact sc_mul w t r s

instance : Algebra (Cp p) (d.Name w t) := (scalar w t).toAlgebra

lemma val_sc (w : d.W) (t : ℝ) (r) :
    val w t (d.sc r) = algebraMap _ _ r := rfl

/-- The transition map along a world extension. -/
def map (h : w ≤ u) : d.Name w t →ₐ[Cp p] d.Name u t where
  toFun := res h
  map_zero' := res_val live_zero h
  map_one' := res_val live_one h
  map_add' X Y := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ (X.res h) (Y.res h)
    exact eq_of_rep c ⟨c.le, hx.2.add hy.2⟩ (hx.add hy)
  map_mul' X Y := by
    obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ (X.res h) (Y.res h)
    exact eq_of_rep c ⟨c.le, hx.2.mul hy.2⟩ (hx.mul hy)
  commutes' _ := res_val live_sc h

lemma map_refl (X : d.Name w t) : map le_rfl X = X := res_refl X

lemma map_trans (h : w ≤ u) (k : u ≤ v) (X : d.Name w t) :
    map k (map h X) = map (h.trans k) X := res_trans X h k

lemma map_val (h : w ≤ u) (hx : d.Live w t x) :
    map h (val w t x) = val u t x := res_val hx h

lemma Rep.map_eq (hx : X.Rep u x) : map hx.le X = val u t x := hx.res_eq

lemma Rep.map (hx : X.Rep v x) (h : w ≤ u) (k : u ≤ v) :
    (map h X).Rep v x := ⟨k, hx⟩

lemma rep_map_iff {h : w ≤ u} :
    (map h X).Rep v x ↔ u ≤ v ∧ X.Rep v x := Iff.rfl

lemma injective_map_free (c : d.Free w u) :
    Function.Injective (map (t := t) c.le) := by
  intro X Y h
  obtain ⟨_, k, x, hx⟩ := (map c.le X).realize
  have hy : (map c.le Y).Rep _ x := h ▸ hx
  exact eq_of_rep (c.trans_free k) hx.2 hy.2

/-! ## Valuation -/

/-- It suffices to test inequality against exponentials. -/
lemma le_of_exp {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ r : ℝ, y ≤ Real.exp (-r) → x ≤ Real.exp (-r)) :
    x ≤ y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro z hz
  have e : Real.exp (- - Real.log z) = z := by rw [neg_neg, Real.exp_log (hy.trans_lt hz)]
  exact e ▸ h (-Real.log z) (by rw [e]; exact hz.le)

variable {b : ℝ}

/-- Norm bounds attained by representatives in free extensions. -/
def sizes (X : d.Name w t) : Set ℝ :=
  {r | ∃ u x b, d.Free w u ∧ X.Rep u x ∧ d.Val u t x b ∧ r = Real.exp (-b)}

lemma sizes_nonempty (X : d.Name w t) : X.sizes.Nonempty := by
  obtain ⟨_, c, _, hx⟩ := X.realize
  obtain ⟨_, hb⟩ := hx.live.has
  exact ⟨_, _, _, _, c, hx, hb, rfl⟩

omit [Law d] in
lemma sizes_nonneg (X : d.Name w t) : ∀ r ∈ X.sizes, 0 ≤ r := by
  rintro _ ⟨_, _, _, _, _, _, rfl⟩
  exact Real.exp_nonneg _

instance : Norm (d.Name w t) := ⟨fun X => sInf X.sizes⟩

lemma nonneg (X : d.Name w t) : 0 ≤ ‖X‖ := le_csInf X.sizes_nonempty X.sizes_nonneg

omit [Law d] in
lemma Rep.grade (hx : X.Rep u x) (c : d.Free w u) (hb : d.Val u t x b) :
    Grade X b :=
  csInf_le (s := X.sizes) ⟨0, fun r => X.sizes_nonneg r⟩ ⟨_, _, _, c, hx, hb, rfl⟩

variable [Nontrivial N]

lemma Rep.of_grade (hx : X.Rep u x) (hb : Grade X b) : d.Val u t x b := by
  apply hx.live.val_of_lt
  intro r hr
  obtain ⟨_, ⟨_, _, _, c, hy, hy', rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt X.sizes_nonempty
      (hb.norm_le.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hr)))
  obtain ⟨ρ, _, f, hz, k⟩ := Law.replay c hx.le
  have n := ((hy.rename f).extend hz).unique (hx.extend k.le)
  exact hx.live.val_of_free k <|
    (((hy'.rename ρ).extend hz).of_null_sub n).mono (neg_le_neg_iff.mp (Real.exp_le_exp.mp h.le))

lemma Rep.grade_iff (hx : X.Rep u x) (c : d.Free w u) :
    Grade X b ↔ d.Val u t x b :=
  ⟨hx.of_grade, hx.grade c⟩

lemma grade_val (hx : d.Live w t x) : Grade (val w t x) b ↔ d.Val w t x b :=
  (rep_val hx).grade_iff cost_refl

lemma ultra (X Y : d.Name w t) : ‖X+Y‖ ≤ max ‖X‖ ‖Y‖ := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := realize₂ X Y
  apply le_of_exp (le_max_of_le_left X.nonneg)
  intro b h
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  exact (hx.add hy).grade c ((hx.of_grade h₁).add (hy.of_grade h₂))

lemma neg_le (X : d.Name w t) : ‖-X‖ ≤ ‖X‖ := by
  obtain ⟨_, c, _, hx⟩ := X.realize
  exact le_of_exp X.nonneg fun _ h => hx.neg.grade c (hx.of_grade h).neg

def addGroupNorm : AddGroupNorm (d.Name w t) where
  toFun := norm
  map_zero' := le_antisymm
    (le_of_exp le_rfl fun _ _ => (rep_zero le_rfl).grade cost_refl Data.val_zero)
    (nonneg _)
  add_le' X Y := (ultra X Y).trans <|
    max_le (le_add_of_nonneg_right Y.nonneg) (le_add_of_nonneg_left X.nonneg)
  neg' X := le_antisymm X.neg_le (by simpa only [neg_neg] using neg_le (-X))
  eq_zero_of_map_eq_zero' X h := by
    change ‖X‖ = 0 at h
    obtain ⟨_, c, _, hx⟩ := X.realize
    apply eq_of_rep_null c hx (rep_zero c.le)
    rw [sub_zero]
    intro b
    apply hx.of_grade
    rw [Grade, h]
    exact Real.exp_nonneg _

instance : NormedAddCommGroup (d.Name w t) where
  toNorm := inferInstance
  toAddCommGroup := inferInstance
  __ := addGroupNorm.toNormedAddCommGroup

instance : IsUltrametricDist (d.Name w t) where
  dist_triangle_max X Y Z := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel X Y Z]
    exact ultra ..

lemma exists_exact_grade {A : Type*} [NormedAddCommGroup A] {x : A} (hx : x ≠ 0) :
    ∃ b, ‖x‖ = Real.exp (-b) :=
  ⟨-Real.log ‖x‖, by rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hx)]⟩

instance : NormedCommRing (d.Name w t) where
  __ := (inferInstance : CommRing (d.Name w t))
  __ := (inferInstance : NormedAddCommGroup (d.Name w t))
  norm_mul_le X Y := by
    by_cases hx : X = 0
    · simp [hx]
    by_cases hy : Y = 0
    · simp [hy]
    obtain ⟨a, ha⟩ := exists_exact_grade hx
    obtain ⟨b, hb⟩ := exists_exact_grade hy
    obtain ⟨_, c, ⟨_, rx⟩, _, ry⟩ := realize₂ X Y
    rw [ha, hb, ← Real.exp_add, ← neg_add]
    exact (rx.mul ry).grade c ((rx.of_grade ha.le).mul (ry.of_grade hb.le))

omit [Nontrivial N] in
lemma norm_sc_le (w : d.W) (t : ℝ) (r) :
    ‖algebraMap (Cp p) (d.Name w t) r‖ ≤ ‖r‖ :=
  le_of_exp (norm_nonneg _) fun _ h => (rep_val live_sc).grade cost_refl (Val.sc h)

instance : NormedAlgebra (Cp p) (d.Name w t) where
  norm_smul_le r X := by
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_sc_le _ _ _) (norm_nonneg _))

lemma spectral (X : d.Name w t) {n : ℕ} (hn : n ≠ 0) : ‖X^n‖ = ‖X‖^n := by
  refine le_antisymm (norm_pow_le' X (Nat.pos_of_ne_zero hn)) ?_
  apply le_of_exp (norm_nonneg _)
  intro b
  let r := b / n
  rw [show b = (n:ℝ)*r by exact (mul_div_cancel₀ b (by exact_mod_cast hn)).symm]
  intro h
  obtain ⟨_, c, _, hx⟩ := X.realize
  have hv := BaseLaw.val_pow hx.live hn ((hx.pow n).of_grade h)
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx.grade c hv) _

omit [Nontrivial N] in
lemma one_grade : Grade (1 : d.Name w t) 0 :=
  (rep_one le_rfl).grade cost_refl Data.val_one

omit [Nontrivial N] in
lemma one_le (w : d.W) (t : ℝ) : ‖(1 : d.Name w t)‖ ≤ 1 :=
  grade_zero_iff.mp one_grade

lemma normOne (hw : d.Proper w) (t : ℝ) : NormOneClass (d.Name w t) := by
  have h : 0 < ‖(1 : d.Name w t)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hn := (val_eq_iff live_one live_zero).mp he
    rw [sub_zero] at hn
    exact hw t hn
  exact ⟨le_antisymm (one_le ..) <| (mul_le_mul_iff_right₀ h).mp <| by
    simpa using norm_mul_le (1 : d.Name w t) 1⟩

lemma map_grade (h : w ≤ u) (hb : Grade X b) : Grade (map h X) b := by
  obtain ⟨_, c, _, hx⟩ := (map h X).realize
  exact hx.grade c (hx.2.of_grade hb)

lemma of_map_grade (c : d.Free w u) (hb : Grade (map c.le X) b) : Grade X b := by
  obtain ⟨_, k, _, hx⟩ := (map c.le X).realize
  exact hx.2.grade (c.trans_free k) (hx.of_grade hb)

lemma norm_map_le (h : w ≤ u) (X : d.Name w t) : ‖map h X‖ ≤ ‖X‖ :=
  le_of_exp (norm_nonneg _) fun _ => map_grade h

lemma norm_map_free (c : d.Free w u) (X : d.Name w t) : ‖map c.le X‖ = ‖X‖ :=
  le_antisymm (norm_map_le ..) <|
    le_of_exp (norm_nonneg _) fun _ => of_map_grade c

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
