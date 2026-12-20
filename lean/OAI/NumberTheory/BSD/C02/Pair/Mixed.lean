module

public import OAI.NumberTheory.BSD.C02.Pair.Basic
public import OAI.NumberTheory.BSD.C02.Pair.Pad

import OAI.NumberTheory.RankCircuits.Cash

/-!
# A shear inequality; values and rows

Combines increasing differences and diminishing gains into one rule
for prices of arbitrary tensors. Also row-change, padding and
one-sided cost APIs. We show tensor-independence of GL cost via
increasing differences rather than determinants; and prove the
value results on projections.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Bilateral

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
variable {A A' : Row I} {w w' : Rack C} {r r' : Rack D}
variable {x : L.T w A} {y : R.T r A} {j : ℝ}

variable [CharZero K] [a.Air] [B.Sound]

lemma P_mono (hj : 0 < j) {x' : L.T w A} {y' : R.T r A}
    (hx : x ≤ x') (hy : y ≤ y') :
    B.P j x y ≤ B.P j x' y' :=
  (wt_strictMono a A).monotone ((Q_le_iff hj).mpr (B.mono hj hx hy))

lemma P_bot (hj : 0 < j) (x : L.T w A) (r) :
    B.P j x (⊥ : R.T r A) = 0 := by
  rw [P, Q_escalate, B.right.bot hj, escalate_bot hj, mul_zero]

lemma exposure_mono (hj : 0 < j) {x' : L.T w A} {y' : R.T r A}
    (hx : x ≤ x') (hy : y ≤ y') (h : B.Affordable x' y') :
    B.exposure j x y ≤ B.exposure j x' y' :=
  exposure_le hj h (B.mono hj hx hy)

/-! ## The shear inequality -/

section

variable {x' : L.T w A} {y' y₁ y₂ : R.T r A}

/-- A shear simultaneously increases differences and diminishes gains. -/
lemma P_shear (hj : 0 < j) (hx : x ≤ x') (h₁ : y ≤ y₁) (h₂ : y ≤ y₂) :
    B.P j x' y + B.P j x (y₁ ⊔ y₂) ≤ B.P j x' y₁ + B.P j x y₂ := by
  let i := Mat.inl a A A
  let k := Mat.inr a A A
  let H : Mat a (A+A) (A+A) := 1 + k * Mat.fst a A A
  let t := R.post H (R.sum y₁ y₂)
  have hi : H * i = i + k := by
    rw [Mat.add_mul, Mat.one_mul, Mat.mul_assoc, Mat.fst_mul_inl, Mat.mul_one]
  have hk : H * k = k := by
    rw [Mat.add_mul, Mat.one_mul, Mat.mul_assoc, Mat.fst_mul_inr, Mat.mul_zero, add_zero]
  have ht : t = R.post (i+k) y₁ ⊔ R.post k y₂ := by
    unfold t
    rw [Panel.post_sum, hi, hk]
  have hface : R.post i y ≤ t := by
    calc
      _ ≤ R.post (i+k) y ⊔ R.post k y := by
        simpa only [add_neg_cancel_right, Panel.post_neg] using R.post_add (i+k) (-k) y
      _ ≤ t := le_trans (sup_le_sup (R.post_mono _ h₁) (R.post_mono _ h₂)) ht.ge
  have hproj : R.post (Mat.snd a A A) t = y₁ ⊔ y₂ := by
    rw [ht, Panel.post_sup, ← Panel.post_mul, ← Panel.post_mul, Mat.mul_add,
      Mat.snd_mul_inl, Mat.snd_mul_inr, zero_add, Panel.post_one, Panel.post_one]
  have hx' : L.post H.transpose (L.sum x' x) ≤ L.sum x' x := by
    unfold H
    rw [Mat.transpose_add, Mat.transpose_one, Mat.transpose_mul, Mat.transpose_fst, Mat.transpose_inr]
    apply (L.post_add ..).trans
    rw [Panel.post_one, Panel.post_mul, Panel.post_snd_sum]
    exact sup_le le_rfl ((L.post_mono _ hx).trans le_sup_left)
  rw [← hproj, ← Sound.sum hj (.refl A) x' x y₁ y₂]
  apply (B.right.grade hj (.refl A) x' x hface).trans
  unfold t
  rw [B.right.post hj (.refl _)]
  exact B.P_mono hj hx' le_rfl

lemma Q_shear (hj : 0 < j) (hx : x ≤ x') (h₁ : y ≤ y₁) (h₂ : y ≤ y₂) :
    B.Q j x' y + B.Q j x (y₁ ⊔ y₂) ≤ B.Q j x' y₁ + B.Q j x y₂ := by
  rw [← (wt_strictMono a A).le_iff_le, mul_add, mul_add]
  exact B.P_shear hj hx h₁ h₂

lemma P_dim (hj : 0 < j) (x : L.T w A) (hy : y ≤ y') (z : R.T r A) :
    B.P j x y + B.P j x (y' ⊔ z) ≤ B.P j x (y ⊔ z) + B.P j x y' := by
  have e : (y ⊔ z) ⊔ y' = y' ⊔ z := by
    rw [sup_comm, ← sup_assoc, sup_eq_left.mpr hy]
  rw [← e]
  exact B.P_shear hj le_rfl le_sup_left hy

lemma P_fold (hj : 0 < j) (x : L.T w A) (y z : R.T r A) :
    B.P j x (y ⊔ z) ≤ B.P j x y + B.P j x z :=
  le_trans le_add_self (B.P_shear hj le_rfl bot_le bot_le)

lemma Q_fold (hj : 0 < j) (x : L.T w A) (y z : R.T r A) :
    B.Q j x (y ⊔ z) ≤ B.Q j x y + B.Q j x z :=
  le_trans le_add_self (B.Q_shear hj le_rfl bot_le bot_le)

lemma Qr_fold (hj : 0 < j) (h₁ : B.Affordable x y₁) (h₂ : B.Affordable x y₂) :
    B.Qr j x (y₁ ⊔ y₂) ≤ B.Qr j x y₁ + B.Qr j x y₂ := by
  unfold Qr
  rw [← ENNReal.toReal_add (h₁.Q hj) (h₂.Q hj)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.Q hj, h₂.Q hj⟩)
    (B.Q_fold hj x y₁ y₂)

lemma exposure_fold (hj : 0 < j) (h₁ : B.Affordable x y₁) (h₂ : B.Affordable x y₂) :
    B.exposure j x (y₁ ⊔ y₂) ≤ B.exposure j x y₁ + j * B.Qr j x y₂ := by
  unfold exposure
  cash only [hj, B.Qr_fold hj h₁ h₂]

variable {B}

lemma Affordable.sup (h₁ : B.Affordable x y₁) (h₂ : B.Affordable x y₂) :
    B.Affordable x (y₁ ⊔ y₂) :=
  affordable_of_Q fun hj => ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨h₁.Q hj, h₂.Q hj⟩) (B.Q_fold hj ..)

lemma Proper.sup (h₁ : B.Proper y₁) (h₂ : B.Proper y₂) :
    B.Proper (y₁ ⊔ y₂) :=
  h₁.aff.sup h₂.aff

lemma mild_sup (h₁ : B.Mild y₁) (h₂ : B.Mild y₂) :
    B.Mild (y₁ ⊔ y₂) := by
  let f : Mat a A (A+A) := Mat.copair 1 1
  have h := B.right.mild_post f (B.right.mild_sum h₁ h₂)
  unfold f at h
  rw [Panel.post_copair_sum, Panel.post_one, Panel.post_one] at h
  exact h

lemma Admissible.sup (h₁ : B.Admissible x y₁) (h₂ : B.Admissible x y₂) :
    B.Admissible x (y₁ ⊔ y₂) :=
  h₁.of_le h₁.left (mild_sup h₁.right h₂.right) (h₁.aff.sup h₂.aff)
    (fun hj => B.right.mono hj x le_sup_left)

lemma Good.sup (h₁ : B.Good y₁) (h₂ : B.Good y₂) :
    B.Good (y₁ ⊔ y₂) :=
  (h₁.adm.sup h₂.adm).good

variable (B)

lemma exposure_shear (hj : 0 < j) (hx : x ≤ x') (h₁ : y ≤ y₁) (h₂ : y ≤ y₂)
    (a₁ : B.Affordable x' y₁) (a₂ : B.Affordable x y₂) :
    B.exposure j x (y₁ ⊔ y₂) - B.exposure j x y₂ ≤
      B.exposure j x' y₁ - B.exposure j x' y := by
  have hy := a₁.mono le_rfl h₁
  have hs := (a₁.mono hx le_rfl).sup a₂
  have hqr : B.Qr j x' y + B.Qr j x (y₁ ⊔ y₂) ≤ B.Qr j x' y₁ + B.Qr j x y₂ := by
    unfold Qr
    rw [← ENNReal.toReal_add (hy.Q hj) (hs.Q hj), ← ENNReal.toReal_add (a₁.Q hj) (a₂.Q hj)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨a₁.Q hj, a₂.Q hj⟩)
      (B.Q_shear hj hx h₁ h₂)
  unfold exposure
  cash only [hqr, hj]

/-- Mixed inequality on exposures. -/
lemma mixed (hj : 0 < j) (hx : x ≤ x') (hy : y ≤ y') (h : B.Affordable x' y') :
    B.exposure j x y' - B.exposure j x y ≤
      B.exposure j x' y' - B.exposure j x' y := by
  simpa only [sup_eq_left.mpr hy] using B.exposure_shear hj hx hy le_rfl h (h.mono hx hy)

lemma d_mixed (hx : x ≤ x') (hy : y ≤ y')
    (h : B.Admissible x y) (hl : B.Admissible x' y)
    (hr : B.Admissible x y') (h' : B.Admissible x' y') :
    B.d x y' - B.d x y ≤ B.d x' y' - B.d x' y :=
  le_of_tendsto_of_tendsto (hr.tendsto.sub h.tendsto) (h'.tendsto.sub hl.tendsto)
    ((eventually_gt_atTop 0).mono fun _ hj => B.mixed hj hx hy h'.aff)

end

/-! ## GL and padding -/

lemma q_act (hj : 0 < j) (g : Change a A A') (x : L.T w A') (y : R.T r A) :
    B.q j x (R.act g y) = B.q j (L.act g.transpose x) y :=
  (P_eq_iff hj g.wt_eq.symm).mp (B.right.post hj g.matches.symm g.hom x y)

lemma q_act_act (hj : 0 < j) (g : Change a A A') (x : L.T w A) (y : R.T r A) :
    B.q j (L.act g.symm.transpose x) (R.act g y) = B.q j x y := by
  rw [B.q_act hj, Change.transpose_symm, Panel.act_act_symm]

lemma q_perm_perm (hj : 0 < j) (e : Row.Iso A A') (x : L.T w A) (y : R.T r A) :
    B.q j (L.post (Mat.perm a e) x) (R.post (Mat.perm a e) y) = B.q j x y := by
  have h := B.q_act_act hj (Change.perm a e) x y
  rw [Change.transpose_symm, Change.transpose_perm] at h
  exact h

lemma q_via_left (hj : 0 < j) (e : Rack.Iso w w') (x : L.T w A) (y : R.T r A) :
    B.q j (L.via e x) y = B.q j x y :=
  B.left.via hj e y x

lemma q_pad (hj : 0 < j) (r) (x : L.T w A) (y : R.T 1 A) :
    B.q j x (R.pad r y) = B.q j x y := by
  conv_lhs => rw [← L.ten_o_one x]
  have ho := B.origin hj 1 r 1
  rw [Panel.pad, B.q_perm_perm hj, B.q_via_left hj, B.right.via hj,
    Sound.ten hj, ho, add_zero]
  all_goals right; simp [ho]

lemma q_pad_left (hj : 0 < j) (w) (x : L.T 1 A) (y : R.T r A) :
    B.q j (L.pad w x) y = B.q j x y :=
  B.op.q_pad hj w y x

lemma q_pad_both (hj : 0 < j) (w r) (x : L.T 1 A) (y : R.T 1 A) :
    B.q j (L.pad w x) (R.pad r y) = B.q j x y := by
  rw [B.q_pad hj, B.q_pad_left hj]

lemma q_o_left (hj : 0 < j) (w) (y : R.T r A) :
    B.q j (L.o w A) y = B.q j (L.o 1 A) y := by
  rw [← L.pad_o w, B.q_pad_left hj]

lemma q_o (hj : 0 < j) (x : L.T w A) (r) :
    B.q j x (R.o r A) = B.q j x (R.o 1 A) :=
  B.op.q_o_left hj r x

lemma Qr_pad (hj : 0 < j) (r) (x : L.T w A) (y : R.T 1 A) :
    B.Qr j x (R.pad r y) = B.Qr j x y :=
  Qr_congr (B.q_pad hj ..)

lemma mild_pad (r) (y : R.T 1 A) :
    B.Mild (R.pad r y) :=
  B.right.mild_post _ (B.right.mild_via _
    (B.right.mild_ten (B.right.mild_one y) (B.right.mild_o ..)))

/-! ## Direct sum -/

section

variable {B} {z : R.T r A'}

lemma Proper.sum (m : Row.Match a.U A A') (hy : B.Proper y) (hz : B.Proper z) :
    B.Proper (R.sum y z) := by
  have h := hy.aff.sum m hz.aff
  rw [Panel.sum_o] at h
  exact h

lemma Good.sum (m : Row.Match a.U A A') (hy : B.Good y) (hz : B.Good z) :
    B.Good (R.sum y z) := by
  have h := hy.adm.sum m hz.adm
  rw [Panel.sum_o] at h
  exact h.good

lemma Good.v_sum (m : Row.Match a.U A A') (hy : B.Good y) (hz : B.Good z) :
    Row.wt a.U (A+A') * B.v (R.sum y z) = Row.wt a.U A * B.v y + Row.wt a.U A' * B.v z := by
  have h := hy.adm.d_sum m hz.adm
  rw [Panel.sum_o, Row.prop_eq_iff] at h
  exact h

end

/-! ## One-sided costs -/

lemma cost_ten_of_determinate (hj : 0 < j) (y : R.T r A) (y' : R.T r' A')
    (h : B.q j (L.o 1 A) y ≠ ⊤ ∨ B.q j (L.o 1 A') y' ≠ ⊥)
    (h' : B.q j (L.o 1 A) y ≠ ⊥ ∨ B.q j (L.o 1 A') y' ≠ ⊤) :
    B.cost j (R.ten y y') = B.cost j y * B.cost j y' := by
  unfold cost P
  rw [(Q_eq_iff hj).mpr (B.q_origin_ten hj _), Q_ten hj h h',
    Row.wt_mul, ENNReal.ofReal_mul (Row.wt_pos _ _).le]
  exact mul_mul_mul_comm ..

lemma cost_bot {j : ℝ} (hj : 0 < j) (A r) :
    B.cost j (⊥ : R.T r A) = 0 :=
  B.P_bot hj ..

lemma cost_mono {j : ℝ} {A r} (hj : 0 < j) {y z : R.T r A} :
    y ≤ z → B.cost j y ≤ B.cost j z :=
  B.P_mono hj le_rfl

lemma cost_shift {j : ℝ} {A r} (hj : 0 < j) (y : R.T r A) (s : ℝ) :
    B.cost j (R.shift y s) = B.cost j y * ENNReal.ofReal (Real.exp (s / j)) := by
  unfold cost P
  rw [B.Q_shift hj, mul_assoc]

lemma cost_via {j : ℝ} {A r r'} (hj : 0 < j) (e : Rack.Iso r r') (y : R.T r A) :
    B.cost j (R.via e y) = B.cost j y :=
  (P_eq_iff hj rfl).mpr (B.right.via hj ..)

lemma cost_pad {j : ℝ} {A} (hj : 0 < j) (r) (y : R.T 1 A) :
    B.cost j (R.pad r y) = B.cost j y :=
  (P_eq_iff hj rfl).mpr (B.q_pad hj ..)

lemma cost_ten {j : ℝ} {A r A' r'} (hj : 0 < j) {y : R.T r A} {y' : R.T r' A'} :
    B.cost j y ≠ ⊤ → B.cost j y' ≠ ⊤ →
    B.cost j (R.ten y y') = B.cost j y * B.cost j y' :=
  fun h h' => B.cost_ten_of_determinate hj y y'
    (.inl ((B.P_ne_top hj).mp h)) (.inr ((B.P_ne_top hj).mp h'))

lemma cost_spectator {j : ℝ} {A r A' r'} (hj : 0 < j) (y : R.T r A) {y' : R.T r' A'} :
    B.Q j (L.o 1 A') y' = 1 →
    B.cost j (R.ten y y') = B.cost j y * ENNReal.ofReal (Row.wt a.U A') := by
  intro h
  have hz := (B.Q_eq_one hj).mp h
  rw [B.cost_ten_of_determinate hj]
  · unfold cost P
    rw [h, mul_one]
  all_goals right; simp [hz]

lemma cost_sum {j : ℝ} {A r A'} (hj : 0 < j) (m : Row.Match a.U A A')
    (y : R.T r A) (y' : R.T r A') :
    B.cost j (R.sum y y') = B.cost j y + B.cost j y' := by
  unfold cost
  rw [← L.sum_o, Sound.sum hj m]

lemma cost_grade {j : ℝ} {A r A'} (hj : 0 < j) (m : Row.Match a.U A A')
    {y : R.T r A} {z : R.T r (A+A')} :
    R.post (Mat.inl a A A') y ≤ z →
    B.cost j y + B.cost j (R.post (Mat.snd a A A') z) ≤ B.cost j z := by
  unfold cost
  rw [← L.sum_o]
  exact fun h => B.right.grade hj m _ _ h

lemma cost_dim {j : ℝ} {A r} (hj : 0 < j) {y y' : R.T r A} (h : y ≤ y') (z : R.T r A) :
    B.cost j y + B.cost j (y' ⊔ z) ≤ B.cost j (y ⊔ z) + B.cost j y' :=
  B.P_dim hj _ h z

lemma cost_fold {j : ℝ} {A r} (hj : 0 < j) (y z : R.T r A) :
    B.cost j (y ⊔ z) ≤ B.cost j y + B.cost j z :=
  B.P_fold hj _ y z

lemma cost_post_le {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A')
    {m : Mat a A' A} (hm : m.Integral) (y : R.T r A) :
    B.cost j (R.post m y) ≤ B.cost j y := by
  unfold cost
  rw [B.right.post hj e.symm]
  exact B.P_mono hj (L.post_o 1 hm.transpose) le_rfl

lemma cost_post {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A')
    {m : Mat a A' A} {n : Mat a A A'} (hm : m.Integral) (hn : n.Integral)
    (h : n * m = 1) (y : R.T r A) :
    B.cost j (R.post m y) = B.cost j y := by
  have hle := B.cost_post_le hj e.symm hn (R.post m y)
  rw [← Panel.post_mul, h, Panel.post_one] at hle
  exact le_antisymm (B.cost_post_le hj e hm y) hle

lemma cost_act {j : ℝ} {A r A'} (hj : 0 < j) {g : Change a A A'} (hg : g.Integral)
    (y : R.T r A) :
    B.cost j (R.act g y) = B.cost j y :=
  B.cost_post hj g.matches hg.1 hg.2 g.inv_hom y

lemma cost_perm {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Iso A A') (y : R.T r A) :
    B.cost j (R.post (Mat.perm a e) y) = B.cost j y :=
  B.cost_act hj (Change.integral_perm e) y

lemma cost_inl {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A') (y : R.T r A) :
    B.cost j (R.post (Mat.inl a A A') y) = B.cost j y :=
  B.cost_post hj e.left Mat.integral_inl Mat.integral_fst Mat.fst_mul_inl y

lemma cost_inr {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A') (y : R.T r A') :
    B.cost j (R.post (Mat.inr a A A') y) = B.cost j y :=
  B.cost_post hj e.right Mat.integral_inr Mat.integral_snd Mat.snd_mul_inr y

lemma cost_ne_top {j : ℝ} {A r} (hj : 0 < j) {y : R.T r A} :
    B.Good y → B.cost j y ≠ ⊤ :=
  fun hy => hy.adm.aff.P hj

lemma cost_limit {A r} {y : R.T r A} :
    B.Good y →
    Tendsto (fun j => j * ((B.cost j y).toReal - Row.wt a.U A))
      atTop (𝓝 (Row.wt a.U A * B.v y)) :=
  fun hy => (hy.trend.tendsto_exposure.const_mul _).congr'
    (Eventually.of_forall fun _ => B.wt_exposure)

/-! ## Value and GL -/

lemma mild_act (g : Change a A A') (hy : B.Mild y) :
    B.Mild (R.act g y) :=
  B.right.mild_post _ hy

section

variable {B} {z : L.T 1 A} {s t : ℝ}

lemma Proper.afford (hy : B.Proper y) (ht : z ≤ L.shift (L.o 1 A) t) :
    B.Affordable z y :=
  ((hy.aff.op.shift t).mono le_rfl ht).op

lemma Good.admitLeft (hy : B.Good y)
    (hs : L.shift (L.o 1 A) s ≤ z) (ht : z ≤ L.shift (L.o 1 A) t) :
    B.Admissible z y :=
  ((hy.adm.op.shift s).op).of_le (B.left.mild_one _) hy.mild (hy.proper.afford ht)
    (fun hj => B.mono hj hs le_rfl)

lemma Proper.act (hy : B.Proper y) (g : Change a A A') :
    B.Proper (R.act g y) := by
  obtain ⟨_, _, _, ht⟩ := L.exists_shift_bounds_act_o 1 g.transpose
  exact (hy.afford ht).congr (fun hj => B.q_act hj ..)

lemma Good.act (hy : B.Good y) (g : Change a A A') :
    B.Good (R.act g y) := by
  obtain ⟨_, _, hs, ht⟩ := L.exists_shift_bounds_act_o 1 g.transpose
  exact ((hy.admitLeft hs ht).congr (B.left.mild_o _ _) (B.mild_act g hy.mild)
    (fun hj => B.q_act hj ..)).good

lemma gain_squeeze (hs : L.shift (L.o 1 A) s ≤ z) (ht : z ≤ L.shift (L.o 1 A) t)
    {y' : R.T r A} (hy : B.Good y) (hy' : B.Good y') (hle : y ≤ y') :
    B.d z y' - B.d z y = B.v y' - B.v y := by
  have he (u : ℝ) :
      B.d (L.shift (L.o 1 A) u) y' - B.d (L.shift (L.o 1 A) u) y = B.v y' - B.v y := by
    rw [← B.op_d, hy'.adm.op.d_shift, ← B.op_d (y := y), hy.adm.op.d_shift,
      add_sub_add_right_eq_sub]
    rfl
  have h := hy.admitLeft hs ht
  have h' := hy'.admitLeft hs ht
  exact le_antisymm
    ((B.d_mixed ht hle h (hy.adm.op.shift t).op h' (hy'.adm.op.shift t).op).trans (he t).le)
    ((he s).ge.trans (B.d_mixed hs hle (hy.adm.op.shift s).op h (hy'.adm.op.shift s).op h'))

lemma Good.v_act (hy : B.Good y) (g : Change a A A') :
    B.v (R.act g y) = B.v y + B.v (R.act g (R.o r A)) := by
  obtain ⟨_, _, hs, ht⟩ := L.exists_shift_bounds_act_o 1 g.transpose
  have ho := B.good_o r A
  have hj := hy.sup ho
  have hyj := gain_squeeze hs ht hy hj le_sup_left
  have hoj := gain_squeeze hs ht ho hj le_sup_right
  rw [B.v_o] at hoj
  have he (y : R.T r A) :
      B.v (R.act g y) = B.d (L.act g.transpose (L.o 1 A')) y :=
    d_congr (fun hj => B.q_act hj ..)
  rw [he, he]
  cash only [hyj, hoj]

end

lemma good_stable : Paint.Stable B.paint.Good where
  o := B.good_o
  act g _ hy := Good.act hy g
  via e _ hy := Good.via hy e
  ten := Good.ten
  sum m := Good.sum m

/-! ## Projections -/

section

variable {B} {y' : R.T r A'} {z : R.T r (A + A')}

lemma Proper.post (hy : B.Proper y) (e : Row.Match a.U A A')
    {m : Mat a A' A} (hm : m.Integral) :
    B.Proper (R.post m y) :=
  affordable_of_P fun hj =>
    ne_top_of_le_ne_top (hy.aff.P hj) (B.cost_post_le hj e hm y)

lemma factors_good (m : Row.Match a.U A A') (hz : B.Good z)
    (hy : B.Mild y) (hy' : B.Mild y') (py : B.Proper y) (py' : B.Proper y')
    (h : z ≤ R.sum y y') :
    B.Good y ∧ B.Good y' := by
  obtain ⟨b, hb⟩ := py.aff.upper (B.left.mild_o ..) hy
  obtain ⟨c, hc⟩ := py'.aff.upper (B.left.mild_o ..) hy'
  have hlo {j} (hj : 0 < j) :
      B.v z ≤
        Row.prop a.U A A' * B.exposure j (L.o 1 A) y +
        Row.prop a.U A' A * B.exposure j (L.o 1 A') y' := by
    rw [← py.aff.exposure_sum m py'.aff hj, Panel.sum_o]
    exact (hz.trend.le_exposure hj).trans
      (B.exposure_mono hj le_rfl h (py.sum m py').aff)
  have hp := Row.prop_pos a.U A A'
  have hp' := Row.prop_pos a.U A' A
  constructor
  · refine ⟨hy, py, (B.v z - Row.prop a.U A' A * c) / Row.prop a.U A A', ?_⟩
    filter_upwards [eventually_gt_atTop 0, hc] with j hj h
    cash only [hp, hp', hlo hj, h]
  · refine ⟨hy', py', (B.v z - Row.prop a.U A A' * b) / Row.prop a.U A' A, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hb] with j hj h
    cash only [hp, hp', hlo hj, h]

lemma Good.projections (hz : B.Good z) (m : Row.Match a.U A A') :
    B.Good (R.post (Mat.fst a A A') z) ∧ B.Good (R.post (Mat.snd a A A') z) :=
  factors_good m hz (B.right.mild_post _ hz.mild) (B.right.mild_post _ hz.mild)
    (hz.proper.post m.left.symm Mat.integral_fst) (hz.proper.post m.right.symm Mat.integral_snd)
    (R.le_sum_post _)

lemma value_face (m : Row.Match a.U A A') (hy : B.Good y) (hz : B.Good z)
    (h : R.post (Mat.inl a A A') y ≤ z) :
    Row.wt a.U A * B.v y + Row.wt a.U A' * B.v (R.post (Mat.snd a A A') z) ≤
      Row.wt a.U (A+A') * B.v z := by
  have hs := (hz.projections m).2
  refine le_of_tendsto_of_tendsto ((B.cost_limit hy).add (B.cost_limit hs)) (B.cost_limit hz) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [m.wt_add, ← mul_add, sub_add_sub_comm,
    ← ENNReal.toReal_add (B.cost_ne_top hj hy) (B.cost_ne_top hj hs)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (ENNReal.toReal_mono (B.cost_ne_top hj hz) (B.cost_grade hj m h)) _) hj.le

end

end OAI.NumberTheory.BSD.C02.Bilateral
