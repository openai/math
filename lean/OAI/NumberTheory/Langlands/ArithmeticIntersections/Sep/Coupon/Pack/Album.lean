module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Pack

/-!
Free comparisons on individual blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri

namespace Pack

variable {F S D R C I : Type} [Field F] [CharZero F]
    [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype I] [Nonempty I]
variable (p : Pack F S D R C I)

/-- Low base columns ensuring fullness. -/
def pad := (base F R D).shift (-(p.s*p.M))

/-- Core, bare plus padding only. -/
def core := p.A.cat p.pad

/-- One block on the coupon curve. -/
def plate (Y : Tri F R D (I × C)) (q : ℝ) :=
  p.A.cat ((p.pad.cat Y).shift (-q))

/-- Extra columns in the main (run) blocks. -/
def main := (p.A.orbit p.σ).shift (-(p.s*p.H))

/-- Extra columns in the visit blocks. -/
def test (g : MatIso R R) (b : ℝ) : Tri F R D (I × C) :=
  ((p.A.gate g).shift (-b)).orbit fun _ ↦ .refl _

/-- The main block actually read (no q discount). -/
def apex := p.plate p.main 0

variable (Y : Tri F R D (I × C))

theorem pad_full : p.pad.Full := (Full.base ..).shift _
theorem core_full : p.core.Full := p.pad_full.cat_right _
theorem plate_full (q : ℝ) : (p.plate Y q).Full :=
  ((p.pad_full.cat Y).shift _).cat_right _
theorem apex_full : p.apex.Full := p.plate_full ..

theorem strike_pos : 0 ≤ p.s*p.H := mul_nonneg p.fits.scale.le p.fits.strike

theorem plate_zero : p.plate Y 0 = p.A.cat (p.pad.cat Y) := by
  rw [plate, neg_zero, Tri.shift_zero]

theorem core_plate : p.core.Free (p.plate Y 0) := by
  rw [p.plate_zero]
  exact (Free.refl _).mono_cat (.left ..)

theorem tail_plate : Y.Free (p.plate Y 0) := by
  rw [p.plate_zero]
  exact (Free.right _ _).trans (.right ..)

theorem pad_base : p.pad.Free (base F R D) :=
  (Free.refl _).down (neg_nonpos.mpr p.radius.le)

theorem main_base : p.main.Free (base F R D) :=
  (Free.base (fun j ↦ p.fits.nonpos j.2) : (p.A.orbit p.σ).Free _).down
    (neg_nonpos.mpr p.strike_pos)

theorem test_base (g : MatIso R R) {b : ℝ} (hb : 0 ≤ b) :
    (p.test g b).Free (base F R D) :=
  Free.base fun j ↦ add_nonpos (p.fits.nonpos j.2) (neg_nonpos.mpr hb)

variable {Y}

theorem plate_base (h : Y.Free (base F R D)) :
    (p.plate Y 0).Free (base F R D) := by
  rw [p.plate_zero]
  exact (Free.base p.fits.nonpos).cat (p.pad_base.cat h)

/-- Paying radius lets us change tails arbitrarily. -/
theorem discount (h : Y.Free (base F R D)) {q q' : ℝ} (hq : q' + p.s*p.M ≤ q) :
    (p.plate Y q).Free (p.plate p.main q') := by
  refine Free.mono_cat (.refl _) ?_
  have h₁ : ((p.pad.cat Y).shift (-q)).Free (p.pad.shift (-q')) := by
    rw [pad, Tri.shift_shift]
    exact (p.pad_base.cat h).mono_shift (by linarith)
  exact h₁.trans ((Free.left ..).shift _)

variable (Y)

theorem finance {q q' t : ℝ} (ht : 0 ≤ t) (h : q' ≤ q + t) :
    (p.plate Y q).Free ((p.plate Y q').shift t) := by
  rw [plate, plate, shift_cat p.A, Tri.shift_shift]
  exact ((Free.refl _).up ht).mono_cat ((Free.refl _).mono_shift (by linarith))

theorem pad_gate (g : MatIso R R) : (p.pad.gate g).Free p.pad := by
  rw [pad, gate_shift]
  exact (Free.base fun _ ↦ le_rfl).shift _

theorem core_gate (g : MatIso R R) (hg : (p.A.gate g).Free p.A) :
    (p.core.gate g).Free p.core := by
  rw [core, gate_cat]
  exact hg.mono_cat (p.pad_gate g)

theorem visit_gate (g : MatIso R R) {b : ℝ} (hb : 0 ≤ b) :
    ((p.core.gate g).shift (-b)).Free (p.plate (p.test g b) 0) := by
  rw [core, gate_cat, shift_cat]
  apply Free.cat
  · refine Free.trans ?_ (p.tail_plate _)
    exact Free.orbit ((p.A.gate g).shift (-b)) (fun _ ↦ .refl _) (Classical.ofNonempty : I)
  · exact (((p.pad_gate g).down (neg_nonpos.mpr hb)).trans (.right ..)).trans
      (p.core_plate _)

private theorem visit_cost (g : MatIso R R) {t b : ℝ} (ht : t ≤ b) :
    (p.plate (p.test g b) 0).Free (p.core.cat ((p.A.gate g).shift (-t))) := by
  rw [p.plate_zero]
  apply Free.cat ((Free.left ..).trans (.left ..))
  apply Free.cat ((Free.right ..).trans (.left ..))
  unfold test
  refine Free.of_orbit fun _ ↦ ?_
  rw [move_refl]
  exact ((Free.refl _).mono_shift (neg_le_neg ht)).trans (.right ..)

private theorem moved_bare (i : I) :
    ((p.A.move (p.σ i)).shift (-(p.s*p.H))).Free p.apex :=
  ((Free.orbit p.A p.σ i).shift _).trans (p.tail_plate p.main)

private theorem moved_main (i : I) :
    (p.main.move (p.σ i)).Free p.apex := by
  let τ j := (p.σ j).trans (p.σ i)
  change ((p.A.shift (-(p.s*p.H))).orbit τ).Free _
  refine Free.of_orbit fun j ↦ ?_
  rw [move_shift]
  rcases show τ j = .refl _ ∨ ∃ a, τ j = p.σ a from p.fits.closed i j with h | ⟨a,h⟩
  · rw [h, move_refl]
    exact (Free.left ..).down (neg_nonpos.mpr p.strike_pos)
  · rw [h]
    exact p.moved_bare a

theorem apex_cap (i : I) :
    ((p.apex.move (p.σ i)).shift (-(p.s*p.H))).Free p.apex := by
  conv_lhs => rw [apex, plate_zero, move_cat, move_cat, shift_cat]
  refine (p.moved_bare i).cat (Free.down (Free.cat ?_ (p.moved_main i))
    (neg_nonpos.mpr p.strike_pos))
  rw [← gate_ofEquiv]
  exact ((p.pad_gate _).trans (.right ..)).trans (p.core_plate p.main)

theorem test_price (g : MatIso R R) {t b : ℝ} (ht : t ≤ b) :
    p.u.val p.fmt (p.plate (p.test g b) 0) ≤
      p.u.val p.fmt p.core + p.u.val p.fmt (p.A.cat ((p.A.gate g).shift (-t))) + 4*p.k := by
  refine (p.desk.mono (p.plate_full _ _).sound (p.visit_cost g ht)).trans ?_
  have h := p.desk.tree p.core_full.sound p.fits.sound ((p.A.gate g).shift (-t))
  rw [p.fits.zero, add_zero] at h
  apply h.trans
  gcongr
  exact p.desk.mono (p.core_full.sound.cat _) (Free.cat (.refl _) (.left ..))

theorem core_nonneg : 0 ≤ p.u.val p.fmt p.core :=
  p.fits.zero ▸ p.desk.left p.fits.sound p.pad

theorem main_ray (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    p.u.val p.fmt (p.plate p.main (p.s * (1/a - 2))) ≤ p.s*(p.δ^2*a^4) :=
  p.fits.ray a ha

theorem apex_price : p.u.val p.fmt p.apex ≤ p.s * p.δ := by
  have h := p.main_ray (1/2) ⟨by norm_num, by norm_num⟩
  rw [show p.s * (1 / (1 / 2) - 2) = 0 by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [p.size.delta, p.size.delta_le]) p.fits.scale.le)

/-!
The coupon and its fourth-power tail bound. Power pressure comparison.
-/

def tail : p.Labels → Tri F R D (I × C) :=
  Sum.elim (fun v ↦ p.test (v.1.elim (.refl _) Subtype.val) (p.strike v.2)) (fun _ ↦ p.main)

def tray (q : ℝ) (i : p.Labels) := p.plate (p.tail i) q

/-- Coupon (with extra columns discounted by q). -/
def album (q : ℝ) := band (p.tray q)

theorem tail_base (i : p.Labels) : (p.tail i).Free (base F R D) := by
  cases i with
  | inl v => exact p.test_base _ (p.strike_nonneg _)
  | inr _ => exact p.main_base

theorem tray_full (q : ℝ) (i : p.Labels) : (p.tray q i).Full := p.plate_full ..

theorem album_full (q : ℝ) : (p.album q).Full := band_full (p.tray_full q)

private theorem bare (q : ℝ) : (p.A.reps p.Labels).Free (p.album q) := by
  rw [← band_const]
  exact band_free fun _ ↦ .left ..

/-- A bound useful in the far tail. -/
private theorem tail_le {q q' : ℝ} (h : q' + p.s*p.M ≤ q) :
    p.u.val p.fmt (p.album q) ≤ p.u.val p.fmt (p.plate p.main q') := by
  rw [← p.desk.law.reps _ (p.plate_full _ _).sound p.Labels, ← band_const]
  exact p.desk.mono (p.album_full q).sound
    (band_free fun i ↦ p.discount (p.tail_base i) h)

/-- A bound useful with not-so-large discounts. -/
private theorem sparse (q : ℝ) :
    p.u.val p.fmt (p.album q) ≤
      p.u.val p.fmt (p.plate p.main q) + share p.split * (p.s*p.M + p.tax) := by
  let Y := p.plate p.main q
  have hy : Y.Sound := (p.plate_full _ _).sound
  have l : p.u.val p.fmt (band (p.tray q ∘ p.split ∘ Sum.inl)) ≤
      p.u.val p.fmt Y + p.s*p.M := by
    rw [← p.desk.shift hy, ← p.desk.law.reps _ (hy.shift _) p.Visits, ← band_const]
    refine p.desk.mono (band_full (fun _ ↦ p.tray_full q _)).sound (band_free fun i ↦ ?_)
    exact (p.discount (p.tail_base _) (q' := q - p.s*p.M) (by linarith)).trans
      (p.finance _ p.radius.le (by linarith))
  have r : p.u.val p.fmt (band (p.tray q ∘ p.split ∘ Sum.inr)) = p.u.val p.fmt Y := by
    change p.u.val p.fmt (band (fun _ : p.Run ↦ Y)) = _
    rw [band_const, p.desk.law.reps _ hy]
  refine (p.desk.split (p.tray_full q) p.split).trans ?_
  rw [r]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left l _) (share.pos _).le) _).trans ?_
  unfold tax Y
  exact le_of_eq (by ring)

private theorem album_ray (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    p.u.val p.fmt (p.album (p.s * (1/a - 2))) ≤ p.s * ((4*p.δ)^2 * a^4) := by
  have hs := p.fits.scale
  rcases le_total (1/a) (2*p.M) with h|h
  · refine (p.sparse _).trans ((add_le_add (p.main_ray a ha) (p.rare_fee ha.1 h)).trans ?_)
    linarith only [show 0 ≤ p.s * (p.δ^2 * a^4) by positivity]
  · have hb : 2*a ∈ Set.Ioc (0:ℝ) 1 :=
      ⟨mul_pos (by norm_num) ha.1, (le_div_iff₀ ha.1).mp (by linarith [p.m_one])⟩
    have ht : p.s * (1 / (2*a) - 2) + p.s * p.M ≤ p.s * (1/a - 2) := by
      rw [← mul_add, mul_comm 2 a, ← div_div]
      exact mul_le_mul_of_nonneg_left (by linarith) hs.le
    exact (p.tail_le ht).trans ((p.main_ray _ hb).trans (by apply le_of_eq; ring))

private def flag (c : p.Labels × (C ⊕ (R × D) ⊕ (I × C))) : ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) c.2

private theorem binary (c) : p.flag c = 0 ∨ p.flag c = 1 := by
  rcases c with ⟨_, _|_⟩
  · exact .inl rfl
  · exact .inr rfl

private theorem linear (q r : ℝ) :
    (p.album q).bump (fun c ↦ (q-r) * p.flag c) = p.album r := by
  unfold album
  rw [bump_band]
  congr 1
  funext i
  refine Tri.ext rfl ?_
  funext c
  cases c with
  | inl c =>
    change p.A.score c + (q-r)*0 = p.A.score c
    ring
  | inr c =>
    let x := (p.pad.cat (p.tail i)).score c
    change x + -q + (q-r)*1 = x + -r
    ring

def lifted (τ : Equiv.Perm R) := (Equiv.refl p.Labels).prodCongr τ

theorem comparison (J : Type) [Fintype J] [Nonempty J] [DecidableEq J]
    (τ : Equiv.Perm R) (t : ℝ) :
    press p.u p.fmt J p.A τ t ≤
      press p.u p.fmt J (p.album 0) (p.lifted τ) t +
        p.s * √(Fintype.card J) * (400 * p.δ) := by
  rw [← p.desk.press_reps p.Labels J p.fits.sound]
  have z := (p.desk.law.reps _ p.fits.sound p.Labels).trans p.fits.zero
  have hd := p.size.delta
  refine (p.desk.curve J (p.fits.sound.reps _) z p.bare p.flag p.binary p.linear
    p.fits.scale ?_ p.album_ray (p.lifted τ) t).trans ?_
  · positivity

  · have hj : (1 : ℝ) ≤ √(Fintype.card J) :=
      one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := J))
    have hj₀ := zero_le_one.trans hj
    have h := mul_nonneg hj₀ (mul_nonneg p.fits.scale.le hd.le)
    linarith only [h, mul_le_mul_of_nonneg_left p.size.delta_le h,
      mul_le_mul_of_nonneg_left (p.k_tax.trans p.tax_le) hj₀,
      mul_le_mul_of_nonneg_right hj p.desk.nonneg]

end Pack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
