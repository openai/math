/-
Compare Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber.
Boilerplate for sup_apply and inf_apply.

Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import OAI.NumberTheory.Beal.JetBounds.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Profile MeasureTheory Filter

variable {p : Nat.Primes}
variable {b : Budget p} {D D' : Band} {t r : ℝ}

theorem prime_gt (p : Nat.Primes) : (1 : ℝ) < p.val := by
  exact_mod_cast p.prop.one_lt

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (prime_gt _)

theorem Period.len (h : Period p D) : D.len = Real.log p.val := by
  rw [Band.len, h, mul_div_cancel_right₀ _ D.pos.ne']

namespace Strip

variable {f g k : Strip b}

theorem ext_pos (h : ∀ r, 0 < r → f r = g r) : f = g := by
  refine Strip.ext (funext fun r => ?_)
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem nonneg (g : Strip b) (r) : 0 ≤ g r := by
  rcases lt_or_ge 0 r with hr | hr
  · exact g.win.le hr
  · exact (g.off hr).ge

theorem measurable (g : Strip b) : Measurable g :=
  g.win.measurable

/-! ## Support and energy -/

/-- Supported on a band. -/
def On (g : Strip b) (D : Band) : Prop :=
  ∀ ⦃r⦄, r ∉ D → g r = 0

theorem on_of_pos (h : ∀ r, 0 < r → r ∉ D → g r = 0) : g.On D :=
  fun {r} hr => (lt_or_ge 0 r).elim (fun hp => h r hp hr) g.off

theorem On.mono (h : g.On D) (hle : D ≤ D') : g.On D' :=
  fun _ hr => h (mt (@hle _) hr)

theorem exists_on (g : Strip b) : ∃ D, g.On D := by
  obtain ⟨l, u, hl, hlu, hu⟩ := g.win.band.compactRange
  refine ⟨⟨l, u+1, hl, hlu.trans (lt_add_one _)⟩, on_of_pos fun r hr hd => ?_⟩
  by_contra h
  have hm := hu (a := r) ⟨hr, h⟩
  exact hd ⟨hm.1, hm.2.trans_lt (lt_add_one _)⟩

/-- Height bound. -/
def Ceil (g : Strip b) (t : ℝ) : Prop := ∀ r, 0 < r → g r ≤ t

theorem Ceil.nonneg (h : g.Ceil t) : 0 ≤ t :=
  (g.nonneg 1).trans (h _ one_pos)

theorem Ceil.mono {u : ℝ} (h : g.Ceil t) (hle : t ≤ u) : g.Ceil u :=
  fun r hr => (h r hr).trans hle

theorem Low.mono {E E' : ℝ} (h : g.Low E) (hle : E ≤ E') : g.Low E' :=
  fun r hr => (h r hr).trans hle

theorem On.low (h : g.On D) (hc : g.Ceil t) : g.Low (D.hi * t) := by
  intro r hr
  by_cases hd : r ∈ D
  · exact mul_le_mul hd.2.le (hc r hr) (g.nonneg _) D.hi_pos.le
  · rw [h hd, mul_zero]
    exact mul_nonneg D.hi_pos.le hc.nonneg

theorem Flat.onBand (h : g.Flat D t) : g.On D :=
  on_of_pos fun r hr hd => (h.2 r hr).trans (D.up_of_notMem _ _ hd)

theorem Flat.of_mem (h : g.Flat D t) (hr : r ∈ D) : g r = t := by
  rw [h.2 r (D.mem_pos hr), D.up_of_mem _ _ hr, max_eq_right h.1]

theorem Flat.ceil (h : g.Flat D t) : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  · exact (h.of_mem hd).le
  · exact (h.onBand hd).le.trans h.1

/-! ## Lattice -/

instance : PartialOrder (Strip b) :=
  PartialOrder.lift val (fun _ _ => Strip.ext)

theorem le_def : f ≤ g ↔ ∀ r, f r ≤ g r := .rfl

theorem le_of_pos (h : ∀ r, 0 < r → f r ≤ g r) : f ≤ g := by
  refine le_def.mpr fun r => ?_
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem Ceil.of_le (h : g.Ceil t) (hle : f ≤ g) : f.Ceil t :=
  fun r hr => (hle r).trans (h r hr)

theorem On.of_le (h : g.On D) (hle : f ≤ g) : f.On D :=
  fun {r} hr => ((hle r).trans_eq (h hr)).antisymm (f.nonneg r)

instance : OrderBot (Strip b) where
  bot := ⟨fun _ => 0, Window.const 0,
          fun _ => by simpa using b.pos.le, fun _ => rfl⟩
  bot_le g := g.nonneg

@[simp] theorem bot_apply (r : ℝ) : (⊥ : Strip b) r = 0 := rfl

instance : Max (Strip b) where
  max f g :=
    ⟨fun r => max (f r) (g r), f.win.sup g.win, by
      intro r hr
      rw [mul_max_of_nonneg _ _ hr.le]
      exact max_le (f.low hr) (g.low hr),
    fun hr => by rw [f.off hr, g.off hr, max_self]⟩

instance : Min (Strip b) where
  min f g :=
    ⟨fun r => min (f r) (g r), f.win.inf g.win,
      fun hr => (mul_le_mul_of_nonneg_left (min_le_left ..) hr.le).trans (f.low hr),
      fun hr => by rw [f.off hr, g.off hr, min_self]⟩

instance : Lattice (Strip b) :=
  Function.Injective.lattice val (fun _ _ => Strip.ext)
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem sup_apply (f g : Strip b) (r : ℝ) :
    (f ⊔ g) r = max (f r) (g r) := rfl

@[simp] theorem inf_apply (f g : Strip b) (r : ℝ) :
    (f ⊓ g) r = min (f r) (g r) := rfl

theorem On.sup (h : f.On D) (h' : g.On D) : (f ⊔ g).On D :=
  fun _ hr => by rw [sup_apply, h hr, h' hr, max_self]

theorem disjoint_iff : Disjoint f g ↔ ∀ r, f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le, le_def]
  exact forall_congr' fun r => by
    rw [inf_apply, bot_apply, min_le_iff, (f.nonneg r).ge_iff_eq',
      (g.nonneg r).ge_iff_eq']

theorem On.disjoint (h : f.On D) (h' : g.On D')
    (hd : Disjoint (D : Set ℝ) (D' : Set ℝ)) : Disjoint f g := by
  refine disjoint_iff.mpr fun r => ?_
  by_cases hr : r ∈ D
  · exact .inr (h' (Set.disjoint_left.mp hd hr))
  · exact .inl (h hr)

/-! ## Operations -/

/-- Construct from a window profile, enforcing the energy budget. -/
def clip (b : Budget p) (φ : ℝ → ℝ) (hφ : Window 0 φ) : Strip b where
  val r := if 0 < r then min (φ r) (b.energy / r) else 0
  win := hφ.of_le
    (Measurable.ite measurableSet_Ioi
      (hφ.measurable.min (measurable_const.div measurable_id')) measurable_const)
    (fun r hr => by
      rw [ite_eq_left hr]
      exact le_min (hφ.le hr) (div_nonneg b.pos.le hr.le))
    (fun r hr => by rw [ite_eq_left hr]; exact min_le_left ..)
  low hr := by rw [ite_eq_left hr, ← le_div_iff₀' hr]; exact min_le_right ..
  off hr := ite_eq_right hr.not_gt

theorem clip_apply {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r) :
    clip b φ hφ r = min (φ r) (b.energy / r) := ite_eq_left hr

theorem clip_of_low {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r)
    (h : r * φ r ≤ b.energy) :
    clip b φ hφ r = φ r := by
  rw [clip_apply hr, min_eq_left ((le_div_iff₀' hr).mpr h)]

/-- Rectangle on a band, with clipping. -/
def rect (b : Budget p) (D : Band) (t : ℝ) : Strip b :=
  clip b (D.up 0 t) (D.window_up ..)

theorem le_rect (ht : 0 ≤ t) :
    g ≤ rect b D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  · intro h
    have le (r) (hr : 0 < r) : g r ≤ D.up 0 t r :=
      (h r).trans (by rw [rect, clip_apply hr]; exact min_le_left ..)
    constructor
    · refine on_of_pos fun r hr hd =>
        ((le r hr).trans_eq (D.up_of_notMem _ _ hd)).antisymm (g.nonneg r)
    · intro r hr
      refine (le r hr).trans ?_
      by_cases hd : r ∈ D
      · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      · rwa [D.up_of_notMem _ _ hd]
  · rintro ⟨ho, hc⟩
    refine le_of_pos fun r hr => ?_
    rw [rect, clip_apply hr]
    refine le_min ?_ ((le_div_iff₀' hr).mpr (g.low hr))
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      exact hc r hr
    · rw [D.up_of_notMem _ _ hd, ho hd]

theorem rect_flat (ht : 0 ≤ t) (he : D.hi * t ≤ b.energy) :
    (rect b D t).Flat D t := by
  refine ⟨ht, fun r hr => clip_of_low hr ?_⟩
  by_cases hd : r ∈ D
  · rw [D.up_of_mem _ _ hd, max_eq_right ht]
    exact (mul_le_mul_of_nonneg_right hd.2.le ht).trans he
  · rw [D.up_of_notMem _ _ hd, mul_zero]
    exact b.pos.le

/-- Lower a strip measurably. -/
def lower (g : Strip b) (φ : ℝ → ℝ) (hm : Measurable φ)
    (h : ∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ g r)
    (ho : ∀ r, r ≤ 0 → φ r = 0) : Strip b where
  val := φ
  win := g.win.of_le hm (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  low {r} hr := (mul_le_mul_of_nonneg_left (h r hr).2 hr.le).trans (g.low hr)
  off := ho _

/-- Decrease height by t (if positive). -/
def cool (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max t 0))
    (measurable_const.max (g.measurable.sub measurable_const))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem cool_apply (g : Strip b) (ht : 0 ≤ t) (r : ℝ) :
    g.cool t r = max 0 (g r - t) := by
  simp [cool, lower, max_eq_left ht]

/-- Decrease energy by t (if positive). -/
def tilt (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max (t/r) 0))
    (measurable_const.max (g.measurable.sub
      ((measurable_const.div measurable_id').max measurable_const)))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem tilt_apply (g : Strip b) (ht : 0 ≤ t) (hr : 0 < r) :
    g.tilt t r = max 0 (g r - t/r) := by
  simp [tilt, lower, max_eq_left (div_nonneg ht hr.le)]

theorem tilt_le (g : Strip b) (t : ℝ) : g.tilt t ≤ g :=
  fun r => max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))

@[simp] theorem tilt_zero (g : Strip b) : g.tilt 0 = g := by
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g le_rfl hr, zero_div, sub_zero, max_eq_right (g.nonneg _)]

theorem tilt_eq_bot (h : g.Low t) : g.tilt t = ⊥ := by
  have ht : 0 ≤ t := (mul_nonneg zero_le_one (g.nonneg 1)).trans (h 1 one_pos)
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g ht hr, bot_apply, max_eq_left_iff, sub_nonpos, le_div_iff₀' hr]
  exact h r hr

/-! ## Partitions -/

def cut (g : Strip b) (D : Band) : Strip b :=
  g.lower ((D : Set ℝ).indicator g) (g.measurable.indicator D.measurableSet)
    (fun r _ => by
      by_cases hd : r ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hd]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem hd]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => Set.indicator_of_notMem (fun hd => hr.not_gt (D.mem_pos hd)) _)

theorem cut_on (g : Strip b) (D : Band) : (g.cut D).On D :=
  fun _ hd => Set.indicator_of_notMem hd _

theorem cut_of_mem (g : Strip b) (hr : r ∈ D) : g.cut D r = g r :=
  Set.indicator_of_mem (show r ∈ (D : Set ℝ) from hr) _

theorem cut_le (g : Strip b) (D : Band) : g.cut D ≤ g := by
  intro r
  by_cases hd : r ∈ D
  · exact (g.cut_of_mem hd).le
  · exact (g.cut_on D hd).trans_le (g.nonneg _)

/-- Supported on a fundamental period. -/
def Simple (g : Strip b) : Prop := ∃ D, Period p D ∧ g.On D

def period (p : Nat.Primes) (l : ℝ) (hl : 0 < l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl (prime_gt _)⟩

theorem On.simple (h : g.On D) (hD : D.hi ≤ p.val * D.lo) : g.Simple :=
  ⟨period p _ D.pos, rfl, h.mono (by exact Band.le_iff.mpr ⟨le_rfl, hD⟩)⟩

/-- Reduce a property respecting disjoint joins to simple support. -/
theorem induction_simple {motive : Strip b → Prop}
    (base : ∀ g : Strip b, g.Simple → motive g)
    (step : ∀ f g, Disjoint f g → motive f → motive g → motive (f ⊔ g))
    (g : Strip b) : motive g := by
  obtain ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D.hi / D.lo) (prime_gt p)
  rw [div_lt_iff₀ D.pos] at hn
  induction n generalizing D g with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm D.lt hn).elim
  | succ n ih =>
    rcases le_or_gt D.hi (p.val * D.lo) with h | h
    · exact base g (hg.simple h)
    let A := period p _ D.pos
    let B : Band := ⟨A.hi, D.hi, A.hi_pos, h⟩
    have he : g = g.cut A ⊔ g.cut B := by
      refine le_antisymm (fun r => ?_) (sup_le (cut_le _ _) (cut_le _ _))
      by_cases hd : r ∈ D
      · rw [sup_apply]
        rcases lt_or_ge r A.hi with hl | hr
        · exact le_max_of_le_left (g.cut_of_mem (D := A) ⟨hd.1, hl⟩).ge
        · exact le_max_of_le_right (g.cut_of_mem (D := B) ⟨hr, hd.2⟩).ge
      · exact (hg hd).trans_le (nonneg ..)
    rw [he]
    refine step _ _ ?_ (base _ ⟨A, rfl, cut_on _ _⟩) (ih _ _ (cut_on _ _) ?_)
    · exact (g.cut_on A).disjoint (g.cut_on B) <|
        Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
    · rwa [pow_succ, mul_assoc] at hn

/-! ## Area -/

theorem integral (g : Strip b) : Integrable g logHaar := by
  simpa only [sub_zero] using g.win.logIntegrable

@[simp] theorem area_bot : area (⊥ : Strip b) = 0 :=
  integral_zero _ _

theorem Chord.area (h : Chord t f g k) :
    k.area = (1-t) * f.area + t * g.area := by
  unfold Strip.area
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f.integral.const_mul _) (g.integral.const_mul _)]
  exact integral_congr_ae (logHaar_ae_pos.mono h.2)

theorem Flat.area (h : g.Flat D t) : g.area = D.len * t := by
  have he := D.integral_up 0 t
  simp only [sub_zero, max_eq_right h.1] at he
  exact (integral_congr_ae (logHaar_ae_pos.mono h.2)).trans he

theorem area_sup (h : Disjoint f g) : (f ⊔ g).area = f.area + g.area := by
  rw [area, area, area, ← integral_add f.integral g.integral]
  refine congrArg (fun l : ℝ → ℝ => ∫ r, l r ∂logHaar) <| funext fun r => ?_
  rw [sup_apply]
  rcases disjoint_iff.mp h r with hr | hr
  · rw [hr, zero_add, max_eq_right (g.nonneg _)]
  · rw [hr, add_zero, max_eq_left (f.nonneg _)]

/-! ## Interpolating with a complement -/

/-- Blend to a tiny rectangle. -/
theorem reflect (h : g.On D) {E : ℝ} (hE : 0 < E) :
    ∃ (f k : Strip b) (t u : ℝ), f.On D ∧ 0 < t ∧ Chord t f g k ∧
      k.Flat D u ∧ k.Low E := by
  let v := min E b.energy / D.hi
  have hv : 0 < v := div_pos (lt_min hE b.pos) D.hi_pos
  have ⟨hvE, hvb⟩ : D.hi * v ≤ E ∧ D.hi * v ≤ b.energy := by
    rw [← le_min_iff, mul_div_cancel₀ _ D.hi_pos.ne']
  let r := rect b D v
  have hr : r.Flat D v := rect_flat hv.le hvb
  obtain ⟨M, hM⟩ := g.win.bdd
  let a := v / max M 1
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  have ha : 0 < a := div_pos hv hm
  have ha1 : 0 < 1 + a := add_pos one_pos ha
  have ag (x : ℝ) (hx : 0 < x) : a * g x ≤ r x := by
    by_cases hd : x ∈ D
    · rw [hr.of_mem hd]
      refine (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) ha.le).trans_eq ?_
      exact div_mul_cancel₀ _ hm.ne'
    · rw [h hd, mul_zero, hr.onBand hd]
  let f := r.lower (fun x => r x - a * g x)
    (r.measurable.sub (measurable_const.mul g.measurable))
    (fun x hx => ⟨sub_nonneg.mpr (ag x hx),
      sub_le_self _ (mul_nonneg ha.le (g.nonneg _))⟩)
    (fun _ hx => by rw [r.off hx, g.off hx, mul_zero, sub_zero])
  have hf : f.On D :=
    hr.onBand.of_le (fun _ => sub_le_self _ (mul_nonneg ha.le (g.nonneg _)))
  let k := r.lower (fun x => r x / (1+a))
    (r.measurable.div_const _)
    (fun x _ => ⟨div_nonneg (r.nonneg _) ha1.le,
      div_le_self (r.nonneg _) (le_add_of_nonneg_right ha.le)⟩)
    (fun _ hx => by rw [r.off hx, zero_div])
  let t := a / (1+a)
  have ht : 0 < t := div_pos ha ha1
  refine ⟨f, k, t, v / (1+a), hf, ht, ⟨⟨ht.le, (div_le_one ha1).mpr
    (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩, ⟨(div_pos hv ha1).le, ?_⟩, ?_⟩
  · intro x _
    change r x / _ = (_ - a / _) * (r x - a * g x) + a / _ * g x
    field_simp
    ring
  · intro x _
    change r x / _ = _
    by_cases hd : x ∈ D
    · rw [D.up_of_mem _ _ hd, hr.of_mem hd, max_eq_right (div_pos hv ha1).le]
    · rw [D.up_of_notMem _ _ hd, hr.onBand hd, zero_div]
  · intro x hx
    refine le_trans ?_ ((hr.onBand.low hr.ceil).mono hvE x hx)
    exact mul_le_mul_of_nonneg_left
      (div_le_self (r.nonneg x) (le_add_of_nonneg_right ha.le)) hx.le

end Strip
end OAI.NumberTheory.Beal.Jets
