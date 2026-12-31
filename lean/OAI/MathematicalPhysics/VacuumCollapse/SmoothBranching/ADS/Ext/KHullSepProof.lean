module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Separation and expansion for hulls

Proof of `Hull.SepTheory`. We use the Fourier theory to separate smooth shapes
into exponentials. Though there can be price losses in such an argument,
they won't figure in the statement and we can iterate through nonlinear
interactions without new losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

-- For internal theorems, allow the full context of contract dependencies.

set_option linter.unusedSectionVars false

noncomputable section

namespace SepImpl
open scoped FastAdd
open ZoomCalc Hull Filter

variable [Zoom] [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [FourierTheory]
variable {β X R Y S : Type}
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
variable {P : (β → X → KC) → Prop} {f : β → X → KC}

/-! ## Integrating with local support conditions -/

def cell (p : ℝ) : MeasureZ X := boxZ (Cart.const (-(mon p))) (Cart.const (mon p))
def gridBox (p : ℝ) : MeasureZ X := gridBoxZ (Cart.const (-(mon p))) (Cart.const (mon p))

local instance (p : ℝ) : (cell (X := X) p).Finite := by unfold cell; infer_instance
local instance (p : ℝ) : (gridBox (X := X) p).Finite := by unfold gridBox; infer_instance

theorem bound_box {x : X} {p q : ℝ} (hp : p < q) (hx : Price q x) :
    Cart.LE (Cart.const (-(mon p))) x ∧ Cart.LE x (Cart.const (mon p)) := by
  have e (i) := abs_le.mp (((Cart.price_iff.mp hx i).high hp).abs_lt_mon.le)
  exact ⟨fun i => by rw [Cart.coord_const]; exact (e i).1,
    fun i => by rw [Cart.coord_const]; exact (e i).2⟩

theorem cell_mem {x : X} {p q : ℝ} (hp : p < q) (hx : Price q x) : x ∈ (cell p).set :=
  let h := bound_box hp hx
  fun i => Set.Icc_subset_uIcc ⟨h.1 i, h.2 i⟩

theorem volume (s : Stable P) {F : β → X → Y → KC}
    (hl : ∀ b, Lifts (Function.uncurry (F b)))
    (hs : ∀ b p, ∃ q, ∀ x, Price p x → ∀ y, F b x y ≠ 0 → Price q y)
    (h : ∀ y, P (fun b x => F b x y)) : P (fun b x => ∫ᶻ y, F b x y) := by
  refine s.limNet (l := atBot) ?_ fun r =>
    s.integral (μ:=cell r) (fun b => .post (.pair (.snd .id) (.fst .id)) (hl b)) (fun y _ => h y)
  intro b p q
  obtain ⟨t, ht⟩ := hs b q
  refine (eventually_lt_atBot t).mono fun r hr x hx => ?_
  have e : integralZ volumeZ (F b x) = integralZ (cell r) (F b x) :=
    volumeZ_eq_boxZ (.post (f := fun y => (x, y)) (.pair (.const _) .id) (hl b))
      ((bound_box (X := Y) hr .zero).elim fun h k i => (h i).trans (k i))
      (fun y hy => cell_mem hr (ht _ hx y hy))
  beta_reduce
  rw [e, sub_self]
  exact .zero

theorem lattice (s : Stable P) {F : β → X → Y → KC}
    (hl : ∀ b, LiftsOn (Function.uncurry (F b)) {z | CartInt z.2})
    (hs : ∀ b p, ∃ q, ∀ x, Price p x → ∀ y, CartInt y → F b x y ≠ 0 → Price q y)
    (h : ∀ y, CartInt y → P (fun b x => F b x y)) : P (fun b x => ∫ᶻ y, F b x y ∂gridZ) := by
  refine s.limNet (l := atBot) ?_ fun r =>
    s.integral (μ:=gridBox r) (fun b =>
      (hl b).comp (.pair (.snd .id) (.fst .id)) fun _ hz => hz.1.1) (fun y hy => h y hy.1)
  intro b p q
  obtain ⟨t, ht⟩ := hs b q
  refine (eventually_lt_atBot t).mono fun r hr x hx => ?_
  have e : integralZ gridZ (F b x) = integralZ (gridBox r) (F b x) :=
    gridZ_eq_gridBoxZ ((hl b).comp (f := fun y => (x, y)) (.pair (.const _) .id) (fun _ hy => hy))
      (fun y hy hn => ⟨hy, bound_box hr (ht _ hx y hy hn)⟩)
  beta_reduce
  rw [e, sub_self]
  exact .zero

theorem of_eq {g} (h : P f) (e : ∀ b x, f b x = g b x) : P g :=
  (show f = g from funext fun b => funext (e b)) ▸ h

theorem mul_integral {I : Type} (z : KC) (μ : MeasureZ I) (u : I → KC) :
    z * integralZ μ u = ∫ᶻ i, z * u i ∂μ :=
  map_integralZ μ u (LinearMap.mul K KC z)

/-! ## Separation by exponentials -/

variable {u : β → X → Y} {χ : Y → KC} {w : ℝ}

theorem pair_lifts {a b : X → Y} {t} (ha : LiftsOn a t) (hb : LiftsOn b t) :
    LiftsOn (fun x => pairZ (a x) (b x)) t := by
  let := Fintype.ofFinite (Cart.Index Y)
  simp only [pairZ_eq]
  exact .sum fun i _ => (ha.coord.apply i).mul (hb.coord.apply i)

theorem coeff (s : Stable P) (z : KC) {W : β → X → KC}
    (h : z ≠ 0 → P (fun b x => f b x * W b x)) :
    P (fun b x => f b x * (W b x • z)) := by
  by_cases e : z = 0
  · exact of_eq s.zero (fun _ _ => by rw [e, smul_zero, mul_zero]; rfl)
  exact of_eq (s.smul z (h e)) fun b x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_comm z, mul_assoc]

theorem separate_periodic (s : Stable P) (hu : ∀ b, Lifts (u b))
    (hc : UniformZ w χ) (hp : PeriodicZ χ)
    (h : ∀ k, CartInt k → Price (-w) k → P (fun b x => f b x * waveZ k (u b x))) :
    P (fun b x => f b x * χ (u b x)) := by
  have support := (hol_iff_fourierCoeffZ hc.lifts hp).mp hc.hol
  have pf : P f := by simpa only [waveZ_zero_left, mul_one] using h 0 .zero .zero
  rw [← synthZ_fourierCoeffZ hc.lifts hp ⟨_, support⟩]
  simp only [synthZ_apply, mul_integral]
  apply lattice s
  · intro b
    exact .mul (.post (.fst .id) (s.good pf b))
      (.mul (pair_lifts (.snd .id) (.post (.fst .id) (hu b))).wave
        (.post (.snd .id) (lifts_fourierCoeffZ hc.lifts)))
  · exact fun _ _ => ⟨-w, fun _ _ k hk hn => support k hk fun e => hn (by rw [e, smul_zero, mul_zero])⟩
  · exact fun k hk => coeff s _ fun hn => h k hk (support k hk hn)

def Test (P : (β → X → KC) → Prop) (w : ℝ) (f : β → X → KC) (u : β → X → Y) :=
  ∀ ξ, Price (-w) ξ → P (fun b x => f b x * KC.phase (pairZ ξ (u b x)))

theorem Test.mem (h : Test P w f u) : P f := by
  simpa only [pairZ_zero_left, KC.phase_zero, mul_one] using h 0 .zero

theorem separate_compact (s : Stable P) (hu : ∀ b, Lifts (u b))
    (hc : UniformZ w χ) (hs : BoundSupportZ χ) (h : Test P w f u) :
    P (fun b x => f b x * χ (u b x)) := by
  have support := (hol_iff_fourierZ hc.lifts hs).mp hc.hol
  rw [← fourierInvZ_fourierZ hc.lifts hs ⟨_, support⟩]
  have pv : P (fun b x => ∫ᶻ ξ,
      f b x * (KC.phase (pairZ (u b x) ξ) • fourierZ χ ξ)) := by
    apply volume s
    · intro b
      exact .mul (.post (.fst .id) (s.good h.mem b))
        (.mul (pair_lifts (.post (.fst .id) (hu b)) (.snd .id)).phase
          (.post (.snd .id) (lifts_fourierZ hc.lifts hs)))
    · exact fun _ _ => ⟨-w, fun _ _ ξ hn => support ξ fun e => hn (by rw [e, smul_zero, mul_zero])⟩
    · exact fun ξ => coeff s _ fun hn =>
        of_eq (h ξ (support ξ hn)) fun b x => by rw [pairZ_comm]
  refine of_eq (s.smul (fourierScale Y) pv) fun b x => ?_
  simp only [Pi.smul_apply, fourierInvZ_apply]
  rw [← mul_integral, KC.smul_def, smul_eq_mul, mul_left_comm]

/-! ### Smooth cutoffs -/

def halfDisk (t : K) : KC := K.smoothTransition (2 - 2*t)

theorem uniform_halfDisk : UniformZ 0 halfDisk where
  lifts := .ofK (.smoothTransition (.sub (.const _) (.mul (.const _) .id)))
  hol x := by
    have h : Hol (fun t => K.smoothTransition (2 - 2*t)) (disc 0 x) := by
      refine (hol_smoothTransition (2 - 2*x)).comp
        (.sub (.const _) (.mul (.const _) .id)) fun t ht => ?_
      have e := (Price.ofNat 2).mul_high (mem_disc.mp ht)
      rw [zero_add] at e
      rw [mem_disc]
      convert e.neg using 1
      ring
    exact fun _ g r => (h g r).ofK

theorem disk_add (t : K) : disk t = halfDisk t + halfDisk (-t) - 1 := by
  simp only [disk, halfDisk, mul_neg, sub_neg_eq_add]
  rcases le_total t 0 with h|h
  · rw [K.smoothTransition.one_of_one_le (a := 2-2*t) (by linarith only [h]),
      one_mul, KC.ofK_one]
    abel
  · rw [K.smoothTransition.one_of_one_le (a := 2+2*t) (by linarith only [h]),
      mul_one, KC.ofK_one, add_sub_cancel_right]

theorem disk_price (t : K) : Price 0 (disk t) := by
  rw [disk_add]
  exact (((Price.smoothTransition _).ofK).add (Price.smoothTransition _).ofK).sub .one

theorem uniform_disk : UniformZ 0 disk := by
  rw [funext disk_add]
  have h := uniform_halfDisk
  refine ⟨.sub (.add h.lifts (.post (.neg .id) h.lifts)) (.const _), fun x => ?_⟩
  refine .sub (.add (h.hol x) ((h.hol (-x)).comp (.neg .id) fun t ht => ?_)) (.const _)
  have e := (mem_disc.mp ht).neg
  rw [mem_disc]
  convert e using 1
  abel

/-- Truncate to a box with a smooth cutoff. -/
theorem cap_exists {r : K} (hr : 0 < r) (hl : Low w r) :
    ∃ cap : Y → KC, UniformZ w cap ∧
      (∀ y, Price 0 (cap y)) ∧
      (∀ y, cap y ≠ 0 → Cart.size y ≤ r) ∧
      (∀ y, 2 * Cart.size y ≤ r → cap y = 1) := by
  classical
  let := Fintype.ofFinite (Cart.Index Y)
  let d (i : Cart.Index Y) (y : Y) := disk (Cart.coord y i * r⁻¹)
  have hd (i) : UniformZ w (d i) := by
    refine ⟨.post (.mul (.apply (.coord .id) i) (.const _)) uniform_disk.lifts,
      fun y => (uniform_disk.hol (Cart.coord y i * r⁻¹)).comp
        (.mul (fun _ h _ => Cart.arc_iff.mp h i) (.const _)) fun x hx => ?_⟩
    have e := (Cart.high_iff.mp (mem_disc.mp hx) i).mul_price hl.inv
    rw [add_neg_cancel, map_sub, Pi.sub_apply, sub_mul] at e
    exact e
  have hu (s : Finset (Cart.Index Y)) :
      UniformZ w (fun y => ∏ i ∈ s, d i y) ∧ ∀ y, Price 0 (∏ i ∈ s, d i y) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨⟨.const _, fun _ => .const _⟩, fun _ => .one⟩
    | insert i s h ih =>
      simp only [Finset.prod_insert h]
      refine ⟨⟨.mul (hd i).lifts ih.1.lifts, fun y => ((hd i).hol y).mul (ih.1.hol y)⟩,
        fun y => ?_⟩
      rw [← zero_add (0 : ℝ)]
      exact (disk_price _).mul (ih.2 y)
  refine ⟨_, (hu Finset.univ).1, (hu _).2, fun y hy =>
    Cart.size_le_iff.mpr ⟨hr.le, fun i => ?_⟩, fun y hy => Finset.prod_eq_one fun i _ => ?_⟩
  · by_contra! he
    apply Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)
    apply disk_zero
    rw [← div_eq_mul_inv, abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul]
    exact he.le
  · apply disk_one
    rw [← div_eq_mul_inv, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact (Cart.abs_coord_le_size y i).trans (by linarith only [hy])

/-- Here `locality` between the support and cutoff choice is optional
(`unit` is the hypothesis telling us to insist on unit-scale radii). -/
theorem separate_main (s : Stable P) (unit : Prop)
    (hu : ∀ b, Lifts (u b)) (hf : unit → ∀ b x, f b x ≠ 0 → Price 0 (u b x))
    (hw : unit → 0 ≤ w) (hl : Lifts χ)
    (hc : ∀ y, (unit → Price 0 y) → Hol χ (disc w y))
    (h : Test P w f u) :
    P (fun b x => f b x * χ (u b x)) := by
  let I := {r : K // mon w ≤ r ∧ (unit → Price 0 r)}
  let first : I := ⟨mon w, le_rfl, fun a => (.mono (.mon w) (hw a))⟩
  have : Nonempty I := ⟨first⟩
  have hr (i : I) := (mon_pos _).trans_le i.2.1
  have low (i : I) : Low w i.val := fun hi =>
    (not_lt.mpr i.2.1) ((le_abs_self _).trans_lt hi.abs_lt_mon)
  choose cap hc0 pc sc ec using fun i : I => cap_exists (Y := Y) (hr i) (low i)
  have pieces (i : I) : P (fun b x => f b x * (χ (u b x) * cap i (u b x))) := by
    refine separate_compact s hu ⟨hl.mul (hc0 i).lifts, fun y => ?_⟩ ?_ h
    · by_cases hy : unit → Price 0 y
      · exact (hc y hy).mul ((hc0 i).hol y)
      refine (Hol.const 0).congr fun z hz => ?_
      by_contra hne
      have hc' : cap i z ≠ 0 := by intro e; apply hne; rw [e, mul_zero]
      refine hy fun a => ?_
      have pz := Cart.price_size.mp ((i.2.2 a).of_le (Cart.size_nonneg z) (sc i z hc'))
      simpa only [sub_sub_cancel] using pz.sub ((mem_disc.mp hz).price.mono (hw a))
    · obtain ⟨p, hp⟩ := exists_price i.val
      refine ⟨p, fun z hz => Cart.price_size.mp (hp.of_le (Cart.size_nonneg z) (sc i z ?_))⟩
      intro e; apply hz; beta_reduce; rw [e, mul_zero]
  refine s.limNet (l := atTop) ?_ pieces
  intro b p q
  -- At non-negligible points of the compact test set, we can
  -- bound |u| by a single bound of the same price class.
  let c := cell (X := X) (q - 1)
  let g x := f b x * χ (u b x)
  have lg : Lifts g := (s.good h.mem b).mul ((hu b).post hl)
  have sz : LiftsOn (fun x => -Cart.size (g x)) c.set :=
    ((lg.post Cart.lifts_size).neg).mono (Set.subset_univ _)
  obtain ⟨t, ct, ht, ht'⟩ := c.compact_set.sandwich sz (-mon p)
  have bound : ∃ i : I, ∀ x ∈ t, 2 * Cart.size (u b x) ≤ i.val := by
    rcases Set.eq_empty_or_nonempty t with e|ne
    · exact ⟨first, by simp only [e, Set.notMem_empty, IsEmpty.forall_iff, implies_true]⟩
    obtain ⟨x, hx, hmax⟩ := ct.exists_isMaxOn ne
      (((hu b).post Cart.lifts_size).mono (Set.subset_univ _))
    have hf' : f b x ≠ 0 := by
      intro e
      have bad := neg_le_neg_iff.mp (ht' hx).2
      rw [show g x = 0 by unfold g; rw [e, zero_mul], Cart.size_zero] at bad
      exact (mon_pos _).not_ge bad
    refine ⟨⟨mon w + 2 * Cart.size (u b x),
      le_add_of_nonneg_right (mul_nonneg zero_le_two (Cart.size_nonneg _)),
      fun a => (first.2.2 a).add ?_⟩, fun y hy =>
        (mul_le_mul_of_nonneg_left (hmax hy) zero_le_two).trans
          (le_add_of_nonneg_left (mon_pos _).le)⟩
    simpa only [zero_add] using
      (Price.ofNat 2).mul (Cart.price_size.mpr (hf a b x hf'))
  obtain ⟨i, hi⟩ := bound
  refine (eventually_ge_atTop i).mono fun j hj x hx => ?_
  beta_reduce
  by_cases hp : Cart.size (g x) ≤ mon p
  · have hg := Cart.price_size.mp ((Price.mon _).of_le (Cart.size_nonneg _) hp)
    rw [← mul_assoc]
    exact ((hg.mul (pc j (u b x))).mono (by rw [add_zero])).sub hg
  · have hxt := ht (show x ∈ _ from
      ⟨cell_mem (sub_lt_self q one_pos) hx, neg_lt_neg (lt_of_not_ge hp)⟩)
    rw [ec j _ ((hi x hxt).trans hj), mul_one, sub_self]
    exact .zero

/-! ## Dyadic decomposition

“Dyadic” in spirit. We synthesize from a continuous range of scales
to make the decomposition exact in the zoom. An integration with endpoint
scale frequency zero handles the low-pass end directly.
-/

variable [HullTheory]

theorem half_one {t : K} (h : t ≤ 1/2) : halfDisk t = 1 := by
  rw [halfDisk, K.smoothTransition.one_of_one_le (by linarith only [h]), KC.ofK_one]

theorem half_zero {t : K} (h : 1 ≤ t) : halfDisk t = 0 := by
  rw [halfDisk, K.smoothTransition.zero_of_nonpos (by linarith only [h]), KC.ofK_zero]

def halfD (t : K) : KC := difZ halfDisk t 1

theorem uniform_halfD : UniformZ 0 halfD where
  lifts := by
    have s := stable_uniform (β:=Unit) (X := K) 0
    exact (s.normalOn_difZ 1 fun _ h => h).good
      (f := fun _ => halfDisk) (fun _ => uniform_halfDisk) ()
  hol x := (uniform_halfDisk.hol x).hol_difZ_const (.disc _ _) _

def annular (t : K) : KC := t • halfD t

theorem support_halfD {t : K} (h : halfD t ≠ 0) : t ∈ Set.Icc (1/2) 1 := by
  constructor
  · by_contra! ht
    obtain ⟨p, hp⟩ := exists_mon_lt (sub_pos.mpr ht)
    have e : halfDisk =ᶠ[nhdsZ t] fun _ => 1 :=
      (eventually_high_nhdsZ p).mono fun _ hx => half_one
        (sub_le_sub_iff_right _ |>.mp (le_of_lt ((le_abs_self _).trans_lt (hx.abs_lt_mon.trans hp))))
    exact h ((difZ_congr e _).trans (difZ_const ..))
  · by_contra! ht
    obtain ⟨p, hp⟩ := exists_mon_lt (sub_pos.mpr ht)
    have e : halfDisk =ᶠ[nhdsZ t] fun _ => 0 :=
      (eventually_high_nhdsZ p).mono fun _ hx => half_zero (by
        have l := (abs_lt.mp (hx.abs_lt_mon.trans hp)).1
        linarith only [l])
    exact h ((difZ_congr e _).trans (difZ_const ..))

theorem ringlet : Ringlet annular where
  uniform := ⟨.smul .id uniform_halfD.lifts, fun x => .smul .id (uniform_halfD.hol x)⟩
  support h := support_halfD fun e => h (by rw [annular, e, smul_zero])

theorem half_integral (t : K) :
    ∫ᶻ c in 0..1, t • halfD (c*t) = halfDisk t - 1 := by
  let g c := halfDisk (c*t)
  have d (c : K) : HasDifZ g c 1 (t • halfD (c*t)) := by
    have a : HasDifZ (fun c => c*t) c 1 t := by
      simpa only [one_mul, mul_zero, add_zero] using (HasDifZ.id (x := c) (v := 1)).mul (.const t)
    have hol : HolAt halfDisk (c*t) := ⟨_, uniform_halfDisk.hol _⟩
    rw [halfD, ← hol.difZ_eq_smul]
    exact a.comp hol
  refine (integralZ_eq_sub (.post (.mul .id (.const t)) uniform_halfDisk.lifts)
    (.smul (.const t) (.post (.mul .id (.const t)) uniform_halfD.lifts))
    (fun c _ => d c)).trans ?_
  change g 1 - g 0 = _
  simp only [g, one_mul, zero_mul, half_one (show (0 : K) ≤ 1/2 by positivity)]

theorem dyad_half (s : Stable P) {t : β → X → K}
    (hf : Good f) (ht : ∀ b, Lifts (t b))
    (h : ∀ c : K, 0 < c → c ≤ 1 → P (fun b x => f b x * annular (c * t b x))) :
    P (fun b x => f b x * (halfDisk (t b x) - 1)) := by
  simp only [← half_integral, mul_integral]
  refine s.integral ?_ ?_
  · exact fun b => .mul (.post (.snd .id) (hf b)) (.smul (.post (.snd .id) (ht b))
      (.post (.mul (.fst .id) (.post (.snd .id) (ht b))) uniform_halfD.lifts))
  · intro c hc
    rw [boxZ_set_k, Set.uIcc_of_le zero_le_one] at hc
    rcases hc.1.eq_or_lt with e|e
    · subst c
      have hd : halfD 0 = 0 := by
        by_contra! hn
        exact (support_halfD hn).1.not_gt (by positivity)
      exact of_eq s.zero fun _ _ => by rw [zero_mul, hd, smul_zero, mul_zero]; rfl
    · refine of_eq (s.smul ((c⁻¹ : K) : KC) (h c e hc.2)) fun b x => ?_
      simp only [Pi.smul_apply, smul_eq_mul, annular]
      rw [mul_left_comm _ (f b x), ← KC.smul_def, smul_smul, inv_mul_cancel_left₀ e.ne']

theorem dyad_disk (s : Stable P) {g : β → X → K} {d : K}
    (hf : Good f) (hg : ∀ b, Lifts (g b)) (hd : 0 < d)
    (h : ∀ e, d ≤ |e| → ∀ χ, Ringlet χ → P (fun b x => f b x * χ (g b x / e))) :
    P (fun b x => f b x * (1 - disk (g b x / d))) := by
  have half (e : K) (he : |e| = d) :
      P (fun b x => f b x * (halfDisk (g b x / e) - 1)) := by
    have hn : e ≠ 0 := abs_pos.mp (he.symm ▸ hd)
    refine dyad_half s hf (fun b => (hg b).div (.const _) (fun _ _ => hn))
      fun c hc hc' => ?_
    have hle : d ≤ |e/c| := by
      rw [abs_div, he, abs_of_pos hc, le_div_iff₀ hc]
      exact mul_le_of_le_one_right hd.le hc'
    exact of_eq (h _ hle _ ringlet) fun b x => by
      rw [div_div_eq_mul_div, mul_comm _ c, mul_div_assoc]
  have hd' := abs_of_pos hd
  refine of_eq (s.neg (s.add (half d hd') (half (-d) ((abs_neg _).trans hd')))) fun b x => ?_
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [div_neg, disk_add]
  ring

theorem dyad (s : Stable P) {g : β → X → K}
    (hf : Good f) (hg : ∀ b, Lifts (g b)) (hz : ∀ b x, f b x ≠ 0 → g b x ≠ 0)
    (h : ∀ e, e ≠ 0 → ∀ χ, Ringlet χ → P (fun b x => f b x * χ (g b x / e))) :
    P f := by
  refine s.limNet (l := atTop) ?_ fun r =>
    dyad_disk s hf hg (mon_pos r) (fun e he => h e (abs_pos.mp ((mon_pos _).trans_le he)))
  intro b p q
  obtain ⟨a, ha⟩ := (cell (X := X) (q-1)).compact_set.price_imp_price
    ((hg b).mono (Set.subset_univ _)) ((hf b).mono (Set.subset_univ _))
    (fun x _ he => Classical.byContradiction fun hn => hz b x hn he) p
  refine (eventually_ge_atTop a).mono fun r hr x hx => ?_
  beta_reduce
  by_cases hbig : 1 ≤ |g b x / mon r|
  · rw [disk_zero hbig, sub_zero, mul_one, sub_self]
    exact .zero
  rw [abs_div, abs_of_pos (mon_pos r), le_div_iff₀ (mon_pos r), one_mul] at hbig
  have hp := ha x (cell_mem (sub_lt_self q one_pos) hx)
    ((Price.of_mon (le_of_not_ge hbig)).mono hr)
  exact ((hp.mul (Price.one.sub (disk_price _))).mono (by rw [add_zero])).sub hp

/-! ### Dyad under a line integral -/

variable {F : β → X → K → KC} {z : β → X → K}

def through (μ : MeasureZ K) (F : β → X → K → KC) (g : β → X × K → KC) (b : β) (x : X) :=
  ∫ᶻ y, F b x y * g b (x, y) ∂μ

theorem normal_through (μ : MeasureZ K) [μ.Finite]
    (hl : ∀ b, Lifts (Function.uncurry (F b))) :
    IsNormal (through μ F) :=
  by
    have h := IsNormal.seq (normal_integral (X := X) (β:=β) μ) (normal_mul hl)
    exact h

-- For the limit we need that the integral localized to |y-z| ≤ d
-- can be taken against some measure of mass of order d.

def Localize (μ : MeasureZ K) (z : K) : Prop :=
  ∀ (r : ℝ) {g : K → KC}, Lifts g → (∀ y, g y ≠ 0 → |y-z| < mon r) →
    ∃ ν : MeasureZ K, ν.Finite ∧ Price r ν.mass ∧ integralZ μ g = integralZ ν g

theorem dyad_integral (s : Stable P) (μ : MeasureZ K)
    (hl : ∀ b, Lifts (Function.uncurry (F b))) (hz : ∀ b, Lifts (z b))
    (ht : IsNormal (through μ F))
    (hL : ∀ b x, Localize μ (z b x))
    (h : ∀ e, e ≠ 0 → ∀ χ, Ringlet χ →
      P (fun b x => ∫ᶻ y, F b x y * χ ((y-z b x)/e) ∂μ)) :
    P (fun b x => integralZ μ (F b x)) := by
  have part (r : ℝ) :
      P (fun b x => ∫ᶻ y, F b x y * (1 - disk ((y-z b x)/mon r)) ∂μ) := by
    let g (b : β) (p : X × K) := p.2 - z b p.1
    have hg (b) : Lifts (g b) := .sub (.snd .id) (.post (.fst .id) (hz b))
    have hc := dyad_disk (stable_good.comap s ht)
      (show Good (fun _ _ => 1) from fun _ => .const _) hg (mon_pos r)
    simp only [one_mul] at hc
    refine (hc (fun e he χ hχ => ?_)).2
    have ne := abs_pos.mp ((mon_pos _).trans_le he)
    exact ⟨fun b => ((hg b).div (.const e) (fun _ _ => ne)).post hχ.uniform.lifts,
      h e ne χ hχ⟩
  refine s.limNet (l := atTop) ?_ part
  intro b p q
  have pre : Lifts (fun u : X × K => F b u.1 (u.2 + z b u.1)) :=
    (hl b).comp (.pair (.fst .id) (.add (.snd .id) (.post (.fst .id) (hz b)))) (Set.mapsTo_univ ..)
  obtain ⟨a, ha⟩ := ((cell (q-1)).compact_set.prod (cell (-1)).compact_set).exists_price_image
    (pre.mono (Set.subset_univ _))
  refine ((eventually_ge_atTop 0).and (eventually_ge_atTop (p-a))).mono fun r hr x hx => ?_
  let G (y) := F b x y * (1 - disk ((y-z b x)/mon r)) - F b x y
  have e (y) : G y = -(F b x y * disk ((y-z b x)/mon r)) := by
    unfold G
    ring
  have lift : Lifts G := by
    have lx : Lifts (F b x) :=
      (hl b).comp (f := fun y => (x, y)) (.pair (.const _) .id) (Set.mapsTo_univ ..)
    exact .sub (lx.mul (.sub (.const _) (.post
      (.div (.sub .id (.const _)) (.const _) (fun _ _ => (mon_pos r).ne')) uniform_disk.lifts))) lx
  have bound (y) (hy : G y ≠ 0) : |y-z b x| < mon r := by
    by_contra! hbig
    apply hy
    rw [e, disk_zero, mul_zero, neg_zero]
    rw [abs_div, abs_of_pos (mon_pos r), le_div_iff₀ (mon_pos r), one_mul]
    exact hbig
  obtain ⟨ν, fin, m, eq⟩ := hL b x r lift bound
  beta_reduce
  rw [← integralZ_sub]
  change Price p (integralZ μ G)
  rw [eq]
  refine (price_integralZ_finite (q := a) m (lift.mono (Set.subset_univ _)) (fun y _ => ?_)).mono
    (sub_le_iff_le_add.mp hr.2)
  by_cases hy : G y = 0
  · rw [hy]; exact .zero
  have hw := ha (x, y-z b x) ⟨cell_mem (sub_lt_self q one_pos) hx,
    cell_mem (neg_lt_zero.mpr one_pos) ((Price.of_mon (bound y hy).le).mono hr.1)⟩
  change Price a (F b x ((y-z b x) + z b x)) at hw
  rw [sub_add_cancel] at hw
  rw [e]
  exact (hw.mul (disk_price _)).neg.mono (by rw [add_zero])

theorem localize_volume (z : K) : Localize volumeZ z := by
  intro r g hl hs
  refine ⟨boxZ (z - mon r) (z + mon r), inferInstance, ?_, volumeZ_eq_boxZ hl ?_ ?_⟩
  · rw [boxZ_mass_k, show z+mon r - (z-mon r) = mon r + mon r by abel]
    exact (Price.mon _).add (.mon _)
  · intro _
    change z - mon r ≤ z + mon r
    linarith only [mon_pos r]
  · intro y hy
    obtain ⟨l, u⟩ := abs_lt.mp (hs y hy)
    rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc ⟨by linarith only [l], by linarith only [u]⟩

theorem normal_through_volume (hl : ∀ b, Lifts (Function.uncurry (F b)))
    (hs : ∀ b p, ∃ q, ∀ x, Price p x → ∀ y, F b x y ≠ 0 → Price q y) :
    IsNormal (through volumeZ F) := by
  refine normalOn_local fun b p => ?_
  obtain ⟨q, hq⟩ := hs b p
  obtain ⟨μ, hμ⟩ := (volumeZ (A := K)).crop (cell (q-1)).compact_set (by exact Set.subset_univ _)
  have := hμ.finite
  refine ⟨_, normal_through μ hl, fun g hg x hx => ?_⟩
  have lift : Lifts (fun y => F b x y * g b (x, y)) :=
    ((hl b).mul (hg b)).comp (.pair (.const _) .id) (Set.mapsTo_univ ..)
  exact hμ.integral lift fun y _ hn => cell_mem (sub_lt_self q one_pos)
    (hq x hx y (left_ne_zero_of_mul hn))

theorem localize_box {u : K} (hu : 0 ≤ u) : Localize (boxZ 0 u) 0 := by
  intro r g hl hs
  rcases le_total u (mon r) with h|h
  · refine ⟨_, by infer_instance, ?_, rfl⟩
    rw [boxZ_mass_k, sub_zero]
    exact (Price.mon _).of_le hu h
  refine ⟨boxZ 0 (mon r), inferInstance, ?_, ?_⟩
  · rw [boxZ_mass_k, sub_zero]
    exact .mon _
  · have e : integralZ (boxZ (mon r) u) g = 0 := by
      refine (integralZ_congr' ?_).trans (integralZ_zero _)
      rw [boxZ_set_k, Set.uIcc_of_le h]
      intro y hy
      by_contra hn
      exact hy.1.not_gt (by simpa only [sub_zero] using (abs_lt.mp (hs y hn)).2)
    rw [← boxZ_add_k (b := mon r) (hl.mono (Set.subset_univ _)), e, add_zero]

theorem dyad_plus (s : Stable P) {r : K}
    (hl : ∀ b, Lifts (Function.uncurry (F b))) (hr : 0 ≤ r)
    (hs : ∀ b x y, F b x y ≠ 0 → y ≤ r)
    (h : ∀ e, 0 < e → ∀ χ, Ringlet χ → P (fun b x => ∫ᶻ y, F b x y * χ (y/e))) :
    P (fun b x => ∫ᶻ y in 0..r, F b x y) := by
  refine dyad_integral s _ hl (fun _ => .const 0) (normal_through _ hl)
    (fun _ _ => localize_box hr) fun e he χ hc => ?_
  simp only [sub_zero]
  rcases lt_or_gt_of_ne he with neg|pos
  · refine of_eq s.zero fun b x => Eq.symm ((integralZ_congr' ?_).trans (integralZ_zero _))
    rw [boxZ_set_k, Set.uIcc_of_le hr]
    intro y hy
    by_contra hn
    exact (hc.support (right_ne_zero_of_mul hn)).1.not_gt
      ((div_nonpos_of_nonneg_of_nonpos hy.1 neg.le).trans_lt (by positivity))
  · refine of_eq (h e pos χ hc) fun b x => volumeZ_eq_boxZ ?_ (fun _ => hr) ?_
    · exact .mul ((hl b).comp (f := fun y => (x, y)) (.pair (.const _) .id) (Set.mapsTo_univ ..))
        (.post (.div .id (.const _) (fun _ _ => he)) hc.uniform.lifts)
    · rw [boxZ_set_k, Set.uIcc_of_le hr]
      intro y hy
      have l := (le_div_iff₀ pos).mp (hc.support (right_ne_zero_of_mul hy)).1
      exact ⟨le_trans (by positivity) l, hs _ _ _ (left_ne_zero_of_mul hy)⟩

/-! ## Taylor expansion -/

variable {r : ℝ}

theorem taylor (s : Stable P) (hr : r < 0)
    (hl : ∀ b, Lifts (Function.uncurry (F b)))
    (hf : ∀ b x, Hol (F b x) (disc r 0))
    (h : ∀ n, P (fun b x => iterZ n (F b x) 0 (fun _ => 1))) :
    P (fun b x => F b x 1) := by
  have hz : Price 0 ((1 : K) - 0) := Price.one.sub .zero
  refine s.limNet (l := atTop) ?_ fun n : ℕ =>
    s.sum (u := Finset.range n) (F := fun i => (i.factorial : K)⁻¹ •
      (fun b x => iterZ i (F b x) 0 (fun _ => 1)))
      (fun i _ => by rw [← algebraMap_smul KC]; exact s.smul _ (h i))
  intro b p q
  obtain ⟨a, ha⟩ := ((cell (q-1)).compact_set.prod (cell (r-1)).compact_set).exists_price_image
    ((hl b).mono (Set.subset_univ _))
  obtain ⟨m, hm⟩ := exists_nat_gt ((p-a)/(0-r))
  refine (eventually_ge_atTop m).mono fun n hn x hx => ?_
  have hp : ∀ y ∈ disc r 0, Price a (F b x y) := by
    intro y hy
    rw [mem_disc, sub_zero] at hy
    exact ha (x, y) ⟨cell_mem (sub_lt_self q one_pos) hx,
      cell_mem (sub_lt_self r one_pos) hy.price⟩
  have e := (hf b x).price_taylor_disc hp (mem_disc.mpr (hz.high hr)) hz n
  simp only [sub_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact e.sub_symm.mono (sub_le_iff_le_add'.mp
    ((div_le_iff₀ (sub_pos.mpr hr)).mp (hm.le.trans (Nat.cast_le.mpr hn))))

theorem taylor_coeff (s : Stable P)
    (hf : ∀ b x, Hol (F b x) (disc r 0))
    (h : ∀ y ∈ disc r 0, P (fun b x => F b x y))
    (n : ℕ) :
    ∀ y ∈ disc r 0, P (fun b x => iterZ n (F b x) y (fun _ => 1)) := by
  induction n with
  | zero => simpa only [iterZ_zero] using h
  | succ n ih =>
    intro y hy
    simp only [iterZ_succ]
    exact s.hol_difZ
      (F := fun y b x => iterZ n (F b x) y (fun _ => 1))
      (fun z hz => ih z (disc_subset hy hz))
      (fun b x => ((hf b x).center hy).hol_iterZ_const (.disc _ _) _ _) _

theorem taylor_shift (s : Stable P) {F : β → X → Y → KC} {v : β → X → Y}
    (hr : r < 0)
    (ha : ∀ b x, HolAt (F b x) (u b x))
    (hl : ∀ b, Lifts (fun p : X × K => F b p.1 (u b p.1 + p.2 • v b p.1)))
    (hf : ∀ b x, Hol (fun t : K => F b x (u b x + t • v b x)) (disc r 0))
    (h : ∀ n (j : Fin n → Cart.Index Y), P (fun b x =>
      iterZ n (F b x) (u b x) (fun i => Cart.unit (j i)) *
        ∏ i, (Cart.coord (v b x) (j i) : KC))) :
    P (fun b x => F b x (u b x + v b x)) := by
  let := Fintype.ofFinite (Cart.Index Y)
  refine of_eq (taylor s hr (F := fun b x t => F b x (u b x + t • v b x))
    hl hf ?_) (fun b x => by rw [one_smul])
  intro n
  refine of_eq (s.sum (u := Finset.univ) (fun j _ => h n j)) fun b x => ?_
  simp only [Finset.sum_apply]
  rw [iterZ_line, (ha b x).iterZ_coord]
  exact Finset.sum_congr rfl fun j _ => by rw [KC.smul_def, KC.ofK_prod, mul_comm]

end SepImpl

open ZoomCalc SepImpl

public theorem makeSep [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [FourierTheory] [HullTheory] : Hull.SepTheory where
  volume s := volume s
  lattice s := lattice s
  separate s := fun hu hc h =>
    separate_main s False hu False.elim False.elim hc.lifts (fun y _ => hc.hol y) h
  separate_unit s := fun hu hf hw hl hc h =>
    separate_main s True hu (fun _ => hf) (fun _ => hw) hl (fun y hy => hc y (hy trivial)) h
  separate_periodic s := separate_periodic s
  uniform_disk := uniform_disk
  dyad_disk s := dyad_disk s
  dyad s := dyad s
  dyad_line s := fun hl hs hz h => dyad_integral s volumeZ hl hz (normal_through_volume hl hs)
    (fun _ _ => localize_volume _) h
  dyad_plus s := dyad_plus s
  taylor s := taylor s
  taylor_coeff s := fun _ hf h n => taylor_coeff s hf h n _ mem_disc_self
  taylor_shift s := taylor_shift s

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.makeSep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
