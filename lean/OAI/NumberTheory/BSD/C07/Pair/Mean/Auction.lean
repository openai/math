module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD.C07.Mean

structure Auction (L : Type*) [Preorder L] where
  cut : ℝ → L
  mono : Monotone cut
  Good : L → Prop
  fee : L → ℝ
  nn : ∀ {x}, Good x → 0 ≤ fee x

namespace Auction
variable {L : Type*} [Preorder L] (A : Auction L)

open Classical in
def bill (t : ℝ) : ℝ≥0∞ :=
  if A.Good (A.cut t) then ENNReal.ofReal (A.fee (A.cut t)) else ⊤

/-- Lower bound for costs near a time, phrased for cuts in any preorder. -/
def Stable (t : ℝ) : Prop :=
  ∀ c < A.bill t, ∃ r < t, ∀ x, A.Good x →
    A.cut r ≤ x → x ≤ A.cut t → c < ENNReal.ofReal (A.fee x)


/-- Free bid at all times for zero service (or similar). -/
def Seed : Prop :=
  ∀ t, ∃ y, A.Good y ∧ y ≤ A.cut t ∧ A.fee y = 0

/-- A uniform bound on full costs. -/
def Bounded (X J : ℝ) : Prop :=
  ∀ t ≤ X, A.Good (A.cut t) ∧ A.fee (A.cut t) ≤ J

/-- Candidates for service till a time in `(t-s,t]`. -/
def Fits (s t : ℝ) (x : L) : Prop :=
  A.Good x ∧ x ≤ A.cut t ∧ ∃ a, t-s < a ∧ a ≤ t ∧ A.cut a ≤ x

def win (s t : ℝ) : ℝ≥0∞ :=
  ⨅ x, ⨅ (_ : A.Fits s t x), ENNReal.ofReal (A.fee x)

def w (s t : ℝ) : ℝ :=
  (A.win s t).toReal

lemma w_nn (s t : ℝ) : 0 ≤ A.w s t :=
  ENNReal.toReal_nonneg

lemma win_lt {s t : ℝ} {e : ℝ≥0∞} :
    A.win s t < e ↔ ∃ x, A.Fits s t x ∧ ENNReal.ofReal (A.fee x) < e := by
  simp only [win, iInf_lt_iff, exists_prop]

lemma win_le {s t : ℝ} {x : L} (h : A.Fits s t x) :
    A.win s t ≤ ENNReal.ofReal (A.fee x) :=
  iInf₂_le x h

lemma w_le {s t : ℝ} {x : L} (h : A.Fits s t x) :
    A.w s t ≤ A.fee x :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (A.win_le h)).trans
    (ENNReal.toReal_ofReal (A.nn h.1)).le


lemma win_measurable (s : ℝ) : Measurable (A.win s) := by
  apply measurable_of_Iio
  intro e
  let S (q : ℝ) := {t | q ≤ t ∧ ∃ x, A.Good x ∧ A.cut q ≤ x ∧ x ≤ A.cut t ∧
    ENNReal.ofReal (A.fee x) < e}
  have hS (q : ℝ) : IsUpperSet (S q) := by
    rintro t u le ⟨h, x, hx, h1, h2, hf⟩
    exact ⟨h.trans le, x, hx, h1, h2.trans (A.mono le), hf⟩
  have he : A.win s ⁻¹' Iio e = ⋃ q : ℚ, Iio (q + s) ∩ S q := by
    ext t
    rw [mem_preimage, mem_Iio, win_lt, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨hx, h2, a, ha, ha', h1⟩, hf⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
      exact ⟨q, sub_lt_iff_lt_add.mp hq, hq'.le.trans ha', x, hx,
        (A.mono hq'.le).trans h1, h2, hf⟩
    · rintro ⟨q, hq, hq', x, hx, h1, h2, hf⟩
      exact ⟨x, ⟨hx, h2, q, sub_lt_iff_lt_add.mpr hq, hq', h1⟩, hf⟩
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_Iio.inter (hS q).ordConnected.measurableSet

lemma w_measurable (s : ℝ) : Measurable (A.w s) :=
  (A.win_measurable s).ennreal_toReal


lemma fits_self {s t : ℝ} (h : A.Good (A.cut t)) (hs : 0 < s) :
    A.Fits s t (A.cut t) :=
  ⟨h, le_rfl, t, sub_lt_self _ hs, le_rfl, le_rfl⟩

lemma win_le_bill {s t : ℝ} (hs : 0 < s) : A.win s t ≤ A.bill t := by
  unfold bill
  split
  · exact A.win_le (A.fits_self ‹_› hs)
  · exact le_top

lemma win_anti {s r t : ℝ} (le : s ≤ r) : A.win r t ≤ A.win s t := by
  refine le_iInf₂ ?_
  rintro x ⟨hx, h2, a, ha, ha', h1⟩
  exact A.win_le ⟨hx, h2, a, (sub_le_sub_left le _).trans_lt ha, ha', h1⟩

lemma bill_eq {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs' : Tendsto s atTop (𝓝 0))
    {t : ℝ} (ht : A.Stable t) :
    A.bill t = ⨆ n, A.win (s n) t := by
  apply le_antisymm _ (iSup_le fun n => A.win_le_bill (hs n))
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨r, hr, h⟩ := ht c hc
  obtain ⟨n, hn⟩ := (hs'.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
  refine le_iSup_of_le n (le_iInf₂ ?_)
  rintro x ⟨hx, h2, a, ha, -, h1⟩
  exact (h x hx ((A.mono ((lt_sub_comm.mp hn).trans ha).le).trans h1) h2).le


/-- Bound on costs for windows of a given size. -/
def WBounded (s X K : ℝ) : Prop :=
  ∀ t ≤ X, A.win s t ≠ ⊤ ∧ A.w s t ≤ K

variable {A} {s X K : ℝ}

lemma wbounded_of {s X K : ℝ} (h : ∀ t ≤ X, ∃ x, A.Fits s t x ∧ A.fee x ≤ K) :
    A.WBounded s X K := by
  intro t ht
  obtain ⟨x, hx, hf⟩ := h t ht
  exact ⟨(lt_of_le_of_lt (A.win_le hx) ENNReal.ofReal_lt_top).ne, (A.w_le hx).trans hf⟩

lemma WBounded.weaken (h : A.WBounded s X K) {r : ℝ} (le : s ≤ r) :
    A.WBounded r X K := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  exact ⟨((A.win_anti le).trans_lt h1.lt_top).ne,
    (ENNReal.toReal_mono h1 (A.win_anti le)).trans h2⟩

lemma Bounded.wbounded (h : A.Bounded X K) (hs : 0 < s) : A.WBounded s X K :=
  wbounded_of fun t ht =>
    ⟨A.cut t, A.fits_self (h t ht).1 hs, (h t ht).2⟩


lemma WBounded.le_w (h : A.WBounded s X K) {t k : ℝ} (ht : t ≤ X)
    (hk : ∀ x, A.Fits s t x → k ≤ A.fee x) :
    k ≤ A.w s t :=
  (ENNReal.ofReal_le_iff_le_toReal (h t ht).1).mp
    (le_iInf₂ fun x hx => ENNReal.ofReal_le_ofReal (hk x hx))

lemma WBounded.w_anti (h : A.WBounded s X K) {r t : ℝ} (le : s ≤ r) (ht : t ≤ X) :
    A.w r t ≤ A.w s t :=
  ENNReal.toReal_mono (h t ht).1 (A.win_anti le)


variable {M : Type*} [Preorder M]

/-- Using bids of a source auction `C` in target auction `A`. -/
structure Handoff (C : Auction M) (A : Auction L) (X δ P : ℝ) where
  /-- Monotone extra fees. -/
  p : ℝ → ℝ
  mono : Monotone p
  nn : ∀ b, 0 ≤ p b
  bound : ∀ b, p b ≤ P
  /-- A source bid `x` for `[a,b]` can upgrade a target bid `y` to
  cover `[a-δ,b+δ]`, costing at most the source fee plus `p b`.
  If `y` already covers to time `l+δ` for some `l ≤ a`,
  one gets a rebate: `p l` plus the fee of some bid for `[l,b]`. -/
  upgrade (a b : ℝ) (x : M) (y : L) : a ≤ b → b+δ ≤ X →
    C.Good x → C.cut a ≤ x → x ≤ C.cut b →
    A.Good y → y ≤ A.cut (b+δ) →
    ∃ y', A.Good y' ∧ A.cut (a-δ) ≤ y' ∧ y' ≤ A.cut (b+δ) ∧
      A.fee y' ≤ A.fee y + C.fee x + p b ∧
      ∀ l ≤ a, A.cut (l+δ) ≤ y →
        ∃ z, C.Good z ∧ C.cut l ≤ z ∧ z ≤ C.cut b ∧
          A.fee y' ≤ A.fee y + C.fee x + p b - (C.fee z + p l)


namespace Handoff

variable {C : Auction M} {J P : ℝ}
variable (h : C.Handoff A X (s/4) P)
include h

lemma wbounded (hs : 0 < s) (ha : A.Seed) (hc : C.Bounded X J) :
    A.WBounded s X (J+P) := by
  apply wbounded_of
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = u+s/4 := ⟨_, (sub_add_cancel _ _).symm⟩
  obtain ⟨hx, hfee⟩ := hc u (by cash)
  obtain ⟨y, hy, hy', h0⟩ := ha (u+s/4)
  obtain ⟨y', hy', h1, h2, hf, -⟩ :=
    h.upgrade u u (C.cut u) y le_rfl ht hx le_rfl le_rfl hy hy'
  refine ⟨y', ⟨hy', h2, u-s/4, by cash, by cash, h1⟩, ?_⟩
  rw [h0, zero_add] at hf
  exact hf.trans (add_le_add hfee (h.bound u))

lemma step (hs : 0 < s) (ha : A.Seed) (hc : C.Bounded X J)
    {u : ℝ} (ht : u+s/4 ≤ X) :
    A.w s (u+s/4) - A.w (2*s) (u+s/4) ≤
      (C.w (s/2) u - C.w (2*s) u) + (h.p u - h.p (u-2*s)) := by
  -- Reduce to arbitrary bid costs
  rw [sub_le_comm]
  apply ((h.wbounded hs ha hc).weaken (by cash : s ≤ 2*s)).le_w ht
  rintro y ⟨hy, hy', a', ha', -, hyl⟩

  rw [sub_le_comm, ← sub_le_iff_le_add, le_sub_iff_add_le]
  apply (hc.wbounded (half_pos hs)).le_w (by cash : u ≤ X)
  rintro x ⟨hx, hx', a, ha, hau, hxl⟩
  -- Upgrade to the narrower target window
  obtain ⟨y', hy', h1, h2, -, rebate⟩ :=
    h.upgrade a u x y hau ht hx hxl hx' hy hy'
  have ha'fee : A.w s (u+s/4) ≤ A.fee y' :=
    A.w_le ⟨hy', h2, a-s/4, by cash, by cash, h1⟩
  -- Rebate from the wider source window
  have hmin : u-2*s < min a (a'-s/4) := lt_min (by cash) (by cash)
  obtain ⟨l, hl, hl'⟩ := exists_between hmin
  obtain ⟨hla, hla'⟩ := le_min_iff.mp hl'.le
  obtain ⟨z, hz, hz1, hz2, hf⟩ :=
    rebate l hla ((A.mono (le_sub_iff_add_le.mp hla')).trans hyl)
  have hcfee : C.w (2*s) u ≤ C.fee z :=
    C.w_le ⟨hz, hz2, l, hl, hla.trans hau, hz1⟩
  cash only [ha'fee, hf, hcfee, h.mono hl.le]

end Handoff
end Auction
end OAI.NumberTheory.BSD.C07.Mean

/-! ## Integrated auction inequality at dyadic scales -/
open intervalIntegral

namespace OAI.NumberTheory.BSD.C07.Mean.Auction

private lemma area_le {f : ℝ → ℝ} {X d P : ℝ}
    (hd : 0 ≤ d) (hi : IntervalIntegrable f volume (X-d) X)
    (hb : ∀ x ≤ X, f x ≤ P) :
    (∫ t in X-d..X, f t) ≤ d*P := by
  calc
    _ ≤ ∫ _t in X-d..X, P :=
      integral_mono_on (sub_le_self _ hd) hi intervalIntegrable_const (fun t ht => hb t ht.2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]

private lemma area_transport {f g p : ℝ → ℝ} {a b c d δ P : ℝ}
    (hab : a ≤ b) (hac : c ≤ a-d) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hfi : IntervalIntegrable f volume a b)
    (hgi : IntervalIntegrable g volume c b) (hgn : ∀ x ≤ b, 0 ≤ g x)
    (hpm : Monotone p) (hpn : ∀ x, 0 ≤ p x) (hpb : ∀ x, p x ≤ P)
    (hle : ∀ u, u+d ≤ b → f (u+d) ≤ g u + (p u - p (u-δ))) :
    (∫ t in a..b, f t) ≤ (∫ t in c..b, g t) + δ*P := by
  have hab' := sub_le_sub_right hab d
  have hbd := sub_le_self b hd
  have hgi' : IntervalIntegrable g volume (a-d) (b-d) := by
    apply hgi.mono_set
    rw [uIcc_of_le hab', uIcc_of_le ((hac.trans hab').trans hbd)]
    exact Icc_subset_Icc hac hbd
  have hpi {x y} : IntervalIntegrable p volume x y := hpm.intervalIntegrable
  have hpi' {x y} : IntervalIntegrable (fun u => p (u-δ)) volume x y :=
    Monotone.intervalIntegrable (fun _ _ h => hpm (sub_le_sub_right h δ))
  have hb : (∫ t in a..b, f t) ≤ ∫ u in a-d..b-d, g u + (p u - p (u-δ)) := by
    have h := integral_mono_on hab' (hfi.comp_add_right d) (hgi'.add (hpi.sub hpi'))
      (fun u hu => hle u (le_sub_iff_add_le.mp hu.2))
    rwa [integral_comp_add_right, sub_add_cancel, sub_add_cancel] at h
  apply hb.trans
  rw [intervalIntegral.integral_add hgi' (hpi.sub hpi')]
  apply add_le_add
  · exact integral_mono_interval hac hab' hbd
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hgn x hx.2) hgi
  · rw [intervalIntegral.integral_sub hpi hpi', integral_comp_sub_right,
      integral_interval_sub_interval_comm hpi hpi hpi, integral_symm _ (a-d), integral_symm _ (b-d),
      neg_sub_neg]
    exact sub_le_self _ (integral_nonneg_of_forall (sub_le_self _ hδ) hpn)
      |>.trans (area_le hδ hpi (fun x _ => hpb x))

variable {L M : Type*} [Preorder L] [Preorder M] (A : Auction L)
variable {s X D : ℝ}

def area (X D s : ℝ) : ℝ :=
  ∫ t in X-D..X, A.w s t

lemma area_nn (X : ℝ) (hD : 0 ≤ D) (s : ℝ) : 0 ≤ A.area X D s :=
  integral_nonneg_of_forall (sub_le_self _ hD) (A.w_nn s)

variable {A}

namespace WBounded
variable {K : ℝ} (h : A.WBounded s X K)
include h

lemma int (hD : 0 ≤ D) : IntervalIntegrable (A.w s) volume (X-D) X := by
  apply (intervalIntegrable_const (c := K)).mono_fun' (A.w_measurable s).aestronglyMeasurable
  rw [uIoc_of_le (sub_le_self _ hD)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (A.w_nn s t)] using (h t ht.2).2

lemma area_bound (hD : 0 ≤ D) : A.area X D s ≤ D*K :=
  area_le hD (h.int hD) (fun t ht => (h t ht).2)

lemma area_eq (hD : 0 ≤ D) :
    ENNReal.ofReal (A.area X D s) = ∫⁻ t in Ioc (X-D) X, A.win s t := by
  rw [area, integral_of_le (sub_le_self _ hD),
    ofReal_integral_eq_lintegral_ofReal (h.int hD).1 (Eventually.of_forall (A.w_nn s))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ENNReal.ofReal_toReal (h t ht.2).1

end WBounded

variable {C : Auction M} {J P : ℝ}

lemma Handoff.area_step (h : C.Handoff A X (s/4) P)
    (hs : 0 < s) (hsD : s ≤ D)
    (ha : A.Seed) (hc : C.Bounded X J) :
    A.area X D s - A.area X D (2*s) ≤
      C.area X (2*D) (s/2) - C.area X (2*D) (2*s) + 2*s*P := by
  have hD := hs.le.trans hsD
  have hD' : 0 ≤ 2*D := by cash
  have fa := h.wbounded hs ha hc
  have fa' := fa.weaken (by cash : s ≤ 2*s)
  have fc := hc.wbounded (half_pos hs)
  have le : s/2 ≤ 2*s := by cash
  have fc' := fc.weaken le
  unfold area
  rw [← intervalIntegral.integral_sub (fa.int hD) (fa'.int hD),
    ← intervalIntegral.integral_sub (fc.int hD') (fc'.int hD')]
  exact area_transport (d := s/4)
    (by cash) (by cash) (by cash) (by cash)
    ((fa.int hD).sub (fa'.int hD)) ((fc.int hD').sub (fc'.int hD'))
    (fun _ ht => sub_nonneg.mpr (fc.w_anti le ht))
    h.mono h.nn h.bound
    (fun _ ht => h.step hs ha hc ht)

/-- Dyadic scales. -/
def scale (D : ℝ) (n : ℕ) : ℝ := D / 2^n

lemma scale_pos (hD : 0 < D) (n : ℕ) : 0 < scale D n := by
  unfold scale; positivity

lemma scale_anti (hD : 0 < D) : Antitone (scale D) := by
  intro i j h
  unfold scale
  gcongr; norm_num

@[simp] lemma scale_zero (D : ℝ) : scale D 0 = D := by simp [scale]

lemma scale_succ (D : ℝ) (n : ℕ) : scale D (n+1) = scale D n / 2 := by
  rw [scale, scale, pow_succ, div_div]

lemma scale_le (hD : 0 < D) (n : ℕ) : scale D n ≤ D :=
  (scale_anti hD (Nat.zero_le n)).trans (scale_zero D).le

lemma scale_tendsto (D : ℝ) : Tendsto (scale D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

section
variable (hD : 0 < D) (ha : A.Seed) (hc : C.Bounded X J)
variable (h : ∀ n : ℕ, C.Handoff A X (scale D n / 4) ((8+n)*P))
include hD ha hc h

private lemma invariant (n : ℕ) :
    A.area X D (scale D n) - C.area X (2*D) (scale D n) -
      C.area X (2*D) (scale D n / 2) + 2*scale D n*(10+n)*P ≤ D*(J+28*P) := by
  induction n with
  | zero =>
    have h0 := ((h 0).wbounded (scale_pos hD _) ha hc).area_bound hD.le
    rw [scale_zero, Nat.cast_zero] at *
    have hd : 0 ≤ 2*D := by cash
    cash only [h0, C.area_nn X hd D, C.area_nn X hd (D/2)]

  | succ n ih =>
    have hstep := (h (n+1)).area_step (scale_pos hD _) (scale_le hD _) ha hc
    rw [scale_succ, Nat.cast_add, Nat.cast_one] at hstep ⊢
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hstep
    cash only [ih, hstep]

lemma area_uniform (hP : 0 ≤ P) (n : ℕ) :
    A.area X D (scale D n) ≤ D*(5*J + 28*P) := by
  have hd : 0 ≤ 2*D := by cash
  have hs := scale_pos hD n
  have htail : 0 ≤ 2*scale D n*(10+n)*P := by positivity
  cash only [invariant hD ha hc h n, htail, (hc.wbounded hs).area_bound hd,
    (hc.wbounded (half_pos hs)).area_bound hd]

end

/-- Mean target cost is at most `5*J + 28*P`, if source costs are at
most `J` and there are handoffs at dyadic scales with extra fees at
most `(8+n)*P`. -/
theorem average (hD : 0 < D) (hP : 0 ≤ P) (ha : A.Seed) (hc : C.Bounded X J)
    (hst : ∀ᵐ t ∂volume, A.Stable t)
    (h : ∀ n : ℕ, Nonempty (C.Handoff A X (scale D n / 4) ((8+n)*P))) :
    AEMeasurable A.bill volume ∧
    (∫⁻ t in Ioo (X-D) X, A.bill t) ≤ ENNReal.ofReal (D*(5*J + 28*P)) := by
  let g n := (h n).some
  have he : A.bill =ᵐ[volume] (fun t => ⨆ n, A.win (scale D n) t) :=
    hst.mono fun _ ht => A.bill_eq (scale_pos hD) (scale_tendsto D) ht
  have hm (n) := A.win_measurable (scale D n)
  refine ⟨(Measurable.iSup hm).aemeasurable.congr he.symm, ?_⟩
  apply le_trans (lintegral_mono_set Ioo_subset_Ioc_self)
  rw [lintegral_congr_ae (ae_restrict_of_ae he), lintegral_iSup hm
    (fun _ _ hij _ => A.win_anti (scale_anti hD hij))]
  apply iSup_le
  intro n
  rw [← ((g n).wbounded (scale_pos hD n) ha hc).area_eq hD.le]
  exact ENNReal.ofReal_le_ofReal (area_uniform hD ha hc g hP n)

end OAI.NumberTheory.BSD.C07.Mean.Auction
