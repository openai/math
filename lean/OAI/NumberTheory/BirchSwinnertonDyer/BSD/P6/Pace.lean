module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Y
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge

/-!
# Nominal fees

Depth is nominal: after a different-root restriction the pole transfer
is evaluated physically with *different* input and output units.
We bound the rescaled transfer fee directly here. This is the static
estimate; the time movement and polynomial-moment refinement, which
will use it in the construction of switching, are separate.

The two relevant sides of the fee are

* Negative poles: a slope from a lower bound on nominal time (the
  same one used to bound the time operation), and loss at most
  `C * rate`. This is the bound that gives prefix preservation.
* Positive poles: linear with slope also charged to rate, enough
  for the overriding high pins in the square.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open P4 Wide Cable Real

namespace Cable.Station

variable {V : Type}

/-- Bound on a nominal fee at delay `a`, with cost ceiling `c`. -/
structure Pace (D : Station V) (a c : ℝ) (f : Fee V) : Prop where
  nonneg : 0 ≤ c
  closed (v) : v ∉ D.S → f v 0 ≤ 0
  low (v) : v ∈ D.S → ∀ x, x ≤ 0 → f v x ≤ exp a * x + c
  high (v) : v ∈ D.S → ∀ x, 0 ≤ x → f v x ≤ c * (1+x)

namespace Pace

variable {D : Station V} {a c : ℝ} {f : Fee V}

lemma one (ha : a ≤ 0) (hc : 1 ≤ c) : D.Pace a c 1 where
  nonneg := zero_le_one.trans hc
  closed _ _ := le_rfl
  low _ _ x hx := by
    change x ≤ _
    nlinarith [exp_le_one_iff.mpr ha]
  high _ _ x hx := by
    change x ≤ _
    nlinarith

lemma mono (h : D.Pace a c f) {a' c'} (ha : a' ≤ a) (hc : c ≤ c') : D.Pace a' c' f where
  nonneg := h.nonneg.trans hc
  closed := h.closed
  low v hv x hx := (h.low v hv x hx).trans
    (add_le_add (mul_le_mul_of_nonpos_right (exp_le_exp.mpr ha) hx) hc)
  high v hv x hx := (h.high v hv x hx).trans (mul_le_mul_of_nonneg_right hc (by positivity))

lemma depth (h : D.Pace a c f) {d d' : ℝ} (hd : exp (-a) * (d' + c) ≤ d)
    (h0 : 0 ≤ d') {v} (hv : v ∈ D.S) : f v (-d) ≤ -d' := by
  have h₁ : 0 ≤ d := (mul_nonneg (exp_pos _).le (add_nonneg h0 h.nonneg)).trans hd
  refine (h.low v hv _ (neg_nonpos.mpr h₁)).trans ?_
  rw [mul_neg]
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hd
  linarith

lemma diag (h : D.Pace a c f) {d d' : ℝ} (hd : exp (-a) * (d' + c) ≤ d) (h0 : 0 ≤ d') :
    f.pay (D.diag (-d)) ≤ D.diag (-d') := by
  intro v
  rw [Fee.pay_apply]
  by_cases hv : v ∈ D.S
  · rw [diag_mem _ _ hv,diag_mem _ _ hv]
    exact h.depth hd h0 hv
  rw [diag_out _ _ hv,diag_out _ _ hv]
  exact h.closed v hv

lemma pole (h : D.Pace a c f) {d d' t t' : ℕ} (hd : exp (-a) * (d' + c) ≤ d)
    (ht : c * (1 + t) ≤ t') (m : Finset Bool) :
    f.pay (D.pole d t m) ≤ D.pole d' t' m := by
  intro v
  rw [Fee.pay_apply]
  by_cases hp : v = D.p
  · rw [hp,pole_p,pole_p]
    split
    · exact (h.high _ D.p_mem t (by positivity)).trans ht
    exact h.depth hd (by positivity) D.p_mem
  by_cases hq : v = D.q
  · rw [hq,pole_q,pole_q]
    split
    · exact (h.high _ D.q_mem t (by positivity)).trans ht
    exact h.depth hd (by positivity) D.q_mem
  rw [pole_ne _ _ _ _ hp hq, pole_ne _ _ _ _ hp hq]
  exact h.diag hd (by positivity) v

end Pace
end Cable.Station

open P3.Stars

namespace Epoch

variable {A B : Aster ℝ Unit}

/-- Delay explicitly realized on spoke times. For a live target this follows
from the mask delay condition. -/
structure Inclines (a : ℝ) (A B : Aster ℝ Unit) : Prop where
  same : A.root = B.root → a ≤ 0
  active : A.root ≠ B.root → ∃ t, 0 < B.wind A.root () t
  move : A.root ≠ B.root → ∀ t, 0 < B.wind A.root () t → a ≤ t

variable {a : ℝ}

lemma Inclines.of_delay (le : A ≤ B) (h : A.Delay a B) (hne : B.mask.Nonempty) :
    Inclines a A B where
  same e := by
    obtain ⟨x,hx⟩ := hne
    simpa [e] using h x hx
  active ne := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_, B.positive hx A.root ⟨le.1 A.root_mem,ne⟩⟩
  move ne t ht := by
    obtain ⟨_,_,p,rfl,-⟩ := B.vary_leaf hne ⟨le.1 A.root_mem,ne⟩ ht
    obtain ⟨x,hx,rfl,-⟩ := B.positive_iff.mp p
    exact h x hx

lemma Inclines.delay (h : Inclines a A B) (le : A ≤ B) : A.Delay a B := by
  intro x hx
  by_cases e : A.root = B.root
  · simpa [e] using h.same e
  exact h.move e _ (B.positive hx A.root ⟨le.1 A.root_mem,e⟩)

end Epoch

namespace Docking

variable (k : Docking) {A : Aster ℝ Unit} {x : ℝ}

lemma mem_times {t} :
    t ∈ (k.spoke A x).times ↔ 0 < A.wind x () (t + (k.logLen x - k.logLen A.root)) := by
  constructor
  · rintro ⟨_,h⟩
    rw [spoke_apply] at h
    exact (mul_pos_iff_of_pos_left (k.scale_pos x)).mp h
  · intro h
    exact ⟨1, by rw [spoke_apply]; exact mul_pos (k.scale_pos _) h⟩

lemma times_none {t} : t ∈ (spoke none A x).times ↔ 0 < A.wind x () t :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨1,h⟩⟩

lemma times (A : Aster ℝ Unit) (x) :
    (k.spoke A x).times =
      (fun t => t + (k.logLen A.root - k.logLen x)) '' (spoke none A x).times := by
  ext t
  rw [mem_times]
  constructor
  · exact fun h => ⟨_,times_none.mpr h, by dsimp; ring⟩
  · rintro ⟨t',h,rfl⟩
    rw [show t' + (k.logLen A.root - k.logLen x) + (k.logLen x - k.logLen A.root) = t' by ring]
    exact times_none.mp h

lemma times_nonempty (A : Aster ℝ Unit) (x) :
    (k.spoke A x).times.Nonempty ↔ ∃ t, 0 < A.wind x () t := by
  rw [times,Set.image_nonempty]
  exact exists_congr fun _ => times_none

lemma lo (h : ∃ t, 0 < A.wind x () t) :
    (k.spoke A x).lo = (spoke none A x).lo + (k.logLen A.root - k.logLen x) := by
  rw [Spoke.lo, times]
  exact (Monotone.map_csInf_of_continuousAt (by fun_prop) (by intro i j h; dsimp; gcongr)
    ((times_nonempty none A x).mpr h) (spoke_valid none A x).bddBelow).symm

lemma hi (h : ∃ t, 0 < A.wind x () t) :
    (k.spoke A x).hi = (spoke none A x).hi + (k.logLen A.root - k.logLen x) := by
  rw [Spoke.hi, times]
  exact (Monotone.map_csSup_of_continuousAt (by fun_prop) (by intro i j h; dsimp; gcongr)
    ((times_nonempty none A x).mpr h) (spoke_valid none A x).bddAbove).symm

end Docking

namespace Epoch

/-- Rescaled switch fee. -/
def fee (e : Epoch) (k : Docking) (A B : Aster ℝ Unit) : Fee (Place ℚ) :=
  ((k.physical A).uniform.primaryFee (k.physical B).uniform e.V).rescale
    (k.dil A.root) (k.dil B.root)

variable (e : Epoch) (k : Docking) {s : Finset ℝ} {A B : Aster ℝ Unit} {x : ℝ}

lemma fee_same (h : A.root = B.root) : e.fee k A B = 1 := by
  rw [fee,Aster.primaryFee_same _ (show (k.physical A).uniform.root =
    (k.physical B).uniform.root from h),h,Fee.rescale_one]

lemma fee_move (h : A.root ≠ B.root) :
    e.fee k A B = ((k.spoke B A.root).primaryFee e.V).rescale (k.dil A.root) (k.dil B.root) := by
  rw [fee,Aster.primaryFee_move _ (show (k.physical A).uniform.root ≠
    (k.physical B).uniform.root from h)]
  rfl

lemma span_lt (hB : short s B) (hx : B.Leaf x) : (k.spoke B x).span < horizon := by
  apply ((k.spoke_valid B x).span_lt_iff _ horizon_pos).mpr
  obtain ⟨a,b,l,h⟩ := (k.physical_short hB).2 x hx
  exact ⟨_,_,l,fun _ => h ()⟩

lemma cost_closed (hB : short s B) (hx : B.Leaf x) {v} (hv : v ∉ opens e.S) :
    (k.spoke B x).cost e.V v = 0 := by
  cases v with
  | infinite => exact False.elim (hv (infinite_mem_opens ..))
  | finite p =>
    have hp : p ∉ e.S := mt (finite_mem_opens _).mpr hv
    apply Spoke.cost_good _ (e.entry p hp)
    apply (span_lt k hB hx).le.trans (horizon_lt_one.le.trans (le_trans ?_ (e.hs p hp).le))
    nlinarith [T₀_large]

lemma fee_closed (hB : short s B) (le : A ≤ B) {v} (hv : v ∉ opens e.S) :
    e.fee k A B v 0 = 0 := by
  by_cases h : A.root = B.root
  · rw [fee_same _ _ h]; rfl
  have hx : B.Leaf A.root := ⟨le.1 A.root_mem,h⟩
  rw [fee_move _ _ h, Fee.rescale_apply,Toll.rescale_apply,Dilation.val_eq,mul_zero,
    Spoke.primaryFee_at_zero,e.cost_closed k hB hx hv,Dilation.down_eq,zero_div]

variable {e k} {a C T : ℝ}

lemma Inclines.lo (h : Inclines a A B) (ne : A.root ≠ B.root) :
    a ≤ (Docking.spoke none B A.root).lo :=
  le_csInf ((Docking.times_nonempty none B _).mpr (h.active ne)) fun _ ht =>
    h.move ne _ (Docking.times_none.mp ht)

lemma Bill.exp_hi (h : e.Bill C T k B x) (hp : ∃ t, 0 < B.wind x () t) :
    Real.exp (Docking.spoke none B x).hi ≤ C := by
  obtain ⟨t,ht⟩ := hp
  have pos := (exp_pos _).trans_le (h.exp t ht)
  rw [← le_log_iff_exp_le pos]
  refine csSup_le ⟨t,Docking.times_none.mpr ht⟩ fun _ g =>
    (le_log_iff_exp_le pos).mpr (h.exp _ (Docking.times_none.mp g))

lemma Bill.cost (h : e.Bill C T k B x) (hB : short s B) (hx : B.Leaf x) (v : Place ℚ) :
    (k.spoke B x).cost e.V v ≤ (3 + e.V.badBound) * C * k.scale B.root := by
  refine ((k.spoke_valid B x).cost_le e.V v).trans ?_
  have hf := (span_lt k hB hx).trans horizon_lt_one
  have step : 3 * (k.spoke B x).span + e.V.badBound ≤ 3 + e.V.badBound := by linarith
  rw [mul_assoc,mul_comm]
  exact mul_le_mul step h.height (k.spoke_valid B x).height_nonneg
    (add_nonneg (by norm_num) e.V.badBound_nonneg)

-- Both signs use the same error.
private lemma move_bound (ne : A.root ≠ B.root) (hB : short s B) (hx : B.Leaf A.root)
    (h : e.Bill C T k B A.root) {v} (hv : v ∈ opens e.S) (x t t' : ℝ)
    (hs : (k.spoke B A.root).shiftFee v (k.scale A.root * x)
        ≤ exp t * (k.scale A.root * x) + (k.spoke B A.root).overhead v)
    (ht : exp t * k.scale A.root = exp t' * k.scale B.root) :
    e.fee k A B v x ≤ exp t' * x + (4 + e.V.badBound) * C := by
  rw [fee_move _ _ ne,Fee.rescale_apply,Toll.rescale_apply,Dilation.down_eq,Dilation.val_eq,
    Spoke.primaryFee_apply]
  apply (div_le_iff₀ (k.scale_pos B.root)).mpr
  rw [← mul_assoc,ht] at hs
  refine (add_le_add (hs.trans (add_le_add le_rfl (h.overhead _ hv))) (h.cost hB hx v)).trans_eq ?_
  ring

lemma Bill.pace (hx : B.Leaf A.root) (hB : short s B) (ha : Inclines a A B)
    (hle : A ≤ B) (h : e.Bill C T k B A.root) (hC : 0 ≤ C) :
    e.station.Pace a ((4 + e.V.badBound) * C) (e.fee k A B) where
  nonneg := by have := e.V.badBound_nonneg; positivity
  closed _ hv := (e.fee_closed k hB hle hv).le
  low v hv x p := by
    refine (move_bound hx.2 hB hx h hv x _ (Docking.spoke none B A.root).lo
      (Spoke.shiftFee_nonpos_le _ _ (mul_nonpos_of_nonneg_of_nonpos (k.scale_pos _).le p)) ?_).trans ?_
    · rw [k.lo (ha.active hx.2), k.exp_shift]
    exact add_le_add (mul_le_mul_of_nonpos_right (exp_le_exp.mpr (ha.lo hx.2)) p) le_rfl
  high v hv x p := by
    refine (move_bound hx.2 hB hx h hv x _ (Docking.spoke none B A.root).hi
      (Spoke.shiftFee_nonneg_le _ _ (mul_nonneg (k.scale_pos _).le p)) ?_).trans ?_
    · rw [k.hi (ha.active hx.2), k.exp_shift]
    rw [mul_add, mul_one, add_comm]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_right ((h.exp_hi (ha.active hx.2)).trans
      (le_mul_of_one_le_left hC (by linarith [e.V.badBound_nonneg]))) p

/-- Uniform incoming switch-fee bound. No source control required. -/
theorem Good.pace {I : Type} {b : Bgt I} {k : I → Docking} {q : I → ℝ} {B : I → Short s}
    (h : e.Good b k q B) :
    ∃ c, 0 < c ∧ ∀ i (A : Aster ℝ Unit), A ≤ (B i).val → ∀ a, Inclines a A (B i) →
      e.station.Pace a (c * b.rate i) (e.fee (k i) A (B i)) := by
  obtain ⟨c,hc,h⟩ := h.charge
  refine ⟨max 1 ((4 + e.V.badBound) * c), zero_lt_one.trans_le (le_max_left ..),
    fun i A le a ha => ?_⟩
  by_cases eq : A.root = (B i).val.root
  · rw [fee_same _ _ eq]
    exact Station.Pace.one (ha.same eq) (one_le_mul_of_one_le_of_one_le
      (le_max_left ..) (b.one_le_rate i))
  have hx : (B i).val.Leaf A.root := ⟨le.1 A.root_mem,eq⟩
  apply Station.Pace.mono ((h i _ hx).pace hx (B i).property ha le
    (mul_nonneg hc.le (b.rate_pos i).le)) le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (b.rate_pos i).le

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
