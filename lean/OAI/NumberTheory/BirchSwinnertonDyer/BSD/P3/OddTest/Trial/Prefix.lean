module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote

/-!
# The finite obstruction map and its price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial

open SharedCat CategoryTheory Limits Common Real
open scoped ENNReal

variable (T : Trial C)
variable {U : Actual C}

abbrev half := mu₁ T.two

lemma card_half : Nat.card T.half.ab.obj = 2 := by
  exact muRep.card ℚ 2

abbrev fin (q : T.S) : Place ℚ := .finite q.val

lemma fin_mem (q) : T.fin q ∈ T.region := by
  exact q.property

lemma fin_ne (q) : T.fin q ≠ arch := by intro h; cases h

lemma cases_place (v) (h : v ∈ T.region) : v = arch ∨ ∃ q, v = T.fin q := by
  cases v with
  | infinite => exact Or.inl (congrArg _ (Subsingleton.elim _ _))
  | finite w => exact Or.inr ⟨⟨w,h⟩,rfl⟩


lemma lift_zero {V : Actual C} {ι : Type} [Fintype ι] {F : ι → Actual C}
    {x : ∀ i, U ⟶ F i} {f : V ⟶ U} (h : f ≫ biproduct.lift x = 0) (i) :
    f ≫ x i = 0 := by
  rw [← biproduct.lift_π x, ← Category.assoc, h, zero_comp]

variable (a : T.Arc) (c : ℝ)

/-- Raw prefixes, through zero at the finite places in S. -/
abbrev Tab :=
  ⨁ fun q : T.S => (T.band T.half a (T.fin q)).B (-c) 0

def Bound (z : U ⟶ T.G T.half a) : Prop :=
  ∀ q, At (T.band T.half a (T.fin q)) (-c) (z ≫ T.loc T.half a (T.fin q))

/-- If the poles are bounded by c, the prefix readings apply. -/
lemma test_tab (z : U ⟶ T.G T.half a) (h : T.Bound a c z) :
    ∃ test : U ⟶ T.Tab a c, ∀ {V : Actual C} (f : V ⟶ U),
      f ≫ test = 0 → T.Bound a 0 (f ≫ z) := by
  obtain ⟨t,h⟩ := Classical.skolem.mp h
  refine ⟨biproduct.lift fun q => t q ≫ (T.band T.half a (T.fin q)).jetπ _ _,?_⟩
  intro V f k q
  rw [Category.assoc, neg_zero, ← h, ← Category.assoc, At.jet,
    Category.assoc]
  exact lift_zero k q


abbrev reserve := T.S.card * (T.D.volume * log 2)

lemma reserve_nonneg : 0 ≤ T.reserve := by
  unfold reserve
  have := T.D.volume_pos
  positivity

private lemma price (hc : 0 ≤ c) :
    elen (T.Tab a c) =
      ENNReal.ofReal (T.reserve * (c * harvest a.val) / T.D.area a.val) := by
  have fee (v) :
      elen ((T.band T.half a v).B (-c) 0) =
        ENNReal.ofReal (T.D.volume * log 2 * (c * harvest a.val) / T.D.area a.val) := by
    rw [← ENNReal.ofReal_toReal (T.D.finite_B _ v _ _ a.valid)]
    congr 1
    rw [eq_div_iff (T.D.area_pos _).ne',T.D.rrB _ _ _ _ a.valid,T.card_half,
      Nat.cast_ofNat,zero_sub,neg_neg,max_eq_left hc]
  rw [Tab,elen_biproduct]
  simp only [fee,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  symm
  rw [reserve,mul_assoc (T.S.card : ℝ),mul_div_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]


lemma price_vertex (i : T.I) (hc : 0 ≤ c) :
    elen (T.Tab (T.pt i) c) = ENNReal.ofReal (T.reserve * c / C.R.b) := by
  rw [T.price _ _ hc]
  simp [harvest,Raw.leaves,Sheet.area,Stars.Aster.single]

lemma price_edge (e : T.E) (hc : 0 ≤ c) :
    elen (T.Tab e.a c) = ENNReal.ofReal (T.reserve * (c * e.u.mass) / C.R.b^2) := by
  have l : Raw.leaves e.a.val = {e.lf.val} := T.leaves e
  rw [T.price _ _ hc,harvest,l,Finset.prod_singleton,Sheet.area,e.face,
    Finset.prod_pair (different e.ne),sq]
  simp


variable (t : T.Starter) (e : T.E)

abbrev depth := (T.baseCase t).bill e

lemma depth_nonneg : 0 ≤ T.depth t e := by
  unfold depth Measure.bill
  refine add_nonneg (add_nonneg (mul_nonneg ?_ T.scale_nonneg) ?_) (e.u.toll_nonneg ..)
  · exact e.valid.height_nonneg
  unfold Measure.expense
  positivity

/-- The finite pole obstruction target. -/
abbrev Obstruction := T.Tab e.a (T.depth t e)

/-- The obstruction test on $J_E(2)$. -/
lemma test :
    ∃ f : T.JE e dyad 1 ⟶ T.Obstruction t e, ∀ {V : Actual C}
      (g : V ⟶ T.JE e dyad 1), g ≫ f = 0 → T.Bound e.a 0 (g ≫ (T.baseCase t).admit e) := by
  apply T.test_tab
  have h : (T.baseCase t).Member e ((T.baseCase t).admit e) := ⟨_,Category.id_comp _⟩
  exact fun q => h.finite (T.fin_mem q) (T.fin_ne q)

open P2 P4 Stars Filter Real

/-! ## Moving a spoke in time -/

variable {w : Spoke}

private lemma skin_aux (x : ℝ) (p q : Seam)
    (h : ∀ g t, q ⟨t,g⟩ = p ⟨t-x,g⟩) : q.skin ≤ p.skin := by
  have hp : P1.HasDecay 0 p.rawFibers := by
    simpa only [sub_self] using! (p.smooth.hasDecay le_rfl).rawFibers
  have e : q.rawFibers = fun g t => p.rawFibers g (t-x) := by ext; exact h _ _
  rw [Seam.skin,Seam.skin,e]
  simpa using hp.norm_shift x 1

private lemma skin (x : ℝ) (p q : Seam)
    (h : ∀ g t, q ⟨t,g⟩ = p ⟨t-x,g⟩) : q.skin = p.skin := by
  refine le_antisymm (skin_aux x p q h) (skin_aux (-x) q p ?_)
  intro g t
  rw [h]
  simp

lemma skin_shift (hw : w.Valid) (x : ℝ) :
    (w.shift x).seam.skin = w.seam.skin :=
  skin x _ _ fun _ _ => by simp [(hw.shift x).apply,hw.apply]

lemma skin_transpose (hw : w.Valid) (x : ℝ) :
    (w.shift x).seam.transpose.skin = exp x * w.seam.transpose.skin := by
  rw [← Seam.skin_smul _ (exp_pos x)]
  refine skin (-x) _ _ fun g t => ?_
  simp [Profile.transpose_apply,TimeType.R,(hw.shift x).apply,hw.apply]
  rw [sub_eq_add_neg,add_comm (-t),exp_add]
  field_simp

lemma height_shift_le (hw : w.Valid) (x : ℝ) :
    (w.shift x).height ≤ exp x * w.height := by
  apply Spoke.height_le
  intro g t
  simpa [← mul_assoc,← exp_add] using
    mul_le_mul_of_nonneg_left (hw.le_height g (t-x)) (exp_pos x).le

lemma overhead_shift (hw : w.Valid) (h : w ≠ 0) (x : ℝ) (v) :
    (w.shift x).overhead v = exp x * w.overhead v := by
  simp only [Spoke.overhead, Spoke.price, Seam.price, Spoke.revPrice,
    skin_shift hw, skin_transpose hw, hi_shift hw h, lo_shift hw h,
    exp_add, exp_neg, zero_add, mul_max_of_nonneg _ _ (exp_pos x).le]
  congr 1
  · ring
  · field_simp

private lemma small (A : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x in atBot, exp x * A ≤ ε := by
  have h := tendsto_exp_atBot.mul_const A
  rw [zero_mul] at h
  exact h.eventually (ge_mem_nhds pos)


lemma toll_shift (hw : w.Valid) (h : w ≠ 0) (x) (v) (s) :
    (w.shift x).toll v s = exp x * w.toll v s := by
  rw [Spoke.toll,Spoke.toll]
  split
  · simp
  simp only [Spoke.price,Seam.price,skin_shift hw,hi_shift hw h,exp_add]
  ring


lemma height_fee (hw : w.Valid) (x : ℝ) :
    (w.shift x).height ≤ exp (x + w.height) := by
  rw [exp_add]
  exact (height_shift_le hw x).trans
    (mul_le_mul_of_nonneg_left (Road.cap_self _) (exp_pos _).le)

private abbrev cap (w : Spoke) :=
  w.height * T.scale + (T.baseCase t).expense T.P.A w.height +
    w.toll atTwo (-(1+w.mass))

variable {e}
private lemma depth_shift (hw : w.Valid) (h : w ≠ 0)
    {x} (cutoff : e.c = x + w.height) (shift : e.u = w.shift x) :
    T.depth t e ≤ exp x * T.cap t w := by
  rw [depth, Measure.bill, cap, cutoff, shift, Spoke.mass_shift hw,
    toll_shift hw h, Measure.expense, Measure.expense, exp_add]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (height_shift_le hw x) T.scale_nonneg)
    le_rfl) le_rfl).trans ?_
  exact le_of_eq (by ring)

/-- As the translation grows, obstruction cost tends to zero.
Here choose the indicated cutoff in the J definition, exponentially
decreasing in physical units. -/
lemma vanishing (hw : w.Valid) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ x in atBot, ∀ e : T.E, e.c = x + w.height → e.u = w.shift x →
      elen (T.Obstruction t e) ≤ ENNReal.ofReal δ := by
  filter_upwards [small (T.reserve * (T.cap t w * w.mass) / C.R.b ^ 2) pos]
    with x hx e cutoff shift
  rw [T.price_edge _ _ (T.depth_nonneg t e),shift,Spoke.mass_shift hw]
  refine ENNReal.ofReal_le_ofReal (?_ : _ ≤ δ)
  rcases eq_or_ne w 0 with rfl|h
  · simpa using pos.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (T.depth_shift t hw h cutoff shift) w.mass_nonneg)
    T.reserve_nonneg) (sq_nonneg _)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl) hx

def Cheap (w : Spoke) (ε : ℝ) : Prop :=
  ∀ (q : T.S) (s : ℝ), 0 ≤ s → w.shiftFee (T.fin q) s ≤ ε * (s+1)

lemma eventually_cheap (hw : w.Valid) (h : w ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x in atBot, T.Cheap (w.shift x) ε := by
  unfold Cheap
  rw [eventually_all]
  intro q
  filter_upwards [small (exp w.hi) pos, small (w.overhead (T.fin q)) pos]
    with x hi ov s hs
  refine ((w.shift x).shiftFee_nonneg_le _ hs).trans ?_
  rw [hi_shift hw h, overhead_shift hw h, add_comm w.hi x, exp_add, mul_add,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_right hi hs) ov

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
