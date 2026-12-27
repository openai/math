module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Grid

/-! The ordered coefficient group H and its extended-real counterpart.
We'll certify a cost separately from above and below. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open Grid

variable {G : Grid}

/-- One-sided comparisons mod sums of absolute errors. -/
def Below (f g : G.I → EReal) : Prop :=
  ∃ e, Grid.Small e ∧ ∀ᶠ i in G.F, f i ≤ g i + (e i : EReal)

namespace Below
variable {f g h k : G.I → EReal}

theorem of_le (h : ∀ᶠ i in G.F, f i ≤ g i) : Below f g :=
  ⟨_,Grid.Small.zero,by simpa⟩

theorem refl (f : G.I → EReal) : Below f f :=
  of_le (Eventually.of_forall fun _ => le_rfl)

theorem trans (h₁ : Below f g) (h₂ : Below g h) : Below f h := by
  obtain ⟨e,se,he⟩ := h₁
  obtain ⟨d,sd,hd⟩ := h₂
  refine ⟨_,sd.add se,?_⟩
  filter_upwards [he,hd] with i he hd
  rw [EReal.coe_ennreal_add, ← add_assoc]
  exact he.trans (add_le_add_left hd _)

theorem add (h₁ : Below f g) (h₂ : Below h k) :
    Below (fun i => f i + h i) (fun i => g i + k i) := by
  obtain ⟨e,se,he⟩ := h₁
  obtain ⟨d,sd,hd⟩ := h₂
  refine ⟨_,se.add sd,?_⟩
  filter_upwards [he,hd] with i he hd
  rw [EReal.coe_ennreal_add, add_add_add_comm]
  exact add_le_add he hd

theorem not_top (h : Below f g) (hg : ∀ᶠ i in G.F, g i ≠ ⊤) :
    ∀ᶠ i in G.F, f i ≠ ⊤ := by
  obtain ⟨e,se,he⟩ := h
  filter_upwards [he,se.finite,hg] with i he se hg
  exact ne_top_of_le_ne_top (EReal.add_ne_top hg (by simpa)) he

theorem not_bot (h : Below f g) (hf : ∀ᶠ i in G.F, f i ≠ ⊥) :
    ∀ᶠ i in G.F, g i ≠ ⊥ := by
  obtain ⟨e,_,he⟩ := h
  filter_upwards [he,hf] with i he hf
  rintro hh
  rw [hh, EReal.bot_add] at he
  exact hf (le_bot_iff.mp he)

end Below

def priceRel (G : Grid) : Setoid (G.I → EReal) where
  r f g := Below f g ∧ Below g f
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, fun h => h.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

def Price (G : Grid) := Quotient (priceRel G)

def offer (f : G.I → EReal) : Price G := Quotient.mk _ f

instance : Zero (Price G) := ⟨offer 0⟩
instance : Add (Price G) :=
  ⟨Quotient.lift₂ (fun f g => offer (f+g)) fun _ _ _ _ h k =>
    Quotient.sound ⟨h.1.add k.1, h.2.add k.2⟩⟩

instance : LE (Price G) :=
  ⟨Quotient.lift₂ Below fun _ _ _ _ h k => propext
    ⟨fun w => h.2.trans (w.trans k.1), fun w => h.1.trans (w.trans k.2)⟩⟩

instance : PartialOrder (Price G) where
  le_refl a := Quotient.inductionOn a (fun _ => Below.refl _)
  le_trans a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h k => Below.trans h k)
  le_antisymm a b := Quotient.inductionOn₂ a b (fun _ _ h k => Quotient.sound ⟨h,k⟩)

instance : AddCommMonoid (Price G) where
  nsmul := nsmulRec
  zero_add a := Quotient.inductionOn a (fun _ => congrArg offer (zero_add _))
  add_zero a := Quotient.inductionOn a (fun _ => congrArg offer (add_zero _))
  add_comm a b := Quotient.inductionOn₂ a b (fun _ _ => congrArg offer (add_comm _ _))
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => congrArg offer (add_assoc _ _ _))

instance : IsOrderedAddMonoid (Price G) where
  add_le_add_left a b h c := by
    revert h
    exact Quotient.inductionOn₃ a b c (fun _ _ _ h => Below.add h (.refl _))

theorem offer_le {f g : G.I → EReal} :
    offer f ≤ offer g ↔ Below f g := Iff.rfl

theorem offer_mono {f g : G.I → EReal} (h : ∀ᶠ i in G.F, f i ≤ g i) :
    offer f ≤ offer g := Below.of_le h

theorem offer_eq {f g : G.I → EReal} (h : ∀ᶠ i in G.F, f i = g i) :
    offer f = offer g := le_antisymm (offer_mono (h.mono fun _ h => h.le)) (offer_mono (h.mono fun _ h => h.ge))

@[simp] theorem offer_add (f g : G.I → EReal) :
    offer (fun i => f i + g i) = offer f + offer g := rfl

abbrev H (G : Grid) := AddUnits (Price G)

def rep : (G.I → ℝ) →+ H G where
  toFun f :=
    { val := offer (fun i => ↑(f i))
      neg := offer (fun i => ↑(-f i))
      val_neg := by rw [← offer_add]; simp [-offer_add,-EReal.coe_neg,← EReal.coe_add]; rfl
      neg_val := by rw [← offer_add]; simp [-offer_add,-EReal.coe_neg,← EReal.coe_add]; rfl }
  map_zero' := AddUnits.ext rfl
  map_add' f g := AddUnits.ext <| offer_eq (Eventually.of_forall fun _ => EReal.coe_add ..)

theorem rep_val (f : G.I → ℝ) : (rep f).val = offer (fun i => ↑(f i)) := rfl

theorem rep_mono {f g : G.I → ℝ} (h : ∀ᶠ i in G.F, f i ≤ g i) : rep f ≤ rep g :=
  offer_mono (h.mono fun _ hi => EReal.coe_le_coe hi)

theorem rep_congr {f g : G.I → ℝ} (h : ∀ᶠ i in G.F, f i = g i) : rep f = rep g :=
  AddUnits.ext <| offer_eq (h.mono fun _ hi => congrArg _ hi)

theorem offer_real {f : G.I → EReal} (ht : ∀ᶠ i in G.F, f i ≠ ⊤) (hb : ∀ᶠ i in G.F, f i ≠ ⊥) :
    offer f = (rep fun i => (f i).toReal).val :=
  offer_eq ((ht.and hb).mono fun _ hi => (EReal.coe_toReal hi.1 hi.2).symm)

theorem rep_surjective (x : H G) : ∃ f, rep f = x := by
  obtain ⟨f,hf⟩ : ∃ f, offer f = x.val := Quotient.exists_rep _
  obtain ⟨g,hg⟩ : ∃ g, offer g = x.neg := Quotient.exists_rep _
  have e : offer (fun i => f i + g i) = offer (fun _ => 0) := by rw [offer_add,hf,hg,x.val_neg]; rfl
  have ed := (offer_le.mp e.le).not_top (Eventually.of_forall (by simp))
  have eb := (offer_le.mp e.ge).not_bot (Eventually.of_forall (by simp))
  refine ⟨_,AddUnits.ext <| (offer_real (f := f) ?_ ?_).symm.trans hf⟩
  · filter_upwards [ed,eb] with i ht hb
    intro h
    by_cases k : g i = ⊥
    · simp [k] at hb
    simp [h,k] at ht
  · filter_upwards [eb] with i hb
    intro h
    simp [h] at hb

theorem rep_le {f g : G.I → ℝ} :
    rep f ≤ rep g ↔ Grid.Small (fun i => ENNReal.ofReal (f i - g i)) := by
  rw [← AddUnits.val_le_val, rep_val, rep_val, offer_le]
  constructor
  · rintro ⟨e,se,he⟩
    refine se.mono ?_
    filter_upwards [he,se.finite] with i hi fin
    rw [← EReal.coe_ennreal_toReal fin, ← EReal.coe_add] at hi
    exact ENNReal.ofReal_le_of_le_toReal (sub_le_iff_le_add'.mpr (by exact_mod_cast hi))
  · intro s
    refine ⟨_,s,Eventually.of_forall fun i => ?_⟩
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add'.mp (by rw [ENNReal.toReal_ofReal']; exact le_max_left ..)

theorem rep_eq {f g : G.I → ℝ} :
    rep f = rep g ↔ Grid.Small (fun i => ENNReal.ofReal |f i - g i|) := by
  rw [le_antisymm_iff, rep_le, rep_le]
  constructor
  · rintro ⟨h,k⟩
    refine (h.add k).mono (Eventually.of_forall fun i => ?_)
    rcases abs_choice (f i - g i) with a|a
    · rw [a]; exact le_self_add
    · rw [a,neg_sub]; exact le_add_self
  · intro h
    exact ⟨h.mono (Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _)),
      h.mono (Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm]; exact le_abs_self _))⟩

def Grid.seq (G : Grid) : (ℕ → ℝ) →+ H G where
  toFun f := rep (fun i => f i.row)
  map_zero' := map_zero rep
  map_add' _ _ := map_add rep _ _

def std : ℝ →+ H Grid.standard where
  toFun x := Grid.standard.seq (fun _ => x)
  map_zero' := map_zero _
  map_add' _ _ := map_add Grid.standard.seq _ _

theorem seq_eq [G.Sparse] {f g} :
    G.seq f = G.seq g ↔ Tendsto (fun r => f r - g r) atTop (𝓝 0) := by
  change rep _ = rep _ ↔ _
  rw [rep_eq,G.small_sparse]
  refine ⟨fun h => tendsto_zero_iff_norm_tendsto_zero.mpr ?_, fun h => ?_⟩
  · simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h
  · simpa using! (ENNReal.continuous_ofReal.tendsto _).comp h.abs

theorem seq_std {f} {x} : Grid.standard.seq f = std x ↔ Tendsto f atTop (𝓝 x) := by
  change standard.seq f = standard.seq (fun _ => x) ↔ _
  rw [seq_eq]
  exact ⟨fun h => by simpa using h.add_const x,
    fun h => by simpa using h.sub_const x⟩

theorem std_inj : Function.Injective std :=
  fun _ _ h => tendsto_nhds_unique tendsto_const_nhds (seq_std.mp h)

theorem rep_sparse [G.Sparse] (f : G.I → ℝ) :
    rep f = G.seq (fun r => f ⟨r,G.start r⟩) :=
  rep_congr (G.eventually_sparse.mpr (Eventually.of_forall fun _ => rfl))

/-! Moderate growth -/

open Real

theorem Grid.large (G : Grid) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in G.F, c ≤ exp (a*i.T) :=
  (tendsto_exp_atTop.comp (G.tendsto_T.const_mul_atTop ha)).eventually (eventually_ge_atTop _)

def ceiling (G : Grid) (a : ℝ) := rep (fun i : G.I => exp (a*i.T))

def Moderate (x : H G) : Prop :=
  ∀ ε > 0, -ceiling G ε ≤ x ∧ x ≤ ceiling G ε

namespace Moderate

variable {x y : H G}

theorem neg (hx : Moderate x) : Moderate (-x) :=
  fun ε h => ⟨neg_le_neg (hx ε h).2, neg_le.mp (hx ε h).1⟩

theorem twice {ε : ℝ} (h : 0 < ε) :
    ceiling G (ε/2) + ceiling G (ε/2) ≤ ceiling G ε := by
  unfold ceiling
  rw [← map_add]
  refine rep_mono ?_
  filter_upwards [G.large (half_pos h) 2] with i hi
  rw [Pi.add_apply, ← two_mul]
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
  rw [← exp_add, ← add_mul, add_halves]

theorem add (hx : Moderate x) (hy : Moderate y) : Moderate (x+y) := by
  intro ε h
  exact ⟨(neg_le_neg (twice h)).trans (by rw [neg_add]; exact add_le_add (hx _ (half_pos h)).1 (hy _ (half_pos h)).1),
    (add_le_add (hx _ (half_pos h)).2 (hy _ (half_pos h)).2).trans (twice h)⟩

theorem sub (hx : Moderate x) (hy : Moderate y) : Moderate (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem sandwich {z : H G} (hx : Moderate x) (hy : Moderate y) (h : x ≤ z) (k : z ≤ y) :
    Moderate z := fun ε he => ⟨(hx ε he).1.trans h,k.trans (hy ε he).2⟩

private theorem half_bound {f : G.I → ℝ} {ε : ℝ} (he : 0 < ε)
    (h : rep f ≤ ceiling G (ε/2)) :
    ∀ᶠ i in G.F, f i ≤ exp (ε*i.T) := by
  filter_upwards [(rep_le.mp h).tendsto.eventually (ge_mem_nhds zero_lt_one), G.large (half_pos he) 2]
    with i hi htwo
  have w : f i - exp (ε/2*i.T) ≤ 1 := by simpa using hi
  rw [show ε*i.T = ε/2*i.T + ε/2*i.T by ring,exp_add]
  nlinarith

theorem bound {f : G.I → ℝ} (h : Moderate (rep f)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in G.F, |f i| ≤ exp (ε*i.T) := by
  obtain ⟨lo,hi⟩ := h _ (half_pos he)
  rw [neg_le, ← map_neg] at lo
  filter_upwards [half_bound he lo,half_bound he hi] with i lo hi
  exact abs_le.mpr ⟨neg_le.mp lo,hi⟩

theorem of_bound {f : G.I → ℝ} (h : ∀ ε > 0, ∀ᶠ i in G.F, |f i| ≤ exp (ε*i.T)) :
    Moderate (rep f) := by
  intro ε he
  unfold ceiling
  rw [← map_neg]
  exact ⟨rep_mono ((h ε he).mono fun _ hi => (abs_le.mp hi).1),
    rep_mono ((h ε he).mono fun _ hi => (abs_le.mp hi).2)⟩

theorem const (x : ℝ) : Moderate (rep (fun _ : G.I => x)) :=
  of_bound (fun _ he => G.large he _)

theorem zero : Moderate (0 : H G) := by rw [← map_zero rep]; exact const _

end Moderate

/-! Capacity charges -/

def fee (c : G.I → ℝ≥0∞) := offer (fun i => (c i : EReal))

theorem fee_mono' {f g : G.I → ℝ≥0∞} (h : ∀ᶠ i in G.F, f i ≤ g i) :
    fee f ≤ fee g :=
  offer_mono (h.mono fun _ hi => by exact_mod_cast hi)

theorem fee_mono {f g : G.I → ℝ≥0∞} (h : ∀ i, f i ≤ g i) :
    fee f ≤ fee g := fee_mono' (Eventually.of_forall h)

theorem fee_zero : fee (fun _ : G.I => 0) = 0 :=
  offer_eq (Eventually.of_forall fun _ => EReal.coe_ennreal_zero)

theorem fee_nonneg (f : G.I → ℝ≥0∞) : 0 ≤ fee f := fee_zero ▸ fee_mono fun _ => zero_le

theorem fee_add (f g : G.I → ℝ≥0∞) :
    fee (fun i => f i + g i) = fee f + fee g :=
  offer_eq (Eventually.of_forall fun _ => EReal.coe_ennreal_add ..)

theorem fee_small {f : G.I → ℝ≥0∞} (hf : Grid.Small f) : fee f = 0 := by
  refine le_antisymm ?_ (fee_nonneg f)
  exact offer_le.mpr ⟨_,hf, Eventually.of_forall fun _ => (zero_add _).ge⟩

theorem fee_finite {f : G.I → ℝ≥0∞} {x : H G} (h : fee f ≤ x.val) :
    ∀ᶠ i in G.F, f i ≠ ⊤ := by
  obtain ⟨g,rfl⟩ := rep_surjective x
  simpa using (offer_le.mp h).not_top (Eventually.of_forall (by simp))

theorem fee_real {f : G.I → ℝ≥0∞} (h : ∀ᶠ i in G.F, f i ≠ ⊤) :
    fee f = (rep (fun i => (f i).toReal)).val :=
  offer_eq (h.mono fun _ hi => (EReal.coe_ennreal_toReal hi).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
