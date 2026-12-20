module
public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C07.Pair.Simplex
import OAI.NumberTheory.BSD.C07.Pair.Mass
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

namespace OAI.NumberTheory.BSD.C07

/-- Length fraction as function of log-frequency and age. -/
structure BoxFrac (B : Box) (f : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg (z) : 0 ≤ f z
  le_one {z} : z ∈ B.Ioc → f z ≤ 1

variable {B b : Box} {f g : ℝ × ℝ → ℝ}

namespace BoxFrac

theorem one : BoxFrac B (fun _ => 1) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

theorem mul (h : BoxFrac B f) (k : BoxFrac B g) :
    BoxFrac B (fun z => f z * g z) :=
  ⟨h.measurable.mul k.measurable, fun z => mul_nonneg (h.nonneg z) (k.nonneg z),
    fun hz => (mul_le_of_le_one_left (k.nonneg _) (h.le_one hz)).trans (k.le_one hz)⟩

theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℝ × ℝ → ℝ}
    (h : ∀ i ∈ s, BoxFrac B (f i)) : BoxFrac B (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (B := B))
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem subbox (h : BoxFrac B f) (hb : b ≤ B) : BoxFrac b f :=
  ⟨h.measurable, h.nonneg, fun hz => h.le_one (Box.Ioc_subset_of_le hb hz)⟩

theorem integrable (h : BoxFrac B f) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ B.Ioc) : Integrable f μ :=
  Integrable.of_bound h.measurable.aestronglyMeasurable 1 <|
    hμ.mono fun z hz => (Real.norm_of_nonneg (h.nonneg z)).trans_le (h.le_one hz)

theorem integrable_vol (h : BoxFrac B f) : Integrable f B.vol :=
  h.integrable B.ae_vol

theorem integrable_boxMass {L : Type*} [RankLat L] (h : BoxFrac B f)
    (slot : Box → L) (X : L) : Integrable f (boxMass B slot X) :=
  h.integrable (ae_boxMass ..)

end BoxFrac

section diag

/-- Fraction for a diagonal, used at thresholds at most the harmonic width. -/
def diagFrac (a c l e : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (e - l * z.2) 0 / harm (Real.exp z.1 * a) c

variable {a c l e : ℝ}

theorem harm_pos_exp (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    0 < harm (Real.exp t * a) c :=
  harm_pos (mul_pos (Real.exp_pos _) ha) hc

theorem harm_lower_le {I : Band} (ha : 0 < a) (hc : 0 < c) {t : ℝ} (ht : I.lo ≤ t) :
    harm (I.lower * a) c ≤ harm (Real.exp t * a) c :=
  harm_mono (mul_pos I.lower_pos ha) hc
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) ha.le) le_rfl

theorem continuous_harm_exp (ha : 0 < a) (hc : 0 < c) :
    Continuous (fun t => harm (Real.exp t * a) c) := by
  unfold harm
  fun_prop (disch := intro; positivity)

theorem diagFrac_nonneg (ha : 0 < a) (hc : 0 < c) (l e : ℝ) (z : ℝ × ℝ) :
    0 ≤ diagFrac a c l e z :=
  div_nonneg (le_max_right ..) (harm_pos_exp ha hc _).le

theorem diagFrac_continuous (ha : 0 < a) (hc : 0 < c) (l e : ℝ) :
    Continuous (diagFrac a c l e) :=
  Continuous.div (by fun_prop)
    ((continuous_harm_exp ha hc).comp continuous_fst)
    (fun _ => (harm_pos_exp ha hc _).ne')

theorem diagFrac_le (ha : 0 < a) (hc : 0 < c) (hl : 0 ≤ l)
    {z : ℝ × ℝ} (hz : z ∈ B.Ioc) :
    diagFrac a c l e z ≤ max e 0 / harm (B.band.lower * a) c :=
  div_le_div₀ (le_max_right ..)
    (max_le_max (sub_le_self e (mul_nonneg hl hz.2.1.le)) le_rfl)
    (harm_pos (mul_pos B.band.lower_pos ha) hc)
    (harm_lower_le ha hc hz.1.1.le)

theorem boxFrac_diag (ha : 0 < a) (hc : 0 < c) (hl : 0 ≤ l)
    (he : e ≤ harm (B.band.lower * a) c) : BoxFrac B (diagFrac a c l e) :=
  have hh := harm_pos (mul_pos B.band.lower_pos ha) hc
  ⟨(diagFrac_continuous ha hc l e).measurable, diagFrac_nonneg ha hc l e,
    fun hz => (diagFrac_le ha hc hl hz).trans ((div_le_one hh).mpr (max_le he hh.le))⟩

end diag

section cone
variable {ι : Type*} [Fintype ι]

/-- Fraction for total-budget cone, used at thresholds at most every harmonic width. -/
def coneFrac (a c : ι → ℝ) (l e : ℝ) (z : ℝ × ℝ) : ℝ :=
  simplex (Fintype.card ι) (e - l * z.2) / ∏ i, harm (Real.exp z.1 * a i) (c i)

theorem coneFrac_prod [Nonempty ι] (a c : ι → ℝ) (l e : ℝ) (z : ℝ × ℝ) :
    coneFrac a c l e z =
      (∏ i, diagFrac (a i) (c i) l e z) / (Fintype.card ι).factorial := by
  rw [coneFrac, simplex_eq Fintype.card_pos.ne']
  unfold diagFrac
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_right_comm]

theorem coneFrac_unique [Subsingleton ι] (a c : ι → ℝ) (i : ι) (l e : ℝ) :
    coneFrac a c l e = diagFrac (a i) (c i) l e := by
  let : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
  funext z
  simp only [coneFrac_prod, Fintype.card_unique, Fintype.prod_unique, Nat.factorial_one,
    Nat.cast_one, div_one]
  rfl

variable {a c : ι → ℝ} {l e : ℝ}

theorem coneFrac_continuous [Nonempty ι] (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (l e : ℝ) :
    Continuous (coneFrac a c l e) := by
  rw [show coneFrac a c l e = _ from funext (coneFrac_prod a c l e)]
  exact Continuous.div_const (continuous_finsetProd _ fun i _ => diagFrac_continuous (ha i) (hc i) l e) _

theorem boxFrac_cone (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (hl : 0 ≤ l)
    (he : ∀ i, e ≤ harm (B.band.lower * a i) (c i)) :
    BoxFrac B (coneFrac a c l e) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    unfold coneFrac
    simp only [Fintype.card_eq_zero, Finset.univ_eq_empty, Finset.prod_empty, div_one]
    exact ⟨(simplex_measurable 0).comp (by fun_prop), fun _ => simplex_nonneg _ _,
      fun _ => by rw [simplex_zero]; split <;> simp⟩
  | inr h =>
    have hp := BoxFrac.prod (s := Finset.univ)
      (f := fun i => diagFrac (a i) (c i) l e)
      (fun i _ => boxFrac_diag (ha i) (hc i) hl (he i))
    have hf : (1 : ℝ) ≤ (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
    refine ⟨(coneFrac_continuous ha hc l e).measurable, fun z => ?_, fun {z} hz => ?_⟩
    · rw [coneFrac_prod]
      exact div_nonneg (hp.nonneg z) (zero_le_one.trans hf)
    · rw [coneFrac_prod]
      exact (div_le_one (zero_lt_one.trans_le hf)).mpr ((hp.le_one hz).trans hf)

end cone

variable {L : Type*} [RankLat L]

theorem BoxFrac.real_withDensity (h : BoxFrac B f)
    (μ : Measure (ℝ × ℝ)) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (μ.withDensity (fun z => ENNReal.ofReal (f z))).real s = ∫ z in s, f z ∂μ := by
  rw [Measure.real, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall h.nonneg)
    h.measurable.aestronglyMeasurable).symm

/-- Length formula on all stable masks of specified kind `P`. -/
structure ConeLen (B : Box) (slot : Box → L) (X : L) (f : ℝ × ℝ → ℝ) (P : L → Prop) : Prop where
  box : BoxLaw B slot
  stable : BandStable B slot X
  frac : BoxFrac B f
  top : P ⊤
  mass_inf {W : L} (hW : BandStable B slot W) (h : P W) :
    boxMass B slot (X ⊓ W) =
      (boxMass B slot W).withDensity (fun z => ENNReal.ofReal (f z))

namespace ConeLen

variable {slot : Box → L} {X Y W : L} {P Q R : L → Prop}

theorem of_len (hs : BoxLaw B slot) (hst : BandStable B slot X) (hf : BoxFrac B f)
    (ht : P ⊤) (hslot : ∀ W, P W → ∀ b ≤ B, P (W ⊓ slot b))
    (h : ∀ W, BandStable B slot W → P W →
      len (X ⊓ W) = ∫ z, f z ∂(boxMass B slot W)) :
    ConeLen B slot X f P := by
  refine ⟨hs, hst, hf, ht, fun {W} hW hw => IsBoxMass.boxMass_eq ⟨?_, ?_, ?_⟩⟩
  · apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_boxMass slot W)
      (.of_forall hf.nonneg)]
    exact ENNReal.ofReal_ne_top
  · exact (withDensity_absolutelyContinuous ..).ae_le (ae_boxMass ..)
  · intro b hb
    rw [hf.real_withDensity _ b.measurableSet_Ioc_box, inf_assoc,
      h _ (hW.inf hs (hs.bandStable_slot hb)) (hslot W hw b hb),
      hs.boxMass_inf_slot hW hb]

theorem len_inf_slot (h : ConeLen B slot X f P) (hW : BandStable B slot W) (hw : P W)
    (hb : b ≤ B) :
    len (X ⊓ W ⊓ slot b) = ∫ z in b.Ioc, f z ∂(boxMass B slot W) := by
  rw [← h.box.boxMass_real_Ioc (h.stable.inf h.box hW) hb, h.mass_inf hW hw,
    h.frac.real_withDensity _ b.measurableSet_Ioc_box]

theorem len_inf (h : ConeLen B slot X f P) (hW : BandStable B slot W) (hw : P W) :
    len (X ⊓ W) = ∫ z, f z ∂(boxMass B slot W) := by
  rw [← h.box.boxMass_real_univ (h.stable.inf h.box hW), h.mass_inf hW hw,
    h.frac.real_withDensity _ MeasurableSet.univ, setIntegral_univ]

theorem len_slot (h : ConeLen B slot X f P) (hb : b ≤ B) :
    len (X ⊓ slot b) = total L / B.m * ∫ z, f z ∂b.vol := by
  have he := h.len_inf_slot h.box.bandStable_top h.top hb
  rw [inf_top_eq, h.box.boxMass_top, Measure.restrict_smul, Box.vol_restrict hb,
    integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (total_nonneg L) B.m_pos.le)] at he
  exact he

theorem len (h : ConeLen B slot X f P) :
    HeckeWeil.AR.len X = total L / B.m * ∫ z, f z ∂B.vol := by
  simpa only [h.box.self, inf_top_eq] using h.len_slot le_rfl

theorem integral_mass_inf (h : ConeLen B slot X f P) (hW : BandStable B slot W) (hw : P W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ × ℝ → E) :
    ∫ z, g z ∂(boxMass B slot (X ⊓ W)) =
      ∫ z, f z • g z ∂(boxMass B slot W) := by
  rw [h.mass_inf hW hw, integral_withDensity_eq_integral_toReal_smul
    h.frac.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.frac.nonneg _)]

theorem mono (h : ConeLen B slot X f P) (ht : Q ⊤)
    (hq : ∀ W, BandStable B slot W → Q W → P W) :
    ConeLen B slot X f Q :=
  ⟨h.box, h.stable, h.frac, ht, fun hW hw => h.mass_inf hW (hq _ hW hw)⟩

theorem unit (hs : BoxLaw B slot) (ht : P ⊤) :
    ConeLen B slot ⊤ (fun _ => 1) P := by
  refine ⟨hs, hs.bandStable_top, .one, ht, fun {W} _ _ => ?_⟩
  rw [top_inf_eq, ENNReal.ofReal_one]
  exact withDensity_one.symm

/-- Intersecting independent cuts. -/
theorem inf (h : ConeLen B slot X f P) (k : ConeLen B slot Y g Q)
    (ht : R ⊤) (hR : ∀ W, BandStable B slot W → R W → P W ∧ Q (X ⊓ W)) :
    ConeLen B slot (X ⊓ Y) (fun z => f z * g z) R := by
  refine ⟨h.box, h.stable.inf h.box k.stable, h.frac.mul k.frac, ht, fun {W} hW hw => ?_⟩
  obtain ⟨hp, hq⟩ := hR W hW hw
  rw [inf_comm X Y, inf_assoc, k.mass_inf (h.stable.inf h.box hW) hq, h.mass_inf hW hp,
    ← withDensity_mul _ h.frac.measurable.ennreal_ofReal k.frac.measurable.ennreal_ofReal]
  simp_rw [ENNReal.ofReal_mul (h.frac.nonneg _)]
  rfl

end ConeLen

end OAI.NumberTheory.BSD.C07

/-!
## Generators on a smaller box

Here are basic index manipulations and deterministic restriction consequences
of generation for intersections; these are useful together with cone length.
-/

namespace OAI.NumberTheory.BSD.C07

/-- For a conjunction of diagonal cones, with individual slope and threshold:
joint rectangle on a single subbox satisfying every individual bound. -/
structure DiagsIdx (ι G : Type*) (B : Box) (l e : ι → ℝ) where
  b : Box
  sub : b ≤ B
  g : ι → G
  d : ι → ℝ
  k : ι → ℝ
  hd : ∀ i, 0 ≤ d i
  hk : ∀ i, 0 ≤ k i
  bound (i : ι) : l i * b.h + (b.band.upper * d i + k i) ≤ e i

variable {ι G : Type*} {L : Type*} {B b B' : Box} {slot : Box → L}

theorem le_diags [CompleteLattice L] {l e : ι → ℝ} (rect : ι → G → ℝ → ℝ → L)
    (j : DiagsIdx ι G B l e) :
    slot j.b ⊓ (⨅ i, rect i (j.g i) (j.d i) (j.k i)) ≤
      ⨅ i, diagCut B slot (rect i) (l i) (e i) :=
  le_iInf fun i =>
    (inf_le_inf_left _ (iInf_le (fun i => rect i (j.g i) (j.d i) (j.k i)) i)).trans
      (le_diagCut j.sub (j.hd i) (j.hk i) (j.bound i))

def TriIdx.shrink {l e : ℝ} (j : TriIdx B l e) (hl : 0 ≤ l)
    (hb : b ≤ j.b) (hb' : b ≤ B') : TriIdx B' l e :=
  ⟨b, hb', j.d, j.k, j.hd, j.hk,
   (add_le_add (mul_le_mul_of_nonneg_left hb.2 hl)
     (add_le_add_left (mul_le_mul_of_nonneg_right (Band.upper_mono hb.1) j.hd) j.k)).trans j.bound⟩

def ConeIdx.shrink [Fintype ι] {l e : ℝ} (j : ConeIdx ι G B l e) (hl : 0 ≤ l)
    (hb : b ≤ j.b) (hb' : b ≤ B') : ConeIdx ι G B' l e :=
  ⟨b, hb', j.g, j.d, j.k, j.hd, j.hk,
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hb.2 hl)
      (Finset.sum_le_sum fun i _ => add_le_add_left
        (mul_le_mul_of_nonneg_right (Band.upper_mono hb.1) (j.hd i)) _)) j.bound⟩

def DiagsIdx.shrink {l e : ι → ℝ} (j : DiagsIdx ι G B l e) (hl : ∀ i, 0 ≤ l i)
    (hb : b ≤ j.b) (hb' : b ≤ B') : DiagsIdx ι G B' l e :=
  ⟨b, hb', j.g, j.d, j.k, j.hd, j.hk, fun i =>
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hb.2 (hl i))
      (add_le_add_left (mul_le_mul_of_nonneg_right (Band.upper_mono hb.1) (j.hd i)) _)) (j.bound i)⟩

variable [RankLat L] {l e : ℝ}

/-- Intersection with a smaller slot, given generation for this mask. -/
theorem diagCut_inf_slot (hs : BoxLaw B slot) {rect : G → ℝ → ℝ → L}
    (hb : b ≤ B) (hl : 0 ≤ l) (hgen : diagCut B slot rect l e ⊓ slot b =
      ⨆ g, ⨆ j : TriIdx B l e, (slot j.b ⊓ rect g j.d j.k) ⊓ slot b) :
    diagCut B slot rect l e ⊓ slot b = diagCut b slot rect l e := by
  refine le_antisymm (hgen.le.trans (iSup_le fun g => iSup_le fun j => ?_))
    (le_inf (diagCut_mono hb le_rfl le_rfl)
      (diagCut_le fun _ j => inf_le_left.trans (hs.mono j.sub hb)))
  rw [inf_right_comm]
  rcases hs.slot_inf_slot_cases j.sub hb with h | ⟨c, hcj, hcb, he⟩
  · rw [h, bot_inf_eq]; exact bot_le
  · rw [he]
    exact le_diagCut hcb j.hd j.hk (j.shrink hl hcj hcb).bound

/-- Intersection with a smaller slot, given generation for this mask. -/
theorem coneCut_inf_slot [Fintype ι] (hs : BoxLaw B slot)
    {rect : ι → G → ℝ → ℝ → L} (hb : b ≤ B) (hl : 0 ≤ l)
    (hgen : coneCut B slot rect l e ⊓ slot b =
      ⨆ j : ConeIdx ι G B l e, (slot j.b ⊓ (⨅ i, rect i (j.g i) (j.d i) (j.k i))) ⊓ slot b) :
    coneCut B slot rect l e ⊓ slot b = coneCut b slot rect l e := by
  refine le_antisymm (hgen.le.trans (iSup_le fun j => ?_))
    (le_inf (coneCut_mono hb le_rfl le_rfl)
      (coneCut_le fun j => inf_le_left.trans (hs.mono j.sub hb)))
  rw [inf_right_comm]
  rcases hs.slot_inf_slot_cases j.sub hb with h | ⟨c, hcj, hcb, he⟩
  · rw [h, bot_inf_eq]; exact bot_le
  · rw [he]
    exact le_coneCut hcb j.hd j.hk (j.shrink hl hcj hcb).bound

end OAI.NumberTheory.BSD.C07
