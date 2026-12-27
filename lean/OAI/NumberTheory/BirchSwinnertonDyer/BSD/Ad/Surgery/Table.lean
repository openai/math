module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy

/-! # Accounting on cusp strips

Work on the modular arena. For a period subgroup, tabulate quantities
on its cusp strips, indexed by (coset,cusp). In particular, a regular
field's Dirichlet energy decomposes over this table (plus a core term).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
open Set _root_.Filter Filter Topology MeasureTheory
open RS CAT
open scoped ENNReal NNReal
open RS.Modular
open scoped UpperHalfPlane

/-- Cusp sheet (before restricting real part). -/
def page (i : arena.Cusp) (γ : group) (z : ℂ) := γ • arena.tube i z

variable {X : Type*} [MetricSpace X]
variable {K : Subgroup group} {a : ℝ}

lemma bot_lt (ha : 2 ≤ a) : arena.bottom < a := by rw [law.bottom]; linarith
lemma bot_gap (ha : 2 ≤ a) : arena.bottom + 1 ≤ a := by rw [law.bottom]; linarith

lemma mtail (ha : 2 ≤ a) : MeasurableSet (arena.tail a) :=
  (arena.open_tail (bot_lt ha).le).measurableSet

lemma strip_eq (i : arena.Cusp) (a : ℝ) : arena.strip i a = strip a := by
  unfold Arena.strip strip
  rw [law.width]

abbrev Slots (K : Subgroup group) := (group ⧸ K) × arena.Cusp

def tally (K : Subgroup group) (φ : Slots K → ℝ) : ℝ := (∑' c, φ c) / K.index

/-- Entry for Dirichlet mass. -/
def costInf (a : ℝ) (f : ℍ → X) (c : Slots K) : ℝ≥0∞ :=
  (dir X).mass (f ∘ page c.2 c.1.out) (strip a)

def cost (a : ℝ) (f : ℍ → X) (c : Slots K) : ℝ := (costInf a f c).toReal

section Tally
variable [K.FiniteIndex]

private lemma slot_sum (φ : Slots K → ℝ) : Summable φ :=
  summable_of_hasFiniteSupport (Set.toFinite _)

lemma tally_mono {φ ψ : Slots K → ℝ} (h : ∀ c, φ c ≤ ψ c) :
    tally K φ ≤ tally K ψ :=
  div_le_div_of_nonneg_right
    (Summable.tsum_le_tsum h (slot_sum _) (slot_sum _))
    (by positivity)

lemma tally_const (b : ℝ) : tally K (fun _ => b) = Nat.card arena.Cusp * b := by
  let := Fintype.ofFinite (Slots K)
  rw [tally, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_prod, ← Subgroup.index, Nat.cast_mul]
  exact (div_eq_iff (index_pos K).ne').mpr (by ring)

lemma tally_add (φ ψ : Slots K → ℝ) :
    tally K (fun c => φ c + ψ c) = tally K φ + tally K ψ := by
  rw [tally, (slot_sum φ).tsum_add (slot_sum ψ), add_div]
  rfl

omit [K.FiniteIndex] in
lemma tally_smul (b : ℝ) (φ : Slots K → ℝ) :
    tally K (fun c => b * φ c) = b * tally K φ := by
  rw [tally, tsum_mul_left, mul_div_assoc]
  rfl

omit [K.FiniteIndex] in
lemma tally_measure {μ : Measure ℍ} (hμ : μ (arena.fundK K) < ∞)
    {v : Slots K → ℝ≥0∞}
    (he : μ (arena.fundK K ∩ arena.tail a) = ∑' c, v c) :
    (∀ c, v c < ∞) ∧ tally K (fun c => (v c).toReal) =
      μ.real (arena.fundK K ∩ arena.tail a) / K.index := by
  have h : (∑' c, v c) < ∞ := he ▸ (measure_mono inter_subset_left).trans_lt hμ
  have hf : ∀ c, v c < ∞ := fun c => (ENNReal.le_tsum c).trans_lt h
  refine ⟨hf, ?_⟩
  rw [tally, Measure.real, he, ENNReal.tsum_toReal_eq (fun c => (hf c).ne)]

variable [K.Normal] {f : ℍ → X}

lemma tally_dir (ha : 2 ≤ a) (hf : arena.Reg f) (hp : IsPeriod K f) :
    (∀ c : Slots K, costInf a f c < ∞) ∧ tally K (cost a f) =
      ((dir X).mass f).real (arena.fundK K ∩ arena.tail a) / K.index := by
  apply tally_measure (hf.finite_fundK hp)
  rw [arena.mass_tail _ _ (bot_gap ha)]
  simp_rw [strip_eq]
  rw [← ENNReal.tsum_prod]
  rfl

lemma tally_le (ha : 2 ≤ a) (hf : arena.Reg f) (hp : IsPeriod K f) :
    tally K (cost a f) ≤ arena.energy (dir X) f := by
  rw [(tally_dir ha hf hp).2, arena.energy_eq _ hp]
  exact div_le_div_of_nonneg_right
    (measureReal_mono inter_subset_left (hf.finite_fundK hp).ne) (by positivity)

lemma tally_eq (ha : 2 ≤ a) (hf : arena.Reg f) (hp : IsPeriod K f)
    (p : X) (h : ∀ τ ∉ arena.tail a, f τ = p) :
    tally K (cost a f) = arena.energy (dir X) f := by
  rw [(tally_dir ha hf hp).2, arena.energy_eq _ hp]
  unfold Measure.real
  rw [mass_inside (arena.measurable_fundK K) (mtail ha) p (fun τ _ => h τ)]

end Tally

lemma ét_page (i : arena.Cusp) (γ : group) {z : ℂ} (hz : arena.bottom < z.im) :
    ÉtAt (page i γ) z :=
  (arena.ét_smul γ _).comp (arena.ét_tube i z hz)

lemma lip_page {f : ℍ → X} (hf : arena.Reg f) (ha : 2 ≤ a)
    (i : arena.Cusp) (γ : group) (z : ℂ) (hz : a ≤ z.im) :
    LipAt (f ∘ page i γ) z :=
  niceAt_iff_lipAt.mp ((ét_page _ _ ((bot_lt ha).trans_le hz)).niceAt_comp_iff.mpr
    (hf.nice _))

lemma height_low (ha : 2 ≤ a) (τ : ℍ) :
    arena.height τ ≤ a ↔ τ ∉ arena.tail a :=
  arena.height_le_iff (by rw [law.bottom]; linarith)

lemma height_page (i : arena.Cusp) (γ : group) {z : ℂ} (hz : 2 ≤ z.im) :
    arena.height (page i γ z) = z.im := by
  rw [page, arena.height_smul, arena.height_tube i (bot_lt hz),
    max_eq_right (by rw [law.bottom]; linarith)]

/-! ### Area comparison via a scalar majorant -/

variable {F ψ b : ℍ → X}

/-- Control tail distance cost per strip by the Dirichlet cost of u. -/
private lemma tail_piece [K.FiniteIndex] [K.Normal] (ha : 2 ≤ a)
    {u : ℍ → ℝ} (hu : arena.Reg u) (hp : IsPeriod K u)
    (hmaj : ∀ τ, dist (F τ) (ψ τ) ≤ u τ)
    {D : ℝ} (hD : 0 ≤ D) (hbase : ∀ τ, arena.height τ = a → u τ ^ 2 ≤ D)
    (c : Slots K) :
    let p := page c.2 c.1.out
    (∫⁻ z in strip a, ENNReal.ofReal (dist (F (p z)) (ψ (p z)) ^ 2 / z.im ^ 2)).toReal ≤
      12 * (D / a) + 8 * cost a u c := by
  intro p
  have ha' : 0 < a := by linarith
  apply ENNReal.toReal_le_of_le_ofReal (by unfold cost; positivity)
  refine le_trans ?_ (strip_hardy (lip_page hu ha _ _)
    ((tally_dir ha hu hp).1 c) ha'
    (fun _ => hbase _ (height_page _ _ ha)))
  apply lintegral_mono
  intro z
  simp only [Function.comp_apply]
  gcongr
  exact hmaj _

lemma hardy_majorant (ha : 2 ≤ a) (hd : Near F ψ)
    {u : ℍ → ℝ} (hu : arena.Reg u)
    (hmaj : ∀ τ, dist (F τ) (ψ τ) ≤ u τ)
    {D U : ℝ} (hD : 0 ≤ D) (hbase : ∀ τ, arena.height τ = a → u τ ^ 2 ≤ D)
    (hU : ∀ τ ∉ arena.tail a, dist (F τ) (ψ τ) ≤ U) :
    d2sq F ψ ≤
      Nat.card arena.Cusp * (12 * (D/a)) + 8 * arena.energy (dir ℝ) u + U^2 * area := by
  obtain ⟨K,_,_,hp,hq⟩ := hu.per.both hd.per
  have hf := hd.finite_on (area_fundK_lt_top K)
  rw [d2sq, arena.toReal_total (period_d2measure hq),
    ← measureReal_inter_add_sdiff (mtail ha) hf.ne, add_div]
  apply add_le_add
  · have he := d2measure_tail (K:=K) F ψ ha
    simp_rw [strip_eq] at he
    rw [← ENNReal.tsum_prod] at he
    rw [← (tally_measure hf he).2]
    refine (tally_mono (tail_piece ha hu hp hmaj hD hbase)).trans ?_
    rw [tally_add, tally_const, tally_smul]
    gcongr
    exact tally_le ha hu hp
  · rw [area_eq K, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_measureReal (area_fundK_lt_top K).ne]
    refine (d2measure_le_area _
      ((arena.measurable_fundK K).diff (mtail ha))
      (fun τ ht => hU τ ht.2)).trans ?_
    gcongr
    exact sdiff_subset

lemma via_hardy [CAT0 X] [CompleteSpace X] [WSpace X]
    (hF : arena.Reg F) (hψ : arena.Reg ψ) (hb : arena.Reg b)
    {U M : ℝ} (ha : 2 ≤ a) (hU : ∀ τ ∉ arena.tail a, dist (F τ) (ψ τ) ≤ U)
    (hM : ∀ τ, dist (F τ) (b τ) ≤ M) :
    d2sq F ψ ≤ fee * (U^2 + M^2/a + arena.J ψ + arena.J b) := by
  let v := fun τ => dist (b τ) (ψ τ)
  let u := fun τ => M + v τ
  have hv : arena.Reg v := hb.dist hψ
  have hu : arena.Reg u := hv.post (isometry_add_left M).lipschitzWith
  have hm : ∀ τ, dist (F τ) (ψ τ) ≤ u τ := fun τ =>
    (dist_triangle _ (b τ) _).trans (add_le_add (hM τ) le_rfl)
  have hd : ∀ τ, arena.height τ = a → u τ ^ 2 ≤ 2 * U^2 + 8 * M^2 := by
    intro τ he
    have hlo : 0 ≤ u τ := dist_nonneg.trans (hm τ)
    have hhi : u τ ≤ U + 2 * M := by
      have ht := dist_triangle (b τ) (F τ) (ψ τ)
      rw [dist_comm (b τ) (F τ)] at ht
      dsimp [u,v]
      linarith [hM τ, hU τ ((height_low ha _).mp he.le)]
    exact (sq_le_sq₀ hlo (hlo.trans hhi)).mpr hhi |>.trans (by nlinarith [sq_nonneg (U-2*M)])
  have he : (dir ℝ).mass u = (dir ℝ).mass v :=
    Measure.ext fun s hs => dir_eq hs (fun _ _ => hu.nice _) (fun _ _ => hv.nice _)
      (fun _ _ _ _ => dist_add_left _ _ _)
  have hJ : arena.energy (dir ℝ) u ≤ 2 * (arena.J b + arena.J ψ) := by
    rw [Arena.energy, he]
    exact hb.dir_dist_pair_le hψ
  apply (hardy_majorant ha (near hF hψ) hu hm (by positivity) hd hU).trans
  let S := U^2 + M^2/a + arena.J ψ + arena.J b
  have ha' : 0 < a := by linarith
  have hm' : 0 ≤ M^2/a := by positivity
  have hψ' := hψ.J_nonneg
  have hb' := hb.J_nonneg
  unfold fee
  rw [← area_eq_fund]
  apply le_trans (b := Nat.card arena.Cusp * (1000*S) + 1000*S + 1000*S * area) _
    (le_of_eq (by unfold S; ring))
  have hU' := sq_nonneg U
  apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left _ (by positivity)) _)
    (mul_le_mul_of_nonneg_right _ area_pos.le)
  · have h : U^2 / a ≤ U^2 := div_le_self hU' (by linarith)
    rw [add_div, mul_div_assoc, mul_div_assoc]
    unfold S
    linarith
  · unfold S
    linarith
  · unfold S
    linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
