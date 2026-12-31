module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Tests
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.PairRates
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse

/-!
# Cashing guard and propagation laws

Apply primitive bounds of the pulse catalog, and the long-form spray estimate.
We can trim guard fees to cells with a risk point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {R : Rates K}
  {F G : Profile K} {r : ℝ}

open Rectangular (duet)

section
variable [HaveEdgeGeometry] {U : Coef} {i j : ℕ} {d : ℕ →₀ Pole K}

private lemma spend (h : (D.rect U).OK R.catalog.pulse) (ne : i ≠ j)
    {a b c : EdgeFee K} (g : R.catalog.PulseGuard a b c r)
    (ga : Gentle a.1) (gb : Gentle b.1) (gc : Gentle c.1)
    (wi : r < width D d i) (wj : r < width D d j) :
    cut D U i j c.1 (d - duet i j c.2) ≤
      cut D U i j a.1 (d - duet i j a.2) ⊔ cut D U i j b.1 (d - duet i j b.2) := by
  simp only [← sieve_reads h.toRect ne]
  exact h.guard ne g ga gb gc wi wj

private lemma spend_zero (h : (D.rect U).OK R.catalog.pulse) (ne : i ≠ j) :
    cut D U i j (0 : Profile K) d = D.X U d := by
  rw [← sieve_reads h.toRect ne, Rectangular.J_zero]
  rfl

end

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma duet_pin (i j : ℕ) (b : Bool) (Y : Pin) :
    duet i j (Pi.single b (Pole.pin K Y)) = pin (if b then j else i) Y := by
  cases b <;> simp [Rectangular.duet_def, pin]

open Filter in
private lemma mask (E : LField) (P : Place E → Prop) (Y : Pin) :
    ∃ Z : Pin,
      (∀ u, P (PinPoint.place u E) → Z u = Y u) ∧
      (∀ u, ¬ P (PinPoint.place u E) → Z u = 0) := by
  classical
  let f (u : PinPoint) := if P (u.place E) then Y u else 0
  have good : Pin.Good f :=
    { finite := by
        filter_upwards [Y.finite] with _ h u hu
        simp [f, h u hu]
      factors := by
        filter_upwards [Y.eventually_through, eventually_ge_atTop E] with E' h he x y e
        change x.place E' = y.place E' at e
        unfold f
        rw [h e, ← x.restrict_place he, ← y.restrict_place he, e] }
  exact ⟨⟨f, good⟩, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

/-- Trim any valid seal away from pin cells without risk.
Where the seal is no longer applied, contact must miss. -/
private lemma trim (fixed : ∀ {x : PlacePt K} {z : TimeGroup K}, z • x = x → Local z x.rational)
    {Y : Pin} (nn : 0 ≤ Y) (hseal : Seal F G Y) (E : LField) :
    ∃ Z ≤ Y, 0 ≤ Z ∧ Seal F G Z ∧
      ∀ u, 0 < Z u → ∃ v : PinPoint, v.place E = u.place E ∧ Risk F G v := by
  let P (w : Place E) := ∃ v : PinPoint, v.place E = w ∧ Risk F G v
  obtain ⟨Z, on, off⟩ := mask E P Y
  have bounds (u : PinPoint) : 0 ≤ Z u ∧ Z u ≤ Y u := by
    by_cases h : P (u.place E)
    · rw [on u h]
      exact ⟨nn u, le_rfl⟩
    · rw [off u h]
      exact ⟨le_rfl, nn u⟩
  refine ⟨Z, fun u => (bounds u).2, fun u => (bounds u).1, fun x => ?_,
    fun u hu => Classical.byContradiction fun h => hu.ne' (off u h)⟩
  by_cases h : P (x.pinPoint.place E)
  · rw [on _ h]; exact hseal x
  apply SealAt.miss
  intro a z hz ha hb
  change z • x = x at hz
  apply h
  refine ⟨x.pinPoint, rfl, a, a*z, ha, hb, ?_⟩
  rw [inv_mul_cancel_left]
  refine ⟨fixed hz, ?_, x, rfl, hz⟩
  rw [← x.pinPoint_smul, hz]

private lemma halves : (2 : ℝ≥0)⁻¹ + 2⁻¹ = 1 := by norm_num

variable [HaveEdgeGeometry] (ok : ∀ U, (D.rect U).OK R.catalog.pulse)
include ok

lemma separation [R.Valid]
    (fixed : ∀ {x : PlacePt K} {z : TimeGroup K}, z • x = x → Local z x.rational)
    (q : LieQuotient K) : Separation D R q := by
  intro A ha
  refine ⟨Rates.Valid.pots_nonneg q A, Rates.Valid.potsArch_nonneg q A,
    Rates.Valid.pots_through q A, Rates.Valid.pots_off q A,
    Rates.Valid.pots_bound q ha, ?_⟩
  intro H L F G hh hl hd hsep E
  obtain ⟨Z, zle, zn, zs, risk⟩ := trim fixed
    (R.pail_nonneg q A hh (zero_le_one.trans hl)) (R.pail_seal ha hh hl hsep) E
  have yn : 0 ≤ (2 : ℝ≥0) • Z := by
    rw [NNReal.smul_def, NNReal.coe_ofNat]
    exact fun u => mul_nonneg (by norm_num) (zn u)
  refine ⟨_, ?_, yn, ?_, ?_⟩
  · rw [NNReal.smul_def, NNReal.coe_ofNat]
    exact fun u => mul_le_mul_of_nonneg_left (zle u) (by norm_num)
  · rw [NNReal.smul_def, NNReal.coe_ofNat]
    intro u hu
    exact risk u (pos_of_mul_pos_right (show 0 < 2 * Z u from hu) (by norm_num))
  -- The q/A/H/L of the budget are out of the picture now.
  intro q A H L P bf bg bp r U i j d ne wi wj
  have disj : ((2 : ℝ≥0) • F) ⊓ ((2 : ℝ≥0) • G) = 0 := by
    calc
      _ = (2 : ℝ≥0) • (F ⊓ G) := by
        ext a
        simp [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      _ = 0 := by rw [hd, smul_zero]
  -- Use halves in the pulse catalog: P untouched, F, G doubled, seal doubled.
  -- Thus we need price for total height H + 2H.
  have g := Rates.pulse_split_bound (R := R) (r := r) halves bp
    (bf.smul 2) (bg.smul 2) disj yn (zs.smul 2).shield (by
      unfold r Rates.toll
      rw [NNReal.coe_ofNat]
      exact le_of_eq (by ring))
  rw [inv_smul_smul₀ (by norm_num), inv_smul_smul₀ (by norm_num)] at g
  simpa only [duet_pin, ↓reduceIte, map_zero, sub_zero] using
    spend (ok U) ne g (bp.gentle.add bf.gentle) (bp.gentle.add bg.gentle) bp.gentle wi wj

lemma plateau (rated : R.Rated F r) : Plateau D F r := by
  intro v b x y hx hy window U i j d ne wi wj
  have h : MaxPlateau F v (2*x) (2*y) := by
    refine ⟨?_, b, fun a ha => ?_⟩
    · exact Real.log_pos (by exact_mod_cast v.one_lt_q)
    · simpa only [Real.exp_neg, TimeGroup.scale, div_eq_mul_inv] using! window a ha
  have g := Rates.pulse_plateau halves (by positivity) (by positivity) h rated le_rfl
  rw [NNReal.coe_inv, NNReal.coe_ofNat, inv_mul_cancel_left₀ (by norm_num),
    inv_mul_cancel_left₀ (by norm_num)] at g
  simpa only [duet_pin, ↓reduceIte, map_zero, sub_zero, spend_zero (ok U) ne] using!
    spend (ok U) ne g Gentle.zero Gentle.zero rated.gentle wi wj

lemma transfer [HaveSpray] (rated : R.Rated F r) : Transfer D F r := by
  intro L b hl lasts X Y t xnn ynn ht lt pays s
  let α : ℝ≥0 := ⟨t, ht.le⟩
  let β : ℝ≥0 := ⟨1-t, (sub_pos.mpr lt).le⟩
  have sum : α + β = 1 := NNReal.eq (add_sub_cancel t 1)
  have ap : 0 < α := ht
  have bp : 0 < β := sub_pos.mpr lt
  have yy : 0 ≤ β⁻¹ • Y :=
    fun u => mul_nonneg (β⁻¹).coe_nonneg (ynn u)
  have fp (a) : 0 < (α⁻¹ • F) a → 0 < F a := fun h =>
    pos_of_mul_pos_right h (α⁻¹).coe_nonneg
  have cheap := rated.smul α⁻¹
  -- To put F and Y in the pulse guard we have to spray for
  -- F/t and Y/(1-t); the other factor of 1/t and 1/(1-t) in
  -- the assumption is slack used for the spray itself.
  have spray : ConeSpray (α⁻¹ • F) (β⁻¹ • Y) X := by
    refine ConeSpray.of_pos xnn fun x hp =>
      (HaveSpray.rules x cheap.gentle.continuous hp xnn).long hl
        ⟨b, fun a ha => lasts a (fp a ha)⟩ ht lt ?_
    intro a ha
    have yp : 0 < Y x.pinPoint := pos_of_mul_pos_right hp (β⁻¹).coe_nonneg
    rw [x.pinPoint_smul]
    refine le_trans (le_of_eq ?_) (pays a x.pinPoint (fp _ ha) yp)
    rw [TimeGroup.scale, NNReal.smul_def _ Y, Voice.smul_apply, Profile.smul_apply,
      NNReal.coe_inv, NNReal.coe_inv, x.pinPoint_rational, Real.exp_neg]
    rw [show (α : ℝ) = t from rfl, show (β : ℝ) = 1 - t from rfl]
    simp only [div_eq_mul_inv, ← inv_pow]
    congr 1 <;> ring
  have cost : (↑(α⁻¹) * r + Pin.width X + Pin.width (β⁻¹ • Y)) = s := by
    rw [NNReal.smul_def, map_smul, smul_eq_mul, NNReal.coe_inv, NNReal.coe_inv]
    change t⁻¹ * r + _ + (1-t)⁻¹ * _ = _
    simp only [s, div_eq_inv_mul]
  have g := Rates.pulse_pin sum yy xnn spray cheap cost.le
  rw [smul_inv_smul₀ ap.ne', smul_inv_smul₀ bp.ne'] at g
  intro U i j d ne wi wj
  simpa only [duet_pin, ↓reduceIte, map_zero, sub_zero, spend_zero (ok U) ne] using!
    spend (ok U) ne g rated.gentle Gentle.zero Gentle.zero wi wj

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
