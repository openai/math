module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray

/-!
# Obtaining the guard from the spray price

Apportion twice, with the same splitting (η, 1-η). This gives a
payable fee of exponential slope close to sharp. For the very
long arcs in wire recovery a different price is used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open TimeGroup
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}
variable {i j : ℕ} {p : Seam K} {X Y : Pin}

/-- Obtain a guard by choosing a splitting and dealing with each
positive pin point separately. -/
lemma BasicWeft.apportion (g : F.BasicWeft) (r : Pixel.ReceiptAPI K)
    (ij : i ≠ j) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T)
    {η : ℝ} (h : 0 < η) (l : η < 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (use_prices : ∀ (x : PlacePt K), 0 < Y x.pinPoint →
      ∀ (G : Profile K), Continuous G → (∀ a, G a = η⁻¹ * p a) →
      SprayPass x G ((1-η)⁻¹ * Y x.pinPoint) X) :
    F.Guard {seam i j p, tack K j Y} (tack K i X) := by
  let a : ℝ≥0 := ⟨η, h.le⟩
  let b : ℝ≥0 := ⟨1-η, sub_nonneg.mpr l.le⟩
  rw [tack_eq,tack_eq]
  apply g.guard (.seam_mark ij hp ((Pole.pin_nonneg ..).mpr hy) hb.choose_spec.compact)
  apply r.spray (a:=a) (b:=b) ij hp hb hy hx h (sub_pos.mpr l)
    (Subtype.ext (show η + (1-η) = 1 by ring))
  refine ConeSpray.of_pos hx (fun x d => ?_)
  have e : (b⁻¹ • Y) x.pinPoint = (1-η)⁻¹ * Y x.pinPoint := by
    change (↑(b⁻¹) : ℝ) * _ = _
    rw [NNReal.coe_inv]
    rfl
  rw [e] at d ⊢
  refine use_prices x (pos_of_mul_pos_right d (inv_nonneg.mpr b.coe_nonneg)) _
    (continuous_const.mul p.continuous) ?_
  intro z; rw [Profile.smul_apply,NNReal.coe_inv]; rfl

variable [HaveSpray]

lemma BasicWeft.sector_guard (g : F.BasicWeft) (r : Pixel.ReceiptAPI K)
    (ij : i ≠ j) (hp : 0 ≤ p) {lo L H : ℝ} (n : 0 ≤ L)
    (win : ∀ z, 0 < p z → z.1.toAdd ∈ Set.Icc lo (lo+L))
    (bd : ∀ z, p z ≤ H) {η : ℝ} (h : 0 < η) (l : η < 1)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (px : ∀ (x : PlacePt K), 0 < Y x.pinPoint → ∀ z, 0 < p z →
      (L + 3 * (x.rational.period + 1)) / η^2 * H ≤ X (z • x).pinPoint ∧
      Real.exp (-lo) * Y x.pinPoint / (1-η)^2 ≤ X (z • x).pinPoint) :
    F.Guard {seam i j p, tack K j Y} (tack K i X) := by
  have hb : ∃ T, p.InBox T :=
    ⟨max (-lo) (lo+L), fun z hz =>
      let b := win z (lt_of_le_of_ne (hp z) (Ne.symm hz))
      abs_le'.mpr ⟨le_max_of_le_right b.2, le_max_of_le_left (neg_le_neg b.1)⟩⟩
  refine g.apportion r ij hp hb h l hx hy (fun x pos G c val => ?_)
  have nh := sub_pos.mpr l
  have hz a (ha : 0 < G a) : 0 < p a := by
    rw [val] at ha; exact pos_of_mul_pos_right ha (by positivity)
  apply (HaveSpray.rules x c (mul_pos (by positivity) pos) hx).long n
    ⟨lo, fun a ha => win a (hz a ha)⟩ h l
  intro a ha
  obtain ⟨b,c⟩ := px x pos a (hz a ha)
  refine max_le (le_trans ?_ b) (le_trans ?_ c)
  · rw [val, ← mul_assoc,
      show (L+3*(x.rational.period+1))/η*η⁻¹ = (L+3*(x.rational.period+1))/η^2 by ring]
    have := x.rational.period_nonneg
    exact mul_le_mul_of_nonneg_left (bd a) (by positivity)
  · rw [div_eq_inv_mul]
    have e : (scale a)⁻¹ ≤ Real.exp (-lo) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (win a (hz a ha)).1))
    refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
    exact le_of_eq (by rw [div_eq_inv_mul, ← inv_pow]; ring)

theorem BasicWeft.chord (g : F.BasicWeft) (r : Pixel.ReceiptAPI K) : F.Chord := by
  intro i j ij p hp lo L H n win bd v η x y h l ny bx cy
  have nx : 0 ≤ x := (show 0 ≤ Real.exp (-lo) * y / (1-η)^2 by positivity).trans cy
  refine g.sector_guard r ij hp n win bd h l (smul_nonneg nx (Pin.base_nonneg v))
    (smul_nonneg ny (Pin.base_nonneg v)) ?_
  intro a pos z _
  have e : a.rational = v := by
    by_contra d
    simp [d] at pos
  simpa [e] using And.intro bx cy

theorem Weft.chord (g : F.Weft) (r : Pixel.ReceiptAPI K) : F.Chord :=
  g.toBasicWeft.chord r

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
