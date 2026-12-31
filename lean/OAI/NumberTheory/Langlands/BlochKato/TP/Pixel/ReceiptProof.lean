module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Print
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Vessel

/-!
# Pixel: receipt proof

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Studio


variable {F G : Profile K} {p q : Seam K} {a b : ℝ≥0} {X Y : Pin} {i j : ℕ}

lemma Print.dry (f : Print p F) (g : Print q G)
    (h : ∀ z, p z = 0 ∨ q z = 0) : Dry F G := by
  intro z; rw [f.eqn,g.eqn]
  rcases h z with e|e <;> simp [e]

lemma eligible_split (ij : i ≠ j) (f : Print p F) (g : Print q G)
    (d : Dry F G) (y : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b) (e : a+b=1)
    (h : Shield (a⁻¹ • F) (b⁻¹ • G) Y) :
    Eligible (seam i j p) (seam i j q) (mark j (Pole.pin K Y)) :=
  ⟨_,_,ij,_,_,_,f.ticket,g.ticket,.right (by simpa),
    pulse_inv f.gentle g.gentle d y h ha hb e⟩

lemma eligible_bill (ij : i ≠ j) (f : Print p F) (g : Print q G)
    (d : Dry F G) (y : 0 ≤ Y) (h : PairBill F G Y) :
    Eligible (seam i j p) (seam i j q) (mark j (Pole.pin K Y)) :=
  eligible_split ij f g d y (by norm_num) (by norm_num) halves (by simpa [PairBill] using h)


lemma mist (f : Gentle F) (y : 0 ≤ Y) (x : 0 ≤ X)
    (ha : 0 < a) (hb : 0 < b) (e : a+b=1)
    (h : ConeSpray (a⁻¹ • F) (b⁻¹ • Y) X) (R : Rates K) :
    ∃ r, R.catalog.PulseGuard (F,0)
      (0,Pi.single true (Pole.pin K Y)) (0,Pi.single false (Pole.pin K X)) r := by
  obtain ⟨_,c⟩ := (f.smul a⁻¹).exists_rated R
  have w := Rates.pulse_pin e (smul_nonneg (by simp) y) x h c le_rfl
  rw [smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne'] at w
  exact ⟨_,w⟩

theorem receiptAPI (R : Rates K) [R.Valid] : ReceiptAPI K where
  split ij p b q c y d := by
    have f := print_profile _ p b
    have g := print_profile _ q c
    exact eligible_split ij f g (f.dry g d) y
  spray ij p b y x a c e h := by
    have f := print_profile _ p b
    exact ⟨_,_,ij,_,_,_,f.ticket,.right (by simpa),.left (by simpa),
      mist f.gentle y x a c e h⟩
  sparse ij p b q c d := by
    have f := print_profile _ p b
    have g := print_profile _ q c
    have t := f.dry g d
    obtain ⟨_,y,h,_⟩ := dry_gentle R f.gentle g.gentle t
    exact ⟨_,y,eligible_bill ij f g t y h⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
