module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Binary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Our thermometer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

open LatticeModifications Clearance Supply Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F} (b : Spark g)

abbrev beam : Beam b.face := ⟨1,b.pin⟩

def thermo (card : TariffCard) : Thermo b.duo :=
  ⟨b.beam,b.twin.beam,g.clock.totalDim,card⟩

lemma beam_pos : b.beam.Positive := fun _ => zero_lt_one

lemma beam_pack (a : ℚ) : b.face.pack (b.beam.width a) = fun _ => a := by
  rw [Beam.pack]; exact funext fun _ => mul_one _

lemma beam_val (a : ℚ) (i : b.face) : b.beam.width a i = a :=
  Eq.trans (b.beam.width_val a i) (mul_one _)

lemma beam_width (a : ℚ) :
    b.beam.width a = b.face.extend (fun _ => a) := by
  rw [← b.beam_pack a, (b.beam.supports a).extend_pack]

lemma light_eq : b.face.light (fun _ => g.clock.totalDim) = g.clock.totalDim := by
  rw [Face.light,b.slots,Finset.sum_singleton]


lemma thermo_ready {card : TariffCard} (hg : 0 < card.g) (hw : card.g < card.C) :
    (b.thermo card).Ready (fun _ => g.clock.totalDim) :=
  ⟨b.duo_good,b.beam_pos,b.twin.beam_pos,b.light_eq,b.twin.light_eq,
   hg,hg.trans hw,hw.trans_eq (mul_one _).symm⟩

lemma offer_ready {D : Domain g.clock} {p : PriceSheet D} {card : TariffCard}
    (h : p.Offers card) (hσ : D.σ ≤ 1) :
    (b.thermo card).Ready (fun _ => g.clock.totalDim) := by
  apply b.thermo_ready h.g_pos
  have hw := h.wide_at hσ
  rw [two_mul, mul_one] at hw
  exact Rat.cast_lt (K := ℝ) |>.mp
    ((lt_add_of_pos_right _ (Rat.cast_pos.mpr h.g_pos)).trans hw)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
