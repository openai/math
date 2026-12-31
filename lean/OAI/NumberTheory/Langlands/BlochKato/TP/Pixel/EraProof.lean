module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Rent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Pitch

/-!
# Pixel: era proof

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


open Light

lemma eligible_plateau {F : Profile K} {p : Seam K} {v : Place ℚ} {x y} {i j}
    (ij : i ≠ j) (f : Print p F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : MaxPlateau F v (2*x) (2*y)) :
    Eligible (mark i (coin K v x)) (mark j (coin K v y)) (seam i j p) := by
  refine ⟨_,_,ij,_,_,_,.left (coin_nonneg hx),.right (coin_nonneg hy),
    f.ticket, fun R => ?_⟩
  obtain ⟨_,c⟩ := f.gentle.exists_rated R
  have w := Rates.pulse_plateau halves (by positivity) (by positivity) hp c le_rfl
  norm_num [← mul_assoc] at w
  simp only [coin,map_smul]
  exact ⟨_,w⟩

variable (K) in
theorem eraAPI [ContactMarginal K] [HaveSpray] : EraAPI K where
  coupon := coupon
  erase := erase
  wind := wind
  plateau ij p b x y t h :=
    eligible_plateau ij (print_profile _ p b) x y ⟨t,h⟩
  table f S := by
    obtain ⟨_,o,h⟩ := table f S
    exact ⟨_,o,fun _ g m _ s _ _ a b => h _ g m _ s _ _ _ (zero_le_one.trans a) a le_rfl b⟩
  pass ij p b := coin_pass ij (print_profile _ p b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
