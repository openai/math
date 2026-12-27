module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.Three89

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Sha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI

/-!
# Exact evaluations in Weierstrass notation
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Elliptic BSD.Common BSD.Comparator.Elliptic

namespace BSD.P6.Three89

private lemma evaluated {d : ℤ} {r : ℕ} {c : ℝ}
    (sha : Nat.card (C d).Sha = 1) (val : Value (C d) r c) :
    BSDSpec.Three89.Evaluated (W d) r (C d).period c where
  elliptic := inferInstance
  minimal := minimal d
  sha := (Nat.card_congr (shaEquiv _)).trans sha
  tamagawa p := ((component (minimal d) p).2).trans (tamagawa d p)
  period_pos := (C d).period_pos
  period_eq := period_iff d
  leading := by
    refine ⟨_, (C d).entireL_differentiable, fun s hs => ?_, val⟩
    rw [(C d).entireL_eq_L hs]
    exact (comparison (W d) (C d).toAV (.refl _) s hs).2.symm

private noncomputable abbrev iso (d) : MW (W d) ≃+ (C d).pts ℚ :=
  Cubic.ofPt (W d) (.id ℚ)

private lemma height (d) (x) :
    canonicalHeight (W d) x = (C d).pairing (iso d x) (iso d x) := by
  exact canonical_eq (W d) x

private noncomputable abbrev p : MW (W 1) := by exact BSDSpec.Three89.P
private noncomputable abbrev q : MW (W 1) := by exact BSDSpec.Three89.Q
private noncomputable abbrev g : MW (W (-4)) := by exact BSDSpec.Three89.R

private lemma bounds :
    let c := E.period * E.regulator
    BSDSpec.Three89.Evaluated (W 1) 2 E.period c ∧ 1.2936 / 2 < c ∧ c < 1.290 := by
  exact ⟨evaluated shaE valueE, lowerE, via_moments.2⟩

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.result : BSDSpec.Three89.Result := by
  refine ⟨?_, ?_, ?_, E.period, F1.period, ?_, ?_, ?_⟩
  · change Function.Bijective (fun x : ℤ × ℤ => x.1 • p + x.2 • q)
    apply ((iso 1).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def,map_add,map_zsmul] using! generatesE.two
  · have := generatesF0.zero
    exact (iso (-2)).injective.subsingleton
  · change Function.Bijective (fun n : ℤ => n • g)
    apply ((iso (-4)).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def,map_zsmul] using! cyclicF1
  · change let c := E.period *
                    (canonicalHeight (W 1) p * canonicalHeight (W 1) q -
                     (canonicalHeight (W 1) p + canonicalHeight (W 1) q -
                      canonicalHeight (W 1) (p-q))^2 / 4)
           BSDSpec.Three89.Evaluated (W 1) 2 E.period c ∧ 1.2936 / 2 < c ∧ c < 1.290
    simp only [height,map_sub (iso 1)]
    have := bounds
    rw [regulatorE] at this
    exact this
  · nth_rw 1 [←periodF0]
    exact evaluated shaF0 valueF0
  · change BSDSpec.Three89.Evaluated (W (-4)) 1 F1.period
      (F1.period * canonicalHeight (W (-4)) g)
    rw [height]
    exact evaluated shaF1 valueF1

end BSD.P6.Three89

end OAI.NumberTheory.BirchSwinnertonDyer
