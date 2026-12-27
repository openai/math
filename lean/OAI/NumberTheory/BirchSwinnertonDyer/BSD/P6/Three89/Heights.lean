module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Saturation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup.HeightNumeric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height

/-!
# Bases and regulators
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common
attribute [local instance] AV.mordellWeil

noncomputable section

private abbrev iso (d : ℤ) : (W d).toAffine.Point ≃+ (C d).pts ℚ :=
  Cubic.ofPt (W d) (.id ℚ)

private lemma ok (d : ℤ) :
    Dup.HeightOK (fun T => (C d).pairing (iso d T) (iso d T)) where
  dbl T := by
    simp only [map_add, LinearMap.add_apply]
    ring
  lim T := by
    exact BSD.Comparator.Elliptic.naive_tendsto (W d) T

section

public lemma heightF1 : 2.6 < F1.pairing R R ∧ F1.pairing R R < 3.6 := by
  exact Dup.heightR (ok (-4))

public lemma generatesF1 : Generates (fun _ : Fin 1 => R) := by
  have lo := heightF1.1
  apply saturation F1.pairing
  · simpa [AV.rank] using rankF1
  · rw [Matrix.det_fin_one, Matrix.of_apply]
    linarith
  · rintro x hx
    obtain ⟨T,rfl⟩ := (iso (-4)).surjective x
    have hn : T ≠ 0 := fun e => hx (by rw [e,map_zero])
    have h := Dup.minF1 (ok (-4)) T hn
    rw [Fin.sum_univ_one, Fin.sum_univ_one, abs_of_pos (by linarith)]
    exact lt_trans (by linarith [heightF1.2]) h

public lemma mwF1 : IsMWBasis (fun _ : Fin 1 => R) := generatesF1.mw

public lemma cyclicF1 : Function.Bijective (fun n : ℤ => n • R) := generatesF1.one

public lemma torsionF1 : F1.torsCount = 1 := generatesF1.card

public lemma regF1 : F1.regulator = F1.pairing R R := by
  rw [F1.regulator_eq_det mwF1, Matrix.det_fin_one, Matrix.of_apply]

end

public lemma generatesF0 : Generates (fun _ : Fin 0 => (0 : F0.pts ℚ)) := by
  apply saturation F0.pairing
  · simpa [AV.rank] using rankF0
  · simp
  · rintro x hx
    obtain ⟨T,rfl⟩ := (iso (-2)).surjective x
    have hn : T ≠ 0 := fun e => hx (by rw [e,map_zero])
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_div]
    exact Dup.minF0 (ok (-2)) T hn

public lemma regF0 : F0.regulator = 1 := by
  rw [F0.regulator_eq_det generatesF0.mw]
  simp

section

private lemma heights :
    0.324 < E.pairing P P ∧ E.pairing P P < 0.36 ∧
    0.468 < E.pairing Q Q ∧ E.pairing Q Q < 0.52 ∧
    0.677 < E.pairing (P-Q) (P-Q) ∧ E.pairing (P-Q) (P-Q) < 0.74 := by
  refine ⟨(Dup.heightP (ok 1)).1, (Dup.heightP (ok 1)).2,
    (Dup.heightQ (ok 1)).1, (Dup.heightQ (ok 1)).2, ?_⟩
  have pq : P-Q = iso 1 (BSDSpec.Three89.P - BSDSpec.Three89.Q) :=
    (map_sub (iso 1) BSDSpec.Three89.P BSDSpec.Three89.Q).symm
  rw [pq]
  exact Dup.heightSub (ok 1)

private lemma polar :
    E.pairing P P + E.pairing Q Q - E.pairing (P-Q) (P-Q) = 2*E.pairing P Q := by
  simp only [map_sub,LinearMap.sub_apply]
  linarith [E.pairing_canonical.symm P Q]

private lemma cross : 0 < E.pairing P Q ∧ E.pairing P Q < 0.11 := by
  constructor <;> linarith [heights,polar]

private lemma determinant {x y w z : ℝ}
    (hx : 0.324 < x) (hy : 0.468 < y) (hw : 0.677 < w)
    (hz : 0 < z ∧ z < 0.11) (eq : x + y - w = 2 * z) :
    0.147 < x*y - z^2 := by
  let u := (z + 0.0575)/2
  have p : 0 < u := by unfold u; linarith
  have q : u < 0.324 := by unfold u; linarith
  have h : u * (x+y-w-2*z) = 0 := by rw [eq,sub_self,mul_zero]
  have a := mul_pos (sub_pos.mpr hx) (sub_pos.mpr (show u < y by linarith))
  have b := mul_pos (sub_pos.mpr hy) (sub_pos.mpr q)
  have c := mul_pos (sub_pos.mpr hw) p
  unfold u at *
  linarith

private lemma gram : 0.147 <
    (Matrix.of fun i j => E.pairing (![P,Q] i) (![P,Q] j)).det := by
  simp [Matrix.det_fin_two,E.pairing_canonical.symm Q P,←pow_two]
  exact determinant heights.1 heights.2.2.1 heights.2.2.2.2.1 cross polar

public lemma generatesE : Generates ![P,Q] := by
  apply saturation E.pairing
  · simpa [AV.rank] using rankE
  · exact (lt_trans (by norm_num) gram).ne'
  · rintro x hx
    obtain ⟨T,rfl⟩ := (iso 1).surjective x
    have hn : T ≠ 0 := fun e => hx (by rw [e,map_zero])
    apply lt_trans _ (Dup.minE (ok 1) T hn)
    have h : 0 < E.pairing P P := by linarith [heights]
    have k : 0 < E.pairing Q Q := by linarith [heights]
    simp [Fin.sum_univ_two,E.pairing_canonical.symm Q P,
      abs_of_pos h, abs_of_pos k, abs_of_pos cross.1]
    linarith [heights,cross]

public lemma regE : 0.147 < E.regulator := by
  rw [E.regulator_eq_det generatesE.mw]
  exact gram

public lemma regulatorE :
    E.regulator =
      E.pairing P P * E.pairing Q Q -
        (E.pairing P P + E.pairing Q Q - E.pairing (P-Q) (P-Q))^2 / 4 := by
  rw [E.regulator_eq_det generatesE.mw,polar]
  simp [Matrix.det_fin_two,E.pairing_canonical.symm Q P]
  ring

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
