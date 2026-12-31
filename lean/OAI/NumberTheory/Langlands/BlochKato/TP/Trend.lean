module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.MeshLattice

/-!
# Continuity of wall prices when plate widths vary
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Spectrum.Tracks

variable {R : Type} [CommRing R] {A : Spectrum R} {E : Point} [Module E.R R]
variable {I : Band}

theorem finite_iInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → AddSubgroup R} {G : ι → Band → AddSubgroup R}
    (f : ∀ i, A.Tracks E I (F i) (G i)) :
    A.Tracks E I (⨅ i, F i) (fun J => ⨅ i, G i J) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e := (f i).inf_iInf f Finset.univ
  simpa only [Finset.mem_univ,true_implies, iInf_true,
    inf_eq_right.mpr (iInf_le F i), fun (J : Band) => inf_eq_right.mpr (iInf_le (fun j => G j J) i)] using e

end Spectrum.Tracks

namespace Slot

open Pad

private theorem retained_formula {r : Rim} (h : r.Good) {t : ℝ} (ht : 0 ≤ t) :
    r.retained t = r.f *
      max ((max r.x 0 * max r.y 0 * max r.z 0)
            - t * (r.hx * max r.y 0 * max r.z 0 + r.hy * max r.x 0 * max r.z 0
                  + r.hz * max r.x 0 * max r.y 0)) 0 := by
  rw [Rim.retained, Rim.vol,mul_assoc _ (max r.y 0),mul_assoc r.f,
      ← mul_assoc (max r.x 0),mul_assoc]
  congr 1
  by_cases h0 : max r.x 0 * max r.y 0 * max r.z 0 = 0
  · rw [h0, zero_mul]
    have a := h.hx
    have b := h.hy
    have c := h.hz
    exact (max_eq_right (sub_nonpos.mpr (by positivity))).symm
  obtain ⟨xy,z⟩ := mul_ne_zero_iff.mp h0
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp xy
  have aux (v : ℝ) (hv : max v 0 ≠ 0) : 0 < v := lt_of_not_ge fun ge => hv (max_eq_right ge)
  have x := aux _ x; have y := aux _ y; have z := aux _ z
  rw [max_eq_left x.le,max_eq_left y.le,max_eq_left z.le,
      mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  field_simp


variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] {g : Turn V}
variable (A : Chart P) (w : Widths) {h : V → ℝ}

theorem Turn.continuous_retained (hn : ∀ u, 0 ≤ h u) (hz : 0 < h g.w)
    (p : Cost P) {e : Cost P} (he : On g.axes e)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun δ : ℝ => (g.rim A w h 1 (p + δ • e)).retained t) := by
  have k := Aspect.standard_valid A w zero_le_one
  have good (q) : (g.rim A w h 1 q).Good := k.rim_good hn hz q
  simp_rw [fun q => retained_formula (good q) ht]
  simp only [rim, A.wide_add, map_smul, smul_eq_mul, A.rest_add w (he.smul _)]
  fun_prop

end Slot

end OAI.NumberTheory.Langlands.BlochKato.TP
