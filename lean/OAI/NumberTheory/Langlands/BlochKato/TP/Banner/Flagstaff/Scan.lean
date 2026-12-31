module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Yoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Plectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXMap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
import all OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Plectrum

/-!
# Scanning a yoke

This is an analogue of the choir tests in `../../Horizontal/Arch/Portico`, where each
test pulls out an entire block. Here we pull out first rows only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio CX ED
open scoped Classical

variable {K d J H : Type} [Group K] [Fintype J]

/-- Label marker. -/
def label (p : d) : d → GaussRat := Pi.single p 1

variable {χ : Chime K d} {y : H → Bard K d J}
    {T : Finset H} {r : Matrix Unit J ℝ}

section

variable [Fintype d]

lemma pitch {b : Bard K d J} {p : ℕ} [Fact p.Prime] {rot : Rotor K p J}
    (hb : b.Sound χ rot.U) (j : Fin b.wide) :
    Aura.OnPitch χ (label (b.mark j)) :=
  Horizontal.pick_one hb.choir () (0 : Fin 1) j

lemma ensemble (scan : Yoke.Scan y χ T r) :
    Aura.Ensemble χ (fun i : T => label (y i).spot) := by
  intro x
  unfold label
  rw [Horizontal.mark_sum (fun i : T => (y i).spot) x, scan.wt]

end

variable [Fintype H]
variable {D Λ : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  [Ring Λ] {F : Fabric Λ D} {σ : ℝ →+* F.Op F ∅ 0} {a : D}

lemma scan_sum (scan : Yoke.Scan y χ T r)
    (w : ∀ i, Fin (y i).wide → (F.slot ∅ a).H 1)
    (zero : ∑ i, cxMap ((y i).ins.map σ) a (w i) = 0) :
    ∑ i : T, w i (y i).first = 0 := by
  have h := congrFun (congrArg (cxMap (r.map σ) a) zero) ()
  simp only [map_sum, ← LinearMap.comp_apply, ← cxMap_mul, ← Matrix.map_mul, map_zero,
    Finset.sum_apply, Pi.zero_apply] at h
  rw [← Finset.sum_subset T.subset_univ] at h
  · rw [← h, ← Finset.sum_attach T, Finset.attach_eq_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = cxMap 1 a (w i) (y i).first := by rw [cxMap_one]; rfl
      _ = _ := by
        rw [scan.hit i i.property]
        simp only [cxMap, Fabric.Op.mh_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.one_apply, Matrix.map_apply, Matrix.of_apply]
        by_cases e : j = (y i).first
        · rw [ite_eq_left e, ite_eq_left e.symm, map_one]
        · rw [ite_eq_right e, ite_eq_right (Ne.symm e), map_zero]
  · intro i _ hi
    rw [scan.miss i hi, Matrix.map_zero _ (map_zero σ), cxMap_zero]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
