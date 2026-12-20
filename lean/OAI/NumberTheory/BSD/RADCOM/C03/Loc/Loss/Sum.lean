module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.CRT
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

-- API for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

variable {ι : Type*}

section
variable (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
  (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
  (p : ∀ i ∈ s, 0 ≤ H i)
include c p

theorem sum_reduction_loss {I : W.C.Cut} (b : W.Reg B Y)
    (u : I ≤ B.full) (e : W.η.cut I = Y) :
    ∑ i ∈ s, (W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I)) ≤
      W.deg B Y - W.charge I := by
  have le := (b.le_sat_iff u).mpr e.le
  have eq (i) (hi : i ∈ s) :
      W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I) =
        W.charge.gap (((v i).reduce (H i) B).map (W.sat B Y)) (((v i).reduce (H i) B).map I) := by
    rw [b.spec_eq_reduce _ (p i hi), Charge.gap, inf_of_le_right (map_mono _ le)]
  rw [Finset.sum_congr rfl eq, deg]
  exact W.sum_gap_map_le s (fun i => (v i).reduce (H i) B) (fun i _ => by wt)
    (fun i hi j hj n _ => (c hi hj n).crt (p i hi) (p j hj)) b.sat_le le
    (e.trans b.eta_sat.symm) (fun _ _ => le_rfl)

theorem sum_cutDefect_le (hf : f :ₒ A ⟶ B) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, (v i).cutDefect (H i) f X Y ≤ W.cutLoss f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat]
  rw [W.cutLoss_eq_sub hf a b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p ((a.map b.bundle hf).sup b) (by wt) e
  intro i hi
  rw [(v i).cutDefect_eq_sup (p i hi) hf (a.dom _) (b.dom _),
    a.spec_eq_reduce _ (p i hi), b.spec_eq_reduce _ (p i hi),
    (v i).map_redArr_reduce _ hf, map_sup]

/-- Defect sum bound. Source need not be a bundle. -/
theorem sum_defect_le (t : f.tgt = B) (b : W.Bundle B) :
    ∑ i ∈ s, (v i).defect (H i) f ≤ W.loss f := by
  rw [W.loss_eq_sub ⟨rfl, t⟩ b]
  refine Eq.trans_le (Finset.sum_congr rfl ?_) <|
    sum_reduction_loss s v H c p (b.reg_im t) (by wt) (W.η.cut_imT f)
  intro i hi
  rw [(v i).defect_eq_im (p i hi) t b, (v i).im_redArr _ t]

end

namespace Place
variable (v : W.Place)

theorem cutDefect_le_loss (p : 0 ≤ h) (hf : f :ₒ A ⟶ B) (a : W.Reg A X) (b : W.Reg B Y) :
    v.cutDefect h f X Y ≤ W.cutLoss f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) hf a b

theorem defect_le_loss (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ W.loss f := by
  simpa using sum_defect_le {()} (fun _ => v) (fun _ => h)
    (by simp) (fun _ _ => p) t b

/-! ## Supremal defects -/

open Filter Topology

@[expose] noncomputable def totalDefect (f : W.C.Arr) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.defect h f

@[expose] noncomputable def totalCutDefect (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), v.cutDefect h f X Y

section
variable (t : f.tgt = B) (b : W.Bundle B)
include t b

theorem defect_le_total (p : 0 ≤ h) : v.defect h f ≤ v.totalDefect f :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.defect h f)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩ ⟨h, p⟩

theorem totalDefect_nonneg : 0 ≤ v.totalDefect f :=
  (v.defect_nonneg le_rfl t b).trans (v.defect_le_total t b le_rfl)

theorem tendsto_defect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.defect h f) atTop (𝓝 (v.totalDefect f)) :=
  tendsto_atTop_ciSup (fun h _ l => v.defect_mono h.prop l t b)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.defect_le_loss h.prop t b)⟩

end

section
variable (hf : f :ₒ A ⟶ B) (a : W.Reg A X) (b : W.Reg B Y)
include hf a b

theorem cutDefect_le_total (p : 0 ≤ h) : v.cutDefect h f X Y ≤ v.totalCutDefect f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y)
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩ ⟨h, p⟩

theorem totalCutDefect_nonneg : 0 ≤ v.totalCutDefect f X Y :=
  (v.cutDefect_nonneg le_rfl hf (a.dom _) (b.dom _)).trans (v.cutDefect_le_total hf a b le_rfl)

theorem tendsto_cutDefect :
    Tendsto (fun h : Set.Ici (0 : ℝ) => v.cutDefect h f X Y) atTop (𝓝 (v.totalCutDefect f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => v.cutDefect_mono h.prop l hf (a.dom _) (b.dom _))
    ⟨_, Set.forall_mem_range.mpr (fun h => v.cutDefect_le_loss h.prop hf a b)⟩

end
end Place

open Filter Topology

section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (t : f.tgt = B) (b : W.Bundle B)
include c t b

theorem sum_totalDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalDefect f ≤ W.loss f :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_defect t b)
    (fun h => sum_defect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) t b)

theorem summable_totalDefect : Summable (fun i => (v i).totalDefect f) :=
  summable_of_sum_le (fun i => (v i).totalDefect_nonneg t b)
    (sum_totalDefect_le v c t b)

theorem tsum_totalDefect_le :
    ∑' i, (v i).totalDefect f ≤ W.loss f :=
  (summable_totalDefect v c t b).tsum_le_of_sum_le (sum_totalDefect_le v c t b)

end

section
variable (v : ι → W.Place) (c : Pairwise fun i j => (v i).Coprime (v j))
  (hf : f :ₒ A ⟶ B) (a : W.Reg A X) (b : W.Reg B Y)
include c hf a b

theorem sum_totalCutDefect_le (s : Finset ι) :
    ∑ i ∈ s, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => (v i).tendsto_cutDefect hf a b)
    (fun h => sum_cutDefect_le s v (fun _ => h) (fun _ _ _ _ n => c n)
      (fun _ _ => h.prop) hf a b)

theorem summable_totalCutDefect : Summable (fun i => (v i).totalCutDefect f X Y) :=
  summable_of_sum_le (fun i => (v i).totalCutDefect_nonneg hf a b)
    (sum_totalCutDefect_le v c hf a b)

theorem tsum_totalCutDefect_le :
    ∑' i, (v i).totalCutDefect f X Y ≤ W.cutLoss f X Y :=
  (summable_totalCutDefect v c hf a b).tsum_le_of_sum_le (sum_totalCutDefect_le v c hf a b)

end

end OAI.NumberTheory.BSD.RADCOM.Coh
