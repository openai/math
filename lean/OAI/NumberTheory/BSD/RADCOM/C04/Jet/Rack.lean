module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Slot
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base

/-!
# Jet tape coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Tape Filter Topology

namespace Shape
variable {ι : Type} (s : Shape ι)

/-- Valid jet coordinates at internal scale `n`. -/
structure Valid : Prop where
  pos (i) : 0 < s.span i
  dvd (i) : ∀ᶠ k in limFilter, 8 ∣ s.deg k i
  tendsto (i) : Tendsto (fun k => (s.deg k i : ℝ) / n k) limFilter (𝓝 (s.span i))

variable {s}

lemma Valid.tendsto_deg_real (hs : s.Valid) (i : ι) :
    Tendsto (fun k => (s.deg k i : ℝ)) limFilter atTop := by
  refine ((hs.tendsto i).pos_mul_atTop (hs.pos i) tendsto_n_real).congr ?_
  intro k
  simp [(n_pos_real k).ne']

lemma Valid.tendsto_deg (hs : s.Valid) (i : ι) :
    Tendsto (fun k => s.deg k i) limFilter atTop :=
  tendsto_natCast_atTop_iff.mp (hs.tendsto_deg_real i)

variable (s) [Fintype ι]

/-- Normalized non-degree contribution to coordinate count. -/
def slack (M : WeightPlan) (k : ℕ) : ℝ :=
  (s.aux k : ℝ) * n k ^ Fintype.card ι / M.val k

variable [DecidableEq ι]

def ratio (M : WeightPlan) (k : ℕ) : ℝ :=
  (Fintype.card (s.slot k).idx : ℝ) / M.val k

lemma ratio_eq (M : WeightPlan) (k : ℕ) :
    s.ratio M k = s.slack M k * ∏ i, ((s.deg k i : ℝ) / n k) := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp only [ratio, slack, Slot.card_idx, slot, Nat.cast_mul, Nat.cast_prod]
  field_simp [(n_pos_real k).ne']

lemma tendsto_ratio {M : WeightPlan} {u : ℝ}
    (h : Tendsto (s.slack M) limFilter (𝓝 u))
    (h' : ∀ i, Tendsto (fun k => (s.deg k i : ℝ) / n k) limFilter (𝓝 (s.span i))) :
    Tendsto (s.ratio M) limFilter (𝓝 (u * ∏ i, s.span i)) :=
  (h.mul (tendsto_finsetProd _ fun i _ => h' i)).congr fun k => (s.ratio_eq M k).symm

def Bd (M : WeightPlan) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in limFilter, s.ratio M k ≤ C

lemma bd_of_tendsto {M : WeightPlan} {u : ℝ} (h : Tendsto (s.ratio M) limFilter (𝓝 u)) :
    s.Bd M :=
  ⟨u+1, h.eventually (ge_mem_nhds (lt_add_one u))⟩

end Shape

/-- Shape within allowed dimension bound of the tape. -/
structure Rack (M : WeightPlan) (ι : Type) [Fintype ι] [DecidableEq ι] extends shape : Shape ι where
  bd : shape.Bd M

namespace Rack
variable {M : WeightPlan} {ι : Type} [Fintype ι] [DecidableEq ι] (r : Rack M ι)

abbrev dim : Dim M where
  idx k := (r.slot k).idx
  bd := r.bd

lemma dim_ratio {u : ℝ} (h : Tendsto (r.ratio M) limFilter (𝓝 u)) : r.dim.ratio = u :=
  tendsto_nhds_unique r.dim.tendsto_ratio h

instance : Inhabited (Rack M ι) :=
  ⟨{ span := fun _ => 0
     deg := fun _ _ => 0
     aux := fun _ => 0
     bd := ⟨0, Eventually.of_forall fun k => by simp [Shape.ratio, Shape.slot]⟩ }⟩

end Rack

end OAI.NumberTheory.BSD.RADCOM.Jet
