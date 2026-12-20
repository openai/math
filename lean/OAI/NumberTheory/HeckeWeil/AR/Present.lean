module

public import OAI.NumberTheory.HeckeWeil.AR.Flags

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

universe u

/-- Proof part of `Flags`, given prospective object lattice, cuts and indicators. -/
structure ReadsCuts {X L : Type u} [BTCone X] [RankLat L]
    (cut : X → ℝ → L) (ind : L → X) : Prop where
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → L) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : L) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

abbrev ReadsCuts.toFlags {X L : Type u} [BTCone X] [RankLat L]
    {cuts : X → ℝ → L} {embed : L → X} (h : ReadsCuts cuts embed) : Flags X where
  Obj := L
  cut := cuts
  ind := embed
  isFil_cut := h.isFil_cut
  exists_cut := h.exists_cut
  le_iff_cut := h.le_iff_cut
  len_eq_cut := h.len_eq_cut
  cut_zero := h.cut_zero
  cut_shift := h.cut_shift
  cut_dil := h.cut_dil
  cut_ind := h.cut_ind

/-- Intrinsic condition for indicators (in particular they attain the upper
bound on squared norm in terms of length on the unit interval). -/
def IsInd {X : Type*} [BTCone X] (x : X) : Prop :=
  0 ≤ x ∧ x ≤ anchor 1 ∧ size x ^ 2 = len x

/-- Wrapped indicator subset (carries d1 as dist, not induced d2). -/
@[ext] structure IndicatorObj (X : Type*) [BTCone X] where
  val : X
  good : IsInd val

/-- Every BT cone admits a flag presentation on its indicators. -/
class RecognitionAPI : Prop where
  recognize (X : Type u) [BTCone X] :
    ∃ (_ : RankLat (IndicatorObj X)) (c : X → ℝ → IndicatorObj X),
      ReadsCuts c IndicatorObj.val

instance [RecognitionAPI.{u}] (X : Type u) [BTCone X] : RankLat (IndicatorObj X) :=
  (RecognitionAPI.recognize X).choose

/-- To be used to build `Flags` instances on concrete types.
**Do not** locally mark this as a blanket instance. -/
abbrev recognized [RecognitionAPI.{u}] (X : Type u) [BTCone X] : Flags X :=
  (RecognitionAPI.recognize X).choose_spec.choose_spec.toFlags

end OAI.NumberTheory.HeckeWeil.AR
