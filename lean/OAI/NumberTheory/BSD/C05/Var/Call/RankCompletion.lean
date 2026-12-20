module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Topology.MetricSpace.Completion

/-!
# Rank completion

d₁-completion for bounded lattice with an ordinary real valuation
(bottom value zero). Adapted from `OAI.NumberTheory.HeckeWeil.AR.Revaluation` (d₁
completion for a lattice with shifts); complete lattice structure
from `OAI.NumberTheory.HeckeWeil.AR.Rank`.
-/

noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
universe u

variable {K : Type u} [Lattice K] [BoundedOrder K]

public structure RankCompletion (v : Val K) where
  L : Type u
  [rank : RankLat L]
  cut : BoundedLatticeHom K L
  dense : DenseRange cut
  len_cut (U) : len (cut U) = v U

attribute [instance] RankCompletion.rank

namespace RankCompletion

public lemma dist_cut {v : Val K} (c : RankCompletion v) (U V : K) :
    dist (c.cut U) (c.cut V) = v (U ⊔ V) - v (U ⊓ V) := by
  rw [dist_eq_d1, d1_eq_sub, ← map_sup, ← map_inf, c.len_cut, c.len_cut]

class IsD1 (X : Type*) [ValLat X] [PseudoMetricSpace X] : Prop where
  dist_d1 (x y : X) : dist x y = d1 x y

export IsD1 (dist_d1)

section
open UniformSpace Completion
variable {X : Type*} [ValLat X] [PseudoMetricSpace X] [IsD1 X]

lemma uc₂ {f : X → X → X}
    (h : ∀ x y z w, d1 (f x y) (f z w) ≤ d1 x z + d1 y w) : UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  simp only [Function.uncurry_apply_pair, Prod.dist_eq, dist_d1, NNReal.coe_ofNat]
  linarith [le_max_left (d1 x z) (d1 y w), le_max_right (d1 x z) (d1 y w), h x y z w]

local instance : Min (Completion X) := ⟨Completion.map₂ (· ⊓ ·)⟩
local instance : Max (Completion X) := ⟨Completion.map₂ (· ⊔ ·)⟩
local instance : Len (Completion X) := ⟨Completion.extension len⟩

local instance : ContinuousInf (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousSup (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousLen (Completion X) := ⟨continuous_extension⟩

lemma inf_coe (x y : X) : (x : Completion X) ⊓ y = ↑(x ⊓ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_inf_le)

lemma sup_coe (x y : X) : (x : Completion X) ⊔ y = ↑(x ⊔ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_sup_le)

lemma len_coe (x : X) : len (x : Completion X) = len x :=
  extension_coe (LipschitzWith.uniformContinuous (K := 1) (.of_dist_le_mul fun y z =>
    by rw [dist_d1 y z, NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_sub_le_d1 y z)) x

local instance : Lattice (Completion X) := by
  apply Lattice.mk'
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_coe, sup_coe, sup_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_coe, inf_coe, inf_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, sup_coe, sup_inf_self]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, inf_coe, inf_sup_self]

local instance : ValLat (Completion X) where
  len_mono := by
    have k (x y : Completion X) : len (x ⊓ y) ≤ len y := by
      refine induction_on₂ x y ?_ ?_
      · apply isClosed_le <;> fun_prop
      · intro a b; rw [inf_coe, len_coe, len_coe]; exact len_mono inf_le_right
    intro x y h
    simpa only [inf_eq_left.mpr h] using k x y
  len_val x y := by
    refine induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · simp only [inf_coe, sup_coe, len_coe, len_val, implies_true]

local instance : IsD1 (Completion X) where
  dist_d1 x y := by
    refine induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a b
      rw [Completion.dist_eq, dist_d1, d1_eq_sub, d1_eq_sub, sup_coe, inf_coe, len_coe, len_coe]

variable [BoundedOrder X]

local instance : BoundedOrder (Completion X) where
  bot := (⊥ : X)
  top := (⊤ : X)
  bot_le x := inf_eq_left.mp (induction_on x
    (by apply isClosed_eq <;> fun_prop)
    (fun y => by rw [inf_coe, bot_inf_eq]))
  le_top x := sup_eq_right.mp (induction_on x
    (by apply isClosed_eq <;> fun_prop)
    (fun y => by rw [sup_coe, sup_top_eq]))

def ofD1 (h0 : len (⊥ : X) = 0) : RankCompletion (lenVal X) where
  L := Completion X
  rank := RankLat.of _ ((len_coe ⊥).trans h0) dist_d1
  cut :=
    { toFun := (↑)
      map_sup' := fun _ _ => (sup_coe ..).symm
      map_inf' := fun _ _ => (inf_coe ..).symm
      map_top' := rfl
      map_bot' := rfl }
  dense := denseRange_coe
  len_cut := len_coe

end
end RankCompletion

public def rankCompletion (v : Val K) (h0 : v ⊥ = 0) : RankCompletion v :=
  letI : ValLat K := { len := v, len_mono := v.mono, len_val := v.add }
  letI : PseudoMetricSpace K :=
    { dist := d1
      dist_self := d1_self
      dist_comm := d1_comm
      dist_triangle := d1_triangle }
  letI : RankCompletion.IsD1 K := ⟨fun _ _ => rfl⟩
  RankCompletion.ofD1 h0

end OAI.NumberTheory.BSD
