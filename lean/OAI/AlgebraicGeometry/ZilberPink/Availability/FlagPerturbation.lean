module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Perturbation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagSplit
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-! Perturbations on flags. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q : V → Prop} {i j : Type}
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

omit [Readout V K] in
lemma push_dual (g : GL i K) (F : ModuleFlag K i) :
    push (glDual g).val (FlagGeneration.dualF F) = FlagGeneration.dualF (push g.val F) := by
  rw [← (Split.back F g).pull_eq]
  exact (FlagGeneration.dualF_comap ..).symm

omit [Readout V K] in
lemma push_tens (g : GL i K) (h : GL j K) (F : ModuleFlag K i) (G : ModuleFlag K j) :
    push (glTens (g,h)).val (F.tensor G) = ModuleFlag.tensor (push g.val F) (push h.val G) :=
  ModuleFlag.map_tensor ..

def NearFlags (p : V → Prop) (F G : ModuleFlag K i) : Prop :=
  ∃ g : GL i K, Pert p g ∧ push g.val F = G

namespace NearFlags

variable {F F' : ModuleFlag K i} {G G' : ModuleFlag K j}

lemma relax (h : NearFlags p F F') (m : BoundLE p q) : NearFlags q F F' := by
  obtain ⟨_,a,e⟩ := h
  exact ⟨_,a.relax m,e⟩

lemma refl [AddCut p] (F : ModuleFlag K i) : NearFlags p F F := ⟨1,.one,push_one _⟩

lemma symm (h : NearFlags p F F') : NearFlags p F' F := by
  obtain ⟨g,a,rfl⟩ := h
  exact ⟨_,a.inv,(Split.forward F g).push_eq⟩

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration in
lemma dual (h : NearFlags p F F') : NearFlags p (dualF F) (dualF F') := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,a.dual,push_dual ..⟩

variable [AddCut p] [MulTo p q p]

lemma act (h : NearFlags p F F') {g : GL i K} (b : Both q g) :
    NearFlags p (push g.val F) (push g.val F') := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,a.conj b,by
    rw [Units.val_mul,Units.val_mul,push_mul, ← push_mul _ g.val F,g.inv_mul,push_one,push_mul]⟩

variable [Alcove q]

lemma trans {G : ModuleFlag K i} (h : NearFlags p F F') (k : NearFlags p F' G) (m : BoundLE p q) :
    NearFlags p F G := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact ⟨_,b.mul a m,push_mul ..⟩

lemma tens (h : NearFlags p F F') (k : NearFlags p G G') (m : BoundLE p q) :
    NearFlags p (F.tensor G) (F'.tensor G') := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact ⟨_,a.tens b m,push_tens ..⟩

lemma rel (F : ModuleFlag K i) {g h : GL i K} (d : MaxEntry p (g.val-h.val))
    (a : Both q g) (b : Both q h) :
    NearFlags p (push g.val F) (push h.val F) :=
  symm ⟨_, Pert.rel d a b, by
    rw [← push_mul,Units.val_mul,Matrix.mul_assoc,h.inv_mul,Matrix.mul_one]⟩

lemma framed (w : i → ℤ) {g h : GL i K} (d : MaxEntry p (g.val-h.val))
    (a : Both q g) (b : Both q h) :
    NearFlags p (framed g.val w) (framed h.val w) :=
  rel _ d a b

end NearFlags
end OAI.AlgebraicGeometry.ZilberPink.Availability
