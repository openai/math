module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI

/-!
# Homogeneous symbol inference

`charge` can derive `Mono` goals and also `HasMono` goals where the
symbol is immaterial. For the latter, one can raise the order by at
least one (not by an arbitrary positive amount, since homogeneity
must be preserved within one order). Try `norm_num` on side goals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RM.Charge

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {m n : ℝ}

/-- Existence of a homogeneous principal symbol. -/
def HasMono (m : ℝ) (T : PerOp I J) : Prop :=
  ∃ a : ASym I J, Mono m T a

lemma Mono.has {T : PerOp I J} {a} (h : Mono m T a) : HasMono m T := ⟨_, h⟩

lemma Mono.adjust {T : PerOp I J} {a} (h : Mono m T a)
    (hm : m ≤ n) (he : m = n) : Mono n T a := by
  subst n; exact h

namespace HasMono
variable {S T : PerOp I J}

lemma station (h : HasMono m T) : Station m T :=
  Exists.elim h fun _ g => g.station

variable [MonoAPI]

lemma congr (h : HasMono m S) (hT : ∀ [Period], S = T) : HasMono m T :=
  Exists.elim h fun _ g => (g.congr hT (fun _ _ _ => rfl)).has

lemma zero : HasMono m (fun [Period] => (0 : COp I J)) := Mono.zero.has

lemma one [DecidableEq I] : HasMono 0 (fun [Period] => (1 : COp I I)) := Mono.one.has

lemma add (hs : HasMono m S) (ht : HasMono m T) : HasMono m (S + T) :=
  Exists.elim hs fun _ a => Exists.elim ht fun _ b => (a.add b).has

lemma neg (h : HasMono m T) : HasMono m (-T) :=
  Exists.elim h fun _ a => a.neg.has

lemma sub (hs : HasMono m S) (ht : HasMono m T) : HasMono m (S - T) :=
  Exists.elim hs fun _ a => Exists.elim ht fun _ b => (a.sub b).has

lemma smul (h : HasMono m T) (c : ℂ) : HasMono m (c • T) :=
  Exists.elim h fun _ a => (a.smul c).has

lemma dag (h : HasMono m T) : HasMono m T† :=
  Exists.elim h fun _ a => a.dag.has

lemma sum {ι : Type} {s : Finset ι} {T : ι → PerOp I J}
    (h : ∀ i ∈ s, HasMono m (T i)) : HasMono m (∑ i ∈ s, T i) := by
  unfold HasMono at h
  classical
  choose! a ha using h
  exact (Mono.sum ha).has

lemma mul {S : PerOp J K} (hs : HasMono m S) (ht : HasMono n T) :
    HasMono (m + n) (S ⊚ T) :=
  Exists.elim hs fun _ a => Exists.elim ht fun _ b => (a.mul b).has

lemma frame [DecidableEq I] (i : Fin 4) : HasMono 1 (frameOp (I := I) i) :=
  (Mono.frame i).has

lemma matrix {f : S3 → Matrix J I ℂ} (hf : ∀ j i, Cm S3 ∞ (fun q => f q j i)) :
    HasMono 0 (matrixOp (fun p => f p.2)) :=
  (Mono.matrix hf).has

lemma raise (h : Station (m - 1) T) : HasMono m T :=
  (Mono.raise h).has

variable [StationAPI]

lemma mono (h : HasMono m T) (hm : m + 1 ≤ n) : HasMono n T :=
  raise (h.station.mono (le_sub_iff_add_le.mpr hm))

lemma adjust (h : HasMono m T) (hm : m ≤ n) (h' : n ≤ m ∨ m + 1 ≤ n) :
    HasMono n T := by
  rcases h' with h' | h'
  · exact le_antisymm hm h' ▸ h
  exact h.mono h'

end HasMono

attribute [charge_key 1] Mono
attribute [charge_adjust] Mono.adjust HasMono.adjust
attribute [charge_rule]
  Mono.zero Mono.one Mono.add Mono.neg Mono.sub Mono.smul Mono.dag Mono.sum Mono.mul Mono.frame
  HasMono.zero HasMono.one HasMono.add HasMono.neg HasMono.sub HasMono.smul HasMono.dag
  HasMono.sum HasMono.mul HasMono.frame

@[charge_rule] lemma Mono.mmul [MonoAPI] [BaseAPI] (M : Matrix J I ℂ) :
    Mono 0 (fun [Period] => MatOp.mmul fun _ => M) (fun _ _ _ => M) :=
  (Mono.matrix (f := fun _ => M) (fun _ _ => cm_const)).congr
    (matrixOp_const M) (fun _ _ _ => rfl)

@[charge_rule] lemma HasMono.mmul [MonoAPI] [BaseAPI] (M : Matrix J I ℂ) :
    HasMono 0 (fun [Period] => MatOp.mmul fun _ => M) :=
  (Mono.mmul M).has

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
